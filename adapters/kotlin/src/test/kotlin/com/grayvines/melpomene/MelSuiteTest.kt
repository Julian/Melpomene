package com.grayvines.melpomene

import java.io.ByteArrayOutputStream
import java.io.PrintStream
import java.io.Reader
import java.io.StringReader
import java.io.StringWriter
import java.io.Writer
import java.util.concurrent.CountDownLatch
import java.util.concurrent.atomic.AtomicReference
import kotlin.concurrent.thread
import kotlin.coroutines.Continuation
import kotlin.coroutines.EmptyCoroutineContext
import kotlin.coroutines.resume
import kotlin.coroutines.startCoroutine
import kotlin.coroutines.suspendCoroutine
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertNotNull
import org.junit.jupiter.api.Assertions.assertNotSame
import org.junit.jupiter.api.Assertions.assertNull
import org.junit.jupiter.api.Assertions.assertSame
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

class MelSuiteTest {

    // -------------------------------------------------------------------------
    // Helpers
    // -------------------------------------------------------------------------

    private fun <T> runSuspendBlocking(block: suspend () -> T): T {
        val latch = CountDownLatch(1)
        val resultRef = AtomicReference<Result<T>>()
        block.startCoroutine(
            Continuation<T>(EmptyCoroutineContext) { result ->
                resultRef.set(result)
                latch.countDown()
            }
        )
        latch.await()
        return resultRef.get().getOrThrow()
    }

    private suspend fun <T> suspendOnWorkerThread(compute: () -> T): T = suspendCoroutine { cont ->
        thread(isDaemon = true) { cont.resume(compute()) }
    }

    private fun jsonLines(raw: String): List<String> =
        raw.lineSequence().map { it.trim() }.filter { it.isNotEmpty() }.toList()

    // -------------------------------------------------------------------------
    // 1. matchesFilter
    // -------------------------------------------------------------------------

    @Test
    fun `matchesFilter handles empty, case-insensitive, OR, AND, NOT, and whitespace`() {
        assertTrue(MelSuite.matchesFilter("", "anything"))
        assertTrue(MelSuite.matchesFilter("   ,  , ", "anything"))

        // Case-insensitive substring
        assertTrue(MelSuite.matchesFilter("PARSE", "json_parse[small]"))
        assertFalse(MelSuite.matchesFilter("xml", "json_parse[small]"))

        // Comma-separated OR
        assertTrue(MelSuite.matchesFilter("alpha,beta", "run_beta_1"))
        assertFalse(MelSuite.matchesFilter("alpha,beta", "run_gamma_1"))

        // Plus-separated AND
        assertTrue(MelSuite.matchesFilter("json+fast", "json_parse_fast"))
        assertFalse(MelSuite.matchesFilter("json+fast", "json_parse_slow"))

        // Exclamation NOT (alone and combined)
        assertTrue(MelSuite.matchesFilter("!zuora", "openapi_valid"))
        assertFalse(MelSuite.matchesFilter("!zuora", "schema_ZUORA_v1"))
        assertTrue(MelSuite.matchesFilter("parse,!slow", "parse_fast"))
        assertFalse(MelSuite.matchesFilter("parse,!slow", "parse_slow"))

        // Combined complex pattern with extra whitespace and empty terms
        val pattern = "  is_valid + openapi , contains , !zuora , ! draft4 , , ! "
        assertTrue(MelSuite.matchesFilter(pattern, "is_valid[openapi_3]"))
        assertTrue(MelSuite.matchesFilter(pattern, "contains_check"))
        assertFalse(MelSuite.matchesFilter(pattern, "is_valid[openapi_zuora]"))
        assertFalse(MelSuite.matchesFilter(pattern, "contains_draft4"))
        assertFalse(MelSuite.matchesFilter(pattern, "is_valid[other]"))
    }

    // -------------------------------------------------------------------------
    // 2. MelJson encoding, validation, and extraction
    // -------------------------------------------------------------------------

    @Test
    fun `MelJson encodes primitives, strings, collections, maps, and primitive arrays`() {
        assertEquals("null", MelJson.encode(null))
        assertEquals("true", MelJson.encode(true))
        assertEquals("false", MelJson.encode(false))
        assertEquals("42", MelJson.encode(42))
        assertEquals("-9999999999", MelJson.encode(-9_999_999_999L))
        assertEquals("7", MelJson.encode(7.toShort()))
        assertEquals("3", MelJson.encode(3.toByte()))
        assertEquals("1.5", MelJson.encode(1.5))
        assertEquals("2.5", MelJson.encode(2.5f))

        // String escaping including control characters < 0x20 and Unicode
        assertEquals(
            "\"a\\\"b\\\\c\\nd\\re\\tf\\u0000\\u0008\\u000c\\u001f😀\"",
            MelJson.encode("a\"b\\c\nd\re\tf\u0000\b\u000C\u001F\uD83D\uDE00"),
        )

        // Collections, arrays, maps, primitive arrays, and fallback toString
        assertEquals("[1,\"two\",null]", MelJson.encode(listOf(1, "two", null)))
        assertEquals("[true,false]", MelJson.encode(arrayOf(true, false)))
        assertEquals(
            "{\"k1\":1,\"k2\":[2,3]}",
            MelJson.encode(linkedMapOf("k1" to 1, "k2" to intArrayOf(2, 3))),
        )
        assertEquals("[10,20]", MelJson.encode(longArrayOf(10L, 20L)))
        assertEquals("[1.25,2.5]", MelJson.encode(doubleArrayOf(1.25, 2.5)))
        assertEquals("[0.5,1.5]", MelJson.encode(floatArrayOf(0.5f, 1.5f)))
        assertEquals("[true,false]", MelJson.encode(booleanArrayOf(true, false)))
        assertEquals("[1,2]", MelJson.encode(shortArrayOf(1, 2)))
        assertEquals("[3,4]", MelJson.encode(byteArrayOf(3, 4)))
        assertEquals(
            "[\"a\",\"\\\"\",\"\\n\",\"\uFFFD\"]",
            MelJson.encode(charArrayOf('a', '"', '\n', '\uD800')),
        )

        // Valid surrogate pairs preserved; unpaired UTF-16 surrogates replaced with U+FFFD
        assertEquals("\"\uD83D\uDE00\"", MelJson.encode("\uD83D\uDE00"))
        assertEquals("\"\uFFFD\"", MelJson.encode("\uD800"))
        assertEquals("\"\uFFFD\"", MelJson.encode("\uDC00"))
        assertEquals("\"\uFFFDa\"", MelJson.encode("\uD800a"))
        assertEquals("\"\uFFFD\uD83D\uDE00\"", MelJson.encode("\uD800\uD83D\uDE00"))
        assertEquals("\"\uFFFD\uFFFD\"", MelJson.encode("\uDE00\uD83D"))

        val custom =
            object {
                override fun toString(): String = "custom\"val"
            }
        assertEquals("\"custom\\\"val\"", MelJson.encode(custom))
    }

    @Test
    fun `MelJson rejects non-finite doubles, floats, and arrays`() {
        val nonFiniteValues: List<Any> =
            listOf(
                Double.NaN,
                Double.POSITIVE_INFINITY,
                Double.NEGATIVE_INFINITY,
                Float.NaN,
                Float.POSITIVE_INFINITY,
                Float.NEGATIVE_INFINITY,
                doubleArrayOf(1.0, Double.NaN),
                doubleArrayOf(Double.POSITIVE_INFINITY),
                floatArrayOf(1.0f, Float.NEGATIVE_INFINITY),
                listOf(1, Double.NaN),
                mapOf("x" to Float.POSITIVE_INFINITY),
            )
        for (bad in nonFiniteValues) {
            assertThrows(IllegalArgumentException::class.java) { MelJson.encode(bad) }
        }
    }

    @Test
    fun `MelJson validates objects and extracts strings, longs, booleans, and unicode escapes`() {
        val valid =
            """  { "cmd": "init", "neg": -42, "zero": 0, "negZero": -0, "max": ${Long.MAX_VALUE}, """ +
                """"min": ${Long.MIN_VALUE}, "flt": -3.14e+2, "exp": 1E-5, "ok": true, "no": false, """ +
                """"nil": null, "esc": "a\"b\\c\/d\be\ff\ng\rh\ti\u0041\u00e9\uD83D\uDE00" }  """
        assertTrue(MelJson.validateObject(valid))
        assertEquals("init", MelJson.extractString(valid, "cmd"))
        assertEquals(-42L, MelJson.extractLong(valid, "neg"))
        assertEquals(0L, MelJson.extractLong(valid, "zero"))
        assertEquals(0L, MelJson.extractLong(valid, "negZero"))
        assertEquals(Long.MAX_VALUE, MelJson.extractLong(valid, "max"))
        assertEquals(Long.MIN_VALUE, MelJson.extractLong(valid, "min"))
        assertNull(MelJson.extractLong(valid, "flt"))
        assertNull(MelJson.extractLong(valid, "exp"))
        assertEquals(true, MelJson.extractBoolean(valid, "ok"))
        assertEquals(false, MelJson.extractBoolean(valid, "no"))
        assertNull(MelJson.extractBoolean(valid, "nil"))
        assertNull(MelJson.extractString(valid, "nil"))
        assertEquals(
            "a\"b\\c/d\be\u000Cf\ng\rh\tiAé\uD83D\uDE00",
            MelJson.extractString(valid, "esc"),
        )

        assertTrue(MelJson.validateObject("{}"))
        assertTrue(MelJson.validateObject("""{"a":[],"b":{}}"""))

        // UTF-16 surrogate decoding: valid pairs decode intact, unpaired surrogates normalize to U+FFFD
        assertEquals("\uD83D\uDE00", MelJson.extractString("""{"s":"\uD83D\uDE00"}""", "s"))
        assertEquals("\uFFFD", MelJson.extractString("""{"s":"\uD800"}""", "s"))
        assertEquals("\uFFFD", MelJson.extractString("""{"s":"\uDC00"}""", "s"))
        assertEquals("\uFFFDx", MelJson.extractString("""{"s":"\uD800x"}""", "s"))
        assertEquals("\uFFFDA", MelJson.extractString("""{"s":"\uD800\u0041"}""", "s"))
        assertEquals("\uFFFD\uD83D\uDE00", MelJson.extractString("""{"s":"\uD800\uD83D\uDE00"}""", "s"))
        assertTrue(MelJson.validateObject("""{"s":"\uD800x"}"""))
        assertFalse(MelJson.validateObject("""{"s":"\uD800\u123g"}"""))
    }

    @Test
    fun `MelJson ignores nested object and array decoy keys`() {
        val withDecoys =
            """{"nested":{"cmd":"fake","idx":99,"jit":true},"arr":[{"cmd":"fake2","idx":88}],"cmd":"run","idx":2,"jit":false}"""
        assertTrue(MelJson.validateObject(withDecoys))
        assertEquals("run", MelJson.extractString(withDecoys, "cmd"))
        assertEquals(2L, MelJson.extractLong(withDecoys, "idx"))
        assertEquals(false, MelJson.extractBoolean(withDecoys, "jit"))

        val onlyDecoys = """{"nested":{"cmd":"fake","idx":99},"arr":[{"jit":true}]}"""
        assertTrue(MelJson.validateObject(onlyDecoys))
        assertNull(MelJson.extractString(onlyDecoys, "cmd"))
        assertNull(MelJson.extractLong(onlyDecoys, "idx"))
        assertNull(MelJson.extractBoolean(onlyDecoys, "jit"))
    }

    @Test
    fun `MelJson enforces token boundaries, depth limit, and rejects malformed JSON`() {
        // Token boundaries for booleans & numbers
        assertFalse(MelJson.validateObject("""{"a":trueish}"""))
        assertFalse(MelJson.validateObject("""{"a":falsehood}"""))
        assertFalse(MelJson.validateObject("""{"a":nullify}"""))
        assertNull(MelJson.extractBoolean("""{"a":true1}""", "a"))
        assertNull(MelJson.extractLong("""{"a":01}""", "a"))
        assertNull(MelJson.extractLong("""{"a":-01}""", "a"))
        assertNull(MelJson.extractLong("""{"a":1.5}""", "a"))
        assertNull(MelJson.extractLong("""{"a":12x}""", "a"))
        assertNull(MelJson.extractLong("""{"a":99999999999999999999999999}""", "a"))

        // Depth limit: 64 nested levels valid, 65 nested levels rejected
        val depth64 = "{\"a\":" + "[".repeat(63) + "1" + "]".repeat(63) + "}"
        val depth65 = "{\"a\":" + "[".repeat(64) + "1" + "]".repeat(64) + "}"
        assertTrue(MelJson.validateObject(depth64))
        assertFalse(MelJson.validateObject(depth65))

        val objDepth64 = "{\"a\":".repeat(64) + "1" + "}".repeat(64)
        val objDepth65 = "{\"a\":".repeat(65) + "1" + "}".repeat(65)
        assertTrue(MelJson.validateObject(objDepth64))
        assertFalse(MelJson.validateObject(objDepth65))

        // Malformed JSON cases
        val malformed =
            listOf(
                "",
                "   ",
                "[]",
                "\"hello\"",
                "123",
                "{",
                """{"cmd":"init"""",
                """{"cmd":"init"} trailing""",
                """{"cmd":"init",}""",
                """{"a":[1,]}""",
                """{,}""",
                """{"a":[,]}""",
                """{"a" 1}""",
                """{"a":}""",
                """{1:2}""",
                "{\"a\":\"raw\nnewline\"}",
                "{\"a\":\"raw\u0000nul\"}",
                """{"a":"\x41"}""",
                """{"a":"\q"}""",
                """{"a":"\u123"}""",
                """{"a":"\u123g"}""",
                """{"a":"\u00\u00"}""",
                """{"a":01}""",
                """{"a":-01}""",
                """{"a":+1}""",
                """{"a":.5}""",
                """{"a":1.}""",
                """{"a":1e}""",
                """{"a":1e+}""",
                """{"a":NaN}""",
            )
        for (bad in malformed) {
            assertFalse(MelJson.validateObject(bad), "Expected invalid JSON: $bad")
        }
    }

    // -------------------------------------------------------------------------
    // 3. measure, measureThen, measureEach, measureEachThen
    // -------------------------------------------------------------------------

    @Test
    fun `RunCtx validates iters and blackhole updates sink`() {
        assertThrows(IllegalArgumentException::class.java) {
            MelSuite.RunCtx(id = "c", iters = 0, phase = MelSuite.Phase.MEASURE, round = null)
        }
        assertThrows(IllegalArgumentException::class.java) {
            MelSuite.RunCtx(id = "c", iters = -3, phase = MelSuite.Phase.MEASURE, round = null)
        }
        val marker = Any()
        MelSuite.blackhole(marker)
        assertSame(marker, MelSuite.blackholeSink)
    }

    @Test
    fun `measure runs body iters times and returns last RunOut`() {
        val ctx = MelSuite.RunCtx(id = "m", iters = 5, phase = MelSuite.Phase.MEASURE, round = 2)
        val seenIndices = mutableListOf<Int>()
        val timed = runSuspendBlocking {
            ctx.measure { idx ->
                seenIndices.add(idx)
                MelSuite.RunOut(parity = "v$idx")
            }
        }
        assertEquals(listOf(0, 1, 2, 3, 4), seenIndices)
        assertEquals("v4", timed.out.parity)
        assertEquals(timed.out, MelSuite.blackholeSink)
        assertTrue(timed.totalNs >= 0L)
    }

    @Test
    fun `measureThen executes finish once strictly outside timer, supports nullable T, and infers types`() {
        val ctx = MelSuite.RunCtx(id = "mt", iters = 4, phase = MelSuite.Phase.MEASURE, round = 0)
        // Tiny warmup call so class loading / first-call JIT doesn't skew the untimed margin.
        runSuspendBlocking {
            ctx.measureThen(finish = { MelSuite.RunOut(parity = it) }) { idx -> "warm-$idx" }
        }

        var finishCalls = 0
        var finishElapsedNs = 0L

        // Verify trailing-lambda Kotlin type inference (no explicit type args or lambda param types)
        val timed = runSuspendBlocking {
            ctx.measureThen(
                finish = {
                    finishCalls += 1
                    val f0 = System.nanoTime()
                    Thread.sleep(50)
                    finishElapsedNs = System.nanoTime() - f0
                    MelSuite.RunOut(parity = it.uppercase(), diagnostics = mapOf("len" to it.length))
                }
            ) { idx ->
                "iter-$idx"
            }
        }

        assertEquals(1, finishCalls)
        assertEquals("ITER-3", timed.out.parity)
        assertEquals(mapOf("len" to 6), timed.out.diagnostics)
        assertTrue(
            timed.totalNs < 30_000_000L && timed.totalNs < finishElapsedNs,
            "Expected timed loop (${timed.totalNs} ns) to exclude 50ms finish sleep ($finishElapsedNs ns)",
        )

        // Nullable T returning null on final iteration
        var receivedNull = false
        val nullTimed = runSuspendBlocking {
            ctx.measureThen(
                finish = { value: String? ->
                    receivedNull = (value == null)
                    MelSuite.RunOut(parity = value ?: "was-null")
                }
            ) { idx ->
                if (idx == 3) null else "non-null-$idx"
            }
        }
        assertTrue(receivedNull)
        assertEquals("was-null", nullTimed.out.parity)
        assertNull(MelSuite.blackholeSink)
    }

    @Test
    fun `measureThen and measureEachThen accumulate positive body work time across iterations`() {
        val ctx = MelSuite.RunCtx(id = "work", iters = 3, phase = MelSuite.Phase.MEASURE, round = 0)

        val timedThen = runSuspendBlocking {
            ctx.measureThen(finish = { MelSuite.RunOut(parity = it) }) { idx ->
                Thread.sleep(10)
                idx
            }
        }
        assertEquals(2, timedThen.out.parity)
        assertTrue(
            timedThen.totalNs >= 20_000_000L,
            "Expected measureThen totalNs >= 20ms for 3x10ms body, got ${timedThen.totalNs} ns",
        )

        val timedEachThen = runSuspendBlocking {
            ctx.measureEachThen(
                setup = { idx -> idx },
                teardown = {},
                finish = { MelSuite.RunOut(parity = it) },
            ) { idx ->
                Thread.sleep(10)
                idx * 10
            }
        }
        assertEquals(20, timedEachThen.out.parity)
        assertTrue(
            timedEachThen.totalNs >= 20_000_000L,
            "Expected measureEachThen totalNs >= 20ms for 3x10ms body, got ${timedEachThen.totalNs} ns",
        )
    }

    @Test
    fun `measureEach and measureEachThen exclude setup, teardown, and finish from timer and always run teardown`() {
        val ctx = MelSuite.RunCtx(id = "me", iters = 3, phase = MelSuite.Phase.MEASURE, round = 1)
        val events = mutableListOf<String>()
        var untimedElapsedNs = 0L

        // Verify trailing-lambda Kotlin type inference for both S and T
        val timed = runSuspendBlocking {
            ctx.measureEachThen(
                setup = { idx ->
                    val t0 = System.nanoTime()
                    Thread.sleep(15)
                    untimedElapsedNs += System.nanoTime() - t0
                    events.add("setup:$idx")
                    listOf(idx, idx + 10)
                },
                teardown = { state ->
                    val t0 = System.nanoTime()
                    Thread.sleep(15)
                    untimedElapsedNs += System.nanoTime() - t0
                    events.add("teardown:${state.first()}")
                },
                finish = {
                    val t0 = System.nanoTime()
                    Thread.sleep(25)
                    untimedElapsedNs += System.nanoTime() - t0
                    events.add("finish:$it")
                    MelSuite.RunOut(parity = it.lowercase())
                },
            ) { state ->
                events.add("body:${state.first()}")
                "SUM=${state.sum()}"
            }
        }

        assertEquals(
            listOf(
                "setup:0",
                "body:0",
                "teardown:0",
                "setup:1",
                "body:1",
                "teardown:1",
                "setup:2",
                "body:2",
                "teardown:2",
                "finish:SUM=14",
            ),
            events,
        )
        assertEquals("sum=14", timed.out.parity)
        assertTrue(
            timed.totalNs < untimedElapsedNs / 2,
            "Expected timed body (${timed.totalNs} ns) to exclude setup/teardown/finish ($untimedElapsedNs ns)",
        )

        // measureEach delegates cleanly
        val eachEvents = mutableListOf<String>()
        val eachOut = runSuspendBlocking {
            ctx.measureEach(
                setup = { idx ->
                    eachEvents.add("s$idx")
                    idx * 2
                },
                teardown = { st -> eachEvents.add("t$st") },
            ) { st ->
                eachEvents.add("b$st")
                MelSuite.RunOut(parity = st)
            }
        }
        assertEquals(listOf("s0", "b0", "t0", "s1", "b2", "t2", "s2", "b4", "t4"), eachEvents)
        assertEquals(4, eachOut.out.parity)

        // Teardown still runs when body throws, and finish does not run
        val tornDown = mutableListOf<Int>()
        var finishRan = false
        val err =
            assertThrows(IllegalStateException::class.java) {
                runSuspendBlocking {
                    ctx.measureEachThen(
                        setup = { idx -> idx },
                        teardown = { st -> tornDown.add(st) },
                        finish = { _: String ->
                            finishRan = true
                            MelSuite.RunOut()
                        },
                    ) { st ->
                        if (st == 1) throw IllegalStateException("body failed at 1")
                        "ok-$st"
                    }
                }
            }
        assertEquals("body failed at 1", err.message)
        assertEquals(listOf(0, 1), tornDown)
        assertFalse(finishRan)

        // Nullable S and nullable T
        val nullableOut = runSuspendBlocking {
            ctx.measureEachThen(
                setup = { idx -> if (idx % 2 == 0) null else "s$idx" },
                teardown = { _ -> },
                finish = { result: Int? -> MelSuite.RunOut(parity = result ?: -1) },
            ) { state ->
                state?.length
            }
        }
        assertEquals(-1, nullableOut.out.parity)
    }

    @Test
    fun `measureEachThen preserves primary exception with suppressed teardown failure and skips teardown on setup error`() {
        val ctx = MelSuite.RunCtx(id = "err", iters = 2, phase = MelSuite.Phase.MEASURE, round = 0)

        // Both body and teardown throw: primary body exception wins, teardown exception is suppressed
        val primary = IllegalStateException("body-boom")
        val secondary = IllegalArgumentException("teardown-boom")
        var finishCalled = false
        val thrown =
            assertThrows(IllegalStateException::class.java) {
                runSuspendBlocking {
                    ctx.measureEachThen(
                        setup = { idx -> idx },
                        teardown = { throw secondary },
                        finish = { _: String ->
                            finishCalled = true
                            MelSuite.RunOut()
                        },
                    ) {
                        throw primary
                    }
                }
            }
        assertSame(primary, thrown)
        assertEquals(1, thrown.suppressed.size)
        assertSame(secondary, thrown.suppressed[0])
        assertFalse(finishCalled)

        // Body succeeds, teardown throws: teardown exception propagates directly
        val teardownOnly =
            assertThrows(IllegalArgumentException::class.java) {
                runSuspendBlocking {
                    ctx.measureEachThen(
                        setup = { idx -> idx },
                        teardown = { throw IllegalArgumentException("teardown-only") },
                        finish = { MelSuite.RunOut(parity = it) },
                    ) { idx ->
                        idx
                    }
                }
            }
        assertEquals("teardown-only", teardownOnly.message)

        // Setup throws: teardown and finish are NOT invoked
        var teardownCalled = false
        var finishAfterSetupErr = false
        val setupErr =
            assertThrows(IllegalStateException::class.java) {
                runSuspendBlocking {
                    ctx.measureEachThen(
                        setup = { throw IllegalStateException("setup-boom") },
                        teardown = { _: Int -> teardownCalled = true },
                        finish = { _: Int ->
                            finishAfterSetupErr = true
                            MelSuite.RunOut()
                        },
                    ) { st ->
                        st
                    }
                }
            }
        assertEquals("setup-boom", setupErr.message)
        assertFalse(teardownCalled)
        assertFalse(finishAfterSetupErr)
    }

    // -------------------------------------------------------------------------
    // 4. Stream-driven run, runSuspend, runWith, runSuspendWith
    // -------------------------------------------------------------------------

    @Test
    fun `stream runWith handles full Worker Protocol v1 flow across init, gc, run phases, quit, and EOF`() {
        var capturedInit: MelSuite.InitCtx? = null
        val capturedPhases = mutableListOf<Pair<MelSuite.Phase, Int?>>()
        val inputScript =
            listOf(
                    "",
                    """{"cmd":"init","protocol":1,"mode":"bench","filter":"parse,!slow","jit":true,"seed":42}""",
                    """{"cmd":"gc"}""",
                    """{"cmd":"run","idx":0,"id":"parse[small]","iters":2,"phase":"warm","round":null}""",
                    """{"cmd":"run","idx":0,"id":"parse[small]","iters":3,"phase":"calibrate","round":0}""",
                    """{"cmd":"run","idx":0,"id":"parse[small]","iters":4,"phase":"measure","round":1}""",
                    """{"cmd":"run","idx":1,"id":"mod::run[fast]","iters":1,"phase":"smoke","round":null}""",
                    """{"cmd":"quit"}""",
                    """{"cmd":"bogus_after_quit"}""",
                )
                .joinToString("\n")

        val output = StringWriter()
        MelSuite.runWith(
            input = StringReader(inputScript),
            output = output,
            runtime =
                MelSuite.RuntimeOpts(
                    jit = true,
                    jitMinIters = 1500,
                    jitLoopIters = 50,
                    minWarmIters = 5,
                    minWarmMs = 100,
                ),
        ) { init, suite ->
            capturedInit = init
            suite.caseTimed(
                id = "parse[small]",
                opts =
                    MelSuite.CaseOpts(
                        cold = true,
                        iters = 10,
                        minIters = 1,
                        maxIters = 100,
                        warmupIters = 3,
                        maxWarmupMs = 250,
                        rounds = 5,
                        targetMs = 20,
                        extraInfo = mapOf("default_extra" to "yes"),
                        diagnostics = mapOf("init_diag" to 7),
                    ),
            ) { ctx ->
                capturedPhases.add(ctx.phase to ctx.round)
                ctx.measureThen(
                    finish = { lastIdx ->
                        MelSuite.RunOut(
                            parity = "last=$lastIdx",
                            diagnostics = mapOf("phase" to ctx.phase.name),
                        )
                    }
                ) { it }
            }
            suite.case(
                id = "mod::run[fast]",
                opts = MelSuite.CaseOpts(extraInfo = mapOf("k" to "from_opts")),
            ) {
                MelSuite.RunOut(
                    parity = 123,
                    extraInfo = mapOf("k" to "from_run"),
                )
            }
            suite.case(id = "[leading]", opts = MelSuite.CaseOpts()) { MelSuite.RunOut() }
            suite.caseMeta(id = "meta_only", opts = MelSuite.CaseOpts(group = "  custom_group  "))
            suite.caseMeta(id = "blank_group[x]", opts = MelSuite.CaseOpts(group = "   "))
            suite.skip(id = "skipped_empty", reason = "   ")
            suite.skip(id = "skipped_reason", reason = "  not supported  ")
        }

        val init = checkNotNull(capturedInit)
        assertEquals(MelSuite.InitMode.BENCH, init.mode)
        assertEquals("parse,!slow", init.filter)
        assertTrue(init.jit)
        assertEquals(42L, init.seed)
        assertFalse(init.isList)
        assertFalse(init.isSmoke)
        assertTrue(init.selected("parse[small]"))
        assertFalse(init.selected("parse_slow"))

        assertEquals(
            listOf(
                MelSuite.Phase.WARM to null,
                MelSuite.Phase.CALIBRATE to 0,
                MelSuite.Phase.MEASURE to 1,
            ),
            capturedPhases,
        )

        val replies = jsonLines(output.toString())
        assertEquals(6, replies.size)

        // Init reply
        val initReply = replies[0]
        assertTrue(MelJson.validateObject(initReply))
        assertEquals(1L, MelJson.extractLong(initReply, "protocol"))
        assertTrue(initReply.contains(""""id":"parse[small]","group":"parse","cold":true"""))
        assertTrue(initReply.contains(""""iters":10,"min_iters":1,"max_iters":100"""))
        assertTrue(initReply.contains(""""warmup_iters":3,"max_warmup_ms":250,"rounds":5,"target_ms":20"""))
        assertTrue(initReply.contains(""""extra_info":{"default_extra":"yes"}"""))
        assertTrue(initReply.contains(""""diagnostics":{"init_diag":7}"""))
        assertTrue(initReply.contains(""""id":"mod::run[fast]","group":"mod""""))
        assertTrue(initReply.contains(""""id":"[leading]","group":"[leading]""""))
        assertTrue(initReply.contains(""""id":"meta_only","group":"custom_group""""))
        assertTrue(initReply.contains(""""id":"blank_group[x]","group":"blank_group""""))
        assertTrue(initReply.contains(""""id":"skipped_empty","group":"skipped_empty","skipped":"skipped""""))
        assertTrue(initReply.contains(""""id":"skipped_reason","group":"skipped_reason","skipped":"not supported""""))
        assertTrue(
            initReply.contains(
                """"runtime":{"jit":true,"jit_min_iters":1500,"jit_loop_iters":50,"min_warm_iters":5,"min_warm_ms":100}"""
            )
        )

        // GC reply
        assertEquals("""{"ok":true}""", replies[1])

        // Run replies (case 0 falls back to opts.extraInfo)
        assertEquals(2L, MelJson.extractLong(replies[2], "iters"))
        assertEquals("last=1", MelJson.extractString(replies[2], "parity"))
        assertTrue(replies[2].contains(""""extra_info":{"default_extra":"yes"}"""))
        assertTrue(replies[2].contains(""""diagnostics":{"phase":"WARM"}"""))

        assertEquals(3L, MelJson.extractLong(replies[3], "iters"))
        assertEquals(4L, MelJson.extractLong(replies[4], "iters"))
        assertTrue(MelJson.extractLong(replies[4], "total_ns")!! >= 0L)

        // Case 1 overrides extra_info
        assertEquals(1L, MelJson.extractLong(replies[5], "iters"))
        assertEquals(123L, MelJson.extractLong(replies[5], "parity"))
        assertTrue(replies[5].contains(""""extra_info":{"k":"from_run"}"""))
    }

    @Test
    fun `stream runWith handles list mode, smoke mode, EOF exit, and pre-buffered streams`() {
        var listInit: MelSuite.InitCtx? = null
        val listOut = StringWriter()
        MelSuite.runWith(
            input = StringReader("""{"cmd":"init","mode":"list","filter":"   "}""").buffered(),
            output = listOut.buffered(),
        ) { init, suite ->
            listInit = init
            suite.caseMeta("lazy_case")
        }
        assertTrue(checkNotNull(listInit).isList)
        assertNull(listInit.filter)
        assertEquals(1L, listInit.seed)
        assertTrue(listInit.selected("anything"))
        assertEquals(1, jsonLines(listOut.toString()).size)

        var smokeInit: MelSuite.InitCtx? = null
        val smokeOut = StringWriter()
        MelSuite.runWith(
            input = StringReader("""{"cmd":"init","mode":"smoke","seed":9}""" + "\n"),
            output = smokeOut,
        ) { init, suite ->
            smokeInit = init
            suite.case("smoke_case") { MelSuite.RunOut(parity = "ok") }
        }
        assertTrue(checkNotNull(smokeInit).isSmoke)
        assertEquals(9L, smokeInit.seed)
        assertEquals(1, jsonLines(smokeOut.toString()).size)
    }

    @Test
    fun `real asynchronous cross-thread suspension works in run, runSuspend, and runSuspendWith`() {
        val mainThread = Thread.currentThread()
        var syncCaseResumedThread: Thread? = null
        val syncOut = StringWriter()
        val syncSuite =
            MelSuite().apply {
                case("async_sync_entry") {
                    val value = suspendOnWorkerThread {
                        syncCaseResumedThread = Thread.currentThread()
                        "from-worker"
                    }
                    MelSuite.RunOut(parity = value)
                }
            }
        syncSuite.run(
            StringReader(
                """{"cmd":"init","mode":"bench"}""" +
                    "\n" +
                    """{"cmd":"run","idx":0,"iters":2,"phase":"measure"}""" +
                    "\n" +
                    """{"cmd":"quit"}"""
            ),
            syncOut,
        )
        assertNotNull(syncCaseResumedThread)
        assertNotSame(mainThread, syncCaseResumedThread)
        val syncReplies = jsonLines(syncOut.toString())
        assertEquals(2, syncReplies.size)
        assertEquals("from-worker", MelJson.extractString(syncReplies[1], "parity"))

        // runSuspendWith suspending during BOTH setup and case body
        var setupThread: Thread? = null
        var bodyThread: Thread? = null
        val suspendOut = StringWriter()
        runSuspendBlocking {
            MelSuite.runSuspendWith(
                input =
                    StringReader(
                        """{"cmd":"init","mode":"bench"}""" +
                            "\n" +
                            """{"cmd":"run","idx":0,"iters":3,"phase":"measure"}""" +
                            "\n" +
                            """{"cmd":"quit"}"""
                    ),
                output = suspendOut,
            ) { _, suite ->
                val fixture = suspendOnWorkerThread {
                    setupThread = Thread.currentThread()
                    "loaded-fixture"
                }
                suite.caseTimed("async_setup_and_body") { ctx ->
                    ctx.measureThen(finish = { MelSuite.RunOut(parity = it) }) { idx ->
                        suspendOnWorkerThread {
                            bodyThread = Thread.currentThread()
                            "$fixture:$idx"
                        }
                    }
                }
            }
        }
        assertNotNull(setupThread)
        assertNotSame(mainThread, setupThread)
        assertNotNull(bodyThread)
        assertNotSame(mainThread, bodyThread)
        val suspendReplies = jsonLines(suspendOut.toString())
        assertEquals(2, suspendReplies.size)
        assertEquals("loaded-fixture:2", MelJson.extractString(suspendReplies[1], "parity"))

        // Suite.runSuspend directly
        val directOut = StringWriter()
        runSuspendBlocking {
            MelSuite()
                .apply {
                    case("direct") {
                        val v = suspendOnWorkerThread { 77 }
                        MelSuite.RunOut(parity = v)
                    }
                }
                .runSuspend(
                    StringReader(
                        """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":1}"""
                    ),
                    directOut,
                )
        }
        assertEquals(77L, MelJson.extractLong(jsonLines(directOut.toString())[1], "parity"))
    }

    @Test
    fun `diagnostics exceeding 16 KiB UTF-8 are rejected on both init and run while exact limit passes`() {
        // Exact boundary: {"k":"<N bytes>"} -> overhead is 8 bytes (`{"k":""}`)
        val exactPayload = "a".repeat(16_384 - 8)
        val overPayload = "a".repeat(16_384 - 7)
        // Multi-byte UTF-8: 'é' is 2 UTF-8 bytes
        val overUtf8Payload = "é".repeat(8_190) // 8 + 16380 = 16388 > 16384

        // Exact 16_384 bytes succeeds on both init and run
        val okOut = StringWriter()
        MelSuite()
            .apply {
                case(
                    "ok_diag",
                    MelSuite.CaseOpts(diagnostics = mapOf("k" to exactPayload)),
                ) {
                    MelSuite.RunOut(diagnostics = mapOf("k" to exactPayload))
                }
            }
            .run(
                StringReader("""{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":1}"""),
                okOut,
            )
        assertEquals(2, jsonLines(okOut.toString()).size)

        // > 16_384 bytes rejected on init
        val initErrOut = StringWriter()
        assertThrows(IllegalArgumentException::class.java) {
            MelSuite()
                .apply {
                    case(
                        "big_init",
                        MelSuite.CaseOpts(diagnostics = mapOf("k" to overPayload)),
                    ) {
                        MelSuite.RunOut()
                    }
                }
                .run(StringReader("""{"cmd":"init"}"""), initErrOut)
        }
        val initErrLine = jsonLines(initErrOut.toString()).single()
        assertEquals(false, MelJson.extractBoolean(initErrLine, "ok"))
        assertTrue(MelJson.extractString(initErrLine, "error")!!.contains("16384"))

        // > 16_384 UTF-8 bytes rejected on run
        val runErrOut = StringWriter()
        assertThrows(IllegalArgumentException::class.java) {
            MelSuite()
                .apply {
                    case("big_run") {
                        MelSuite.RunOut(diagnostics = mapOf("k" to overUtf8Payload))
                    }
                }
                .run(
                    StringReader(
                        """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":1}"""
                    ),
                    runErrOut,
                )
        }
        val runReplies = jsonLines(runErrOut.toString())
        assertEquals(2, runReplies.size)
        assertEquals(false, MelJson.extractBoolean(runReplies[1], "ok"))
        assertTrue(MelJson.extractString(runReplies[1], "error")!!.contains("16384"))
    }

    @Test
    fun `protocol errors emit ok false JSONL and throw`() {
        fun assertProtocolError(
            input: String,
            expectedSubstr: String,
            suite: MelSuite = MelSuite().apply {
                case("c0") { MelSuite.RunOut(parity = "ok") }
                caseMeta("meta")
                skip("skipped")
            },
        ) {
            val out = StringWriter()
            assertThrows(Throwable::class.java) { suite.run(StringReader(input), out) }
            val lines = jsonLines(out.toString())
            assertTrue(lines.isNotEmpty(), "Expected error reply line for input: $input")
            val last = lines.last()
            assertTrue(MelJson.validateObject(last), "Error reply must be valid JSON: $last")
            assertEquals(false, MelJson.extractBoolean(last, "ok"))
            val errMsg = MelJson.extractString(last, "error").orEmpty()
            assertTrue(
                errMsg.contains(expectedSubstr, ignoreCase = true),
                "Expected error '$errMsg' to contain '$expectedSubstr'",
            )
        }

        // run before init & gc before init
        assertProtocolError("""{"cmd":"run","idx":0,"iters":1}""", "before 'init'")
        assertProtocolError("""{"cmd":"gc"}""", "before 'init'")

        // duplicate init on MelSuite.run
        assertProtocolError("""{"cmd":"init"}""" + "\n" + """{"cmd":"init"}""", "duplicate init")

        // duplicate init on MelSuite.runWith
        val dupWithOut = StringWriter()
        assertThrows(IllegalStateException::class.java) {
            MelSuite.runWith(
                StringReader("""{"cmd":"init"}""" + "\n" + """{"cmd":"init"}"""),
                dupWithOut,
            ) { _, s ->
                s.case("a") { MelSuite.RunOut() }
            }
        }
        val dupLine = jsonLines(dupWithOut.toString()).last()
        assertEquals(false, MelJson.extractBoolean(dupLine, "ok"))
        assertTrue(MelJson.extractString(dupLine, "error")!!.contains("duplicate init"))

        // unknown command
        assertProtocolError("""{"cmd":"nope"}""", "unknown worker command")

        // missing idx / missing iters
        assertProtocolError("""{"cmd":"init"}""" + "\n" + """{"cmd":"run","iters":1}""", "missing idx")
        assertProtocolError("""{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0}""", "missing iters")

        // out-of-range idx
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":-1,"iters":1}""",
            "out of range",
        )
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":3,"iters":1}""",
            "out of range",
        )

        // iters: 0, negative, overflow, and float iters: 1.5
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":0}""",
            "invalid iters",
        )
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":-5}""",
            "invalid iters",
        )
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":3000000000}""",
            "invalid iters",
        )
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":1.5}""",
            "missing iters",
        )

        // running caseMeta and skip
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":1,"iters":1}""",
            "skipped or metadata-only",
        )
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":2,"iters":1}""",
            "skipped or metadata-only",
        )

        // truncated / malformed JSON
        assertProtocolError("""{"cmd":"init"""", "malformed JSON")
        assertProtocolError("""not json""", "malformed JSON")

        // case throwing exception with message and with blank/null message
        val throwingSuite =
            MelSuite().apply {
                case("boom") { throw IllegalStateException("kaboom!") }
                case("silent_boom") { throw IllegalArgumentException() }
                caseTimed("neg_ns") { MelSuite.TimedOut(totalNs = -1L, out = MelSuite.RunOut()) }
                case("anon_err") { throw object : RuntimeException() {} }
            }
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":1}""",
            "kaboom!",
            suite = throwingSuite,
        )
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":1,"iters":1}""",
            "IllegalArgumentException",
            suite = throwingSuite,
        )
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":2,"iters":1}""",
            "totalNs must be >= 0",
            suite = throwingSuite,
        )
        assertProtocolError(
            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":3,"iters":1}""",
            "MelSuiteTest",
            suite = throwingSuite,
        )
    }

    @Test
    fun `gc clears blackholeSink, seed and round bounds are enforced, and caller streams are flushed but never closed`() {
        val observedSeeds = mutableListOf<Long>()
        val observedRounds = mutableListOf<Int?>()

        // Negative and > u32 seeds default to 1; 0 and max u32 are preserved.
        for ((wireSeed, expected) in
            listOf(
                "-5" to 1L,
                "4294967296" to 1L,
                "0" to 0L,
                "4294967295" to 4_294_967_295L,
            )) {
            val out = StringWriter()
            MelSuite.runWith(
                StringReader("""{"cmd":"init","seed":$wireSeed}"""),
                out,
            ) { init, suite ->
                observedSeeds.add(init.seed)
                suite.case("c") { MelSuite.RunOut() }
            }
            assertEquals(expected, observedSeeds.last())
        }

        // Negative and > Int.MAX_VALUE rounds parse as null; 0 and positive rounds are preserved;
        // gc clears blackholeSink.
        var readerClosed = false
        var writerClosed = false
        var writerFlushCount = 0
        val script =
            listOf(
                    """{"cmd":"init"}""",
                    """{"cmd":"run","idx":0,"iters":1,"round":-1}""",
                    """{"cmd":"run","idx":0,"iters":1,"round":3000000000}""",
                    """{"cmd":"run","idx":0,"iters":1,"round":0}""",
                    """{"cmd":"run","idx":0,"iters":1,"round":7}""",
                    """{"cmd":"gc"}""",
                    """{"cmd":"quit"}""",
                )
                .joinToString("\n")
        val backingReader = StringReader(script)
        val trackingReader =
            object : Reader() {
                override fun read(cbuf: CharArray, off: Int, len: Int): Int =
                    backingReader.read(cbuf, off, len)

                override fun close() {
                    readerClosed = true
                    backingReader.close()
                }
            }
        val backingWriter = StringWriter()
        val trackingWriter =
            object : Writer() {
                override fun write(cbuf: CharArray, off: Int, len: Int) =
                    backingWriter.write(cbuf, off, len)

                override fun flush() {
                    writerFlushCount += 1
                    backingWriter.flush()
                }

                override fun close() {
                    writerClosed = true
                    backingWriter.close()
                }
            }

        MelSuite()
            .apply {
                caseTimed("c") { ctx ->
                    observedRounds.add(ctx.round)
                    ctx.measure { MelSuite.RunOut(parity = "pinned-value") }
                }
            }
            .run(trackingReader, trackingWriter)

        assertEquals(listOf(null, null, 0, 7), observedRounds)
        assertNull(MelSuite.blackholeSink, "gc must clear blackholeSink")
        assertFalse(readerClosed, "run(input, output) must never close caller Reader")
        assertFalse(writerClosed, "run(input, output) must never close caller Writer")
        assertTrue(writerFlushCount > 0, "run(input, output) must flush caller Writer")
        assertEquals(6, jsonLines(backingWriter.toString()).size)
    }

    @Test
    fun `runSyncSuspend propagates AssertionError and succeeds synchronously even when thread is interrupted`() {
        // Non-Exception Error propagates cleanly through run() and still emits error JSONL
        val errOut = StringWriter()
        val assertionErr =
            assertThrows(AssertionError::class.java) {
                MelSuite()
                    .apply { case("assert_fail") { throw AssertionError("invariant broken") } }
                    .run(
                        StringReader(
                            """{"cmd":"init"}""" + "\n" + """{"cmd":"run","idx":0,"iters":1}"""
                        ),
                        errOut,
                    )
            }
        assertEquals("invariant broken", assertionErr.message)
        val errReply = jsonLines(errOut.toString()).last()
        assertEquals(false, MelJson.extractBoolean(errReply, "ok"))
        assertEquals("invariant broken", MelJson.extractString(errReply, "error"))

        // Pre-set interrupt flag does not choke synchronous run() completion
        val out = StringWriter()
        try {
            Thread.currentThread().interrupt()
            MelSuite()
                .apply { case("sync_ok") { MelSuite.RunOut(parity = "ok") } }
                .run(
                    StringReader(
                        """{"cmd":"init"}""" +
                            "\n" +
                            """{"cmd":"run","idx":0,"iters":1}""" +
                            "\n" +
                            """{"cmd":"quit"}"""
                    ),
                    out,
                )
            assertTrue(Thread.currentThread().isInterrupted)
        } finally {
            Thread.interrupted()
        }
        assertEquals("ok", MelJson.extractString(jsonLines(out.toString())[1], "parity"))
    }

    @Test
    fun `MelTimingFd null and invalid fds disable cleanly and are idempotent`() {
        val nullFd = MelTimingFd(null)
        assertFalse(nullFd.isEnabled)
        nullFd.beginWindow()
        nullFd.beginWindow()
        nullFd.endWindow()
        nullFd.endWindow()
        nullFd.close()
        nullFd.close()

        val invalidFd = MelTimingFd(999_999)
        invalidFd.beginWindow()
        assertFalse(invalidFd.isEnabled)
        invalidFd.beginWindow()
        invalidFd.endWindow()
        invalidFd.endWindow()
        invalidFd.close()
        invalidFd.close()
    }

    @Test
    fun `measureScoped excludes untimed work, supports multiple sections and suspend, and guards misuse`() {
        val ctx = MelSuite.RunCtx(id = "sc", iters = 2, phase = MelSuite.Phase.MEASURE, round = 1)
        val events = mutableListOf<String>()
        val timed = runSuspendBlocking {
            ctx.measureScopedThen(
                finish = { last ->
                    Thread.sleep(30)
                    events.add("finish:$last")
                    MelSuite.RunOut(parity = "scoped=$last")
                }
            ) { idx, timer ->
                Thread.sleep(30)
                events.add("pre:$idx")
                val a = timer.time {
                    events.add("t1:$idx")
                    suspendOnWorkerThread { idx + 1 }
                }
                Thread.sleep(30)
                val b = timer.time {
                    events.add("t2:$idx")
                    a * 10
                }
                Thread.sleep(30)
                events.add("post:$idx")
                b
            }
        }
        assertEquals("scoped=20", timed.out.parity)
        assertTrue(
            timed.totalNs < 25_000_000L,
            "Expected scoped totalNs < 25ms, got ${timed.totalNs}",
        )
        assertEquals(
            listOf("pre:0", "t1:0", "t2:0", "post:0", "pre:1", "t1:1", "t2:1", "post:1", "finish:20"),
            events,
        )

        // Missing timer.time() call fails closed.
        assertThrows(IllegalStateException::class.java) {
            runSuspendBlocking {
                ctx.measureScoped { _, _ -> MelSuite.RunOut(parity = "forgot") }
            }
        }

        // Nested timer.time() call fails closed.
        assertThrows(IllegalStateException::class.java) {
            runSuspendBlocking {
                ctx.measureScoped { _, timer ->
                    timer.time {
                        timer.time { MelSuite.RunOut(parity = "nested") }
                    }
                }
            }
        }

        // Expired ScopeTimer used after iteration fails closed.
        var leakedTimer: MelSuite.ScopeTimer? = null
        runSuspendBlocking {
            ctx.measureScoped { _, timer ->
                leakedTimer = timer
                timer.time { MelSuite.RunOut(parity = "ok") }
            }
        }
        assertThrows(IllegalStateException::class.java) {
            val ignored =
                runSuspendBlocking {
                    checkNotNull(leakedTimer).time { "late" }
                }
            assertEquals("late", ignored)
        }

        // Exception before timer.time() propagates directly without being masked.
        val setupErr =
            assertThrows(IllegalArgumentException::class.java) {
                runSuspendBlocking {
                    ctx.measureScoped { _, _ -> throw IllegalArgumentException("pre-boom") }
                }
            }
        assertEquals("pre-boom", setupErr.message)
    }

    @Test
    fun `blank and duplicate case IDs are rejected`() {
        val suite = MelSuite()
        assertThrows(IllegalArgumentException::class.java) { suite.case("") { MelSuite.RunOut() } }
        assertThrows(IllegalArgumentException::class.java) {
            suite.case("   \t ") { MelSuite.RunOut() }
        }
        assertThrows(IllegalArgumentException::class.java) { suite.caseMeta("") }
        assertThrows(IllegalArgumentException::class.java) { suite.skip(" ") }

        suite.case("dup") { MelSuite.RunOut() }
        assertThrows(IllegalArgumentException::class.java) {
            suite.case("dup") { MelSuite.RunOut() }
        }
        assertThrows(IllegalArgumentException::class.java) { suite.caseMeta("dup") }
        assertThrows(IllegalArgumentException::class.java) { suite.skip("dup") }
    }

    // -------------------------------------------------------------------------
    // 5. runMain() / runMainWith() stdio isolation and restoration
    // -------------------------------------------------------------------------

    @Test
    fun `runMain redirects println to stderr, keeps stdout pure JSONL, and always restores System out`() {
        val origIn = System.`in`
        val origOut = System.out
        val origErr = System.err
        try {
            // Normal return with noisy println and real async suspension
            val outBuf = ByteArrayOutputStream()
            val errBuf = ByteArrayOutputStream()
            val fakeOut = PrintStream(outBuf, true, Charsets.UTF_8)
            val fakeErr = PrintStream(errBuf, true, Charsets.UTF_8)
            val script =
                """{"cmd":"init","mode":"bench"}""" +
                    "\n" +
                    """{"cmd":"run","idx":0,"iters":2,"phase":"measure"}""" +
                    "\n" +
                    """{"cmd":"quit"}""" +
                    "\n"

            System.setIn(script.byteInputStream(Charsets.UTF_8))
            System.setOut(fakeOut)
            System.setErr(fakeErr)

            MelSuite()
                .apply {
                    case("noisy") {
                        println("stdout-noise-from-case")
                        val v = suspendOnWorkerThread { "clean-parity" }
                        MelSuite.RunOut(parity = v)
                    }
                }
                .runMain()

            assertSame(fakeOut, System.out, "System.out must be restored after normal runMain()")
            val stdoutText = outBuf.toString(Charsets.UTF_8)
            val stderrText = errBuf.toString(Charsets.UTF_8)
            assertFalse(stdoutText.contains("stdout-noise-from-case"))
            assertTrue(stderrText.contains("stdout-noise-from-case"))
            val replies = jsonLines(stdoutText)
            assertEquals(2, replies.size)
            assertTrue(replies.all { MelJson.validateObject(it) })
            assertEquals("clean-parity", MelJson.extractString(replies[1], "parity"))

            // Protocol error via runMainWith still restores System.out
            val errOutBuf = ByteArrayOutputStream()
            val errErrBuf = ByteArrayOutputStream()
            val fakeOut2 = PrintStream(errOutBuf, true, Charsets.UTF_8)
            val fakeErr2 = PrintStream(errErrBuf, true, Charsets.UTF_8)
            val failingScript =
                """{"cmd":"init"}""" + "\n" + """{"cmd":"unknown_cmd"}""" + "\n"

            System.setIn(failingScript.byteInputStream(Charsets.UTF_8))
            System.setOut(fakeOut2)
            System.setErr(fakeErr2)

            assertThrows(IllegalStateException::class.java) {
                MelSuite.runMainWith { _, suite ->
                    println("noise-during-init")
                    suite.case("c") { MelSuite.RunOut() }
                }
            }

            assertSame(fakeOut2, System.out, "System.out must be restored after protocol error")
            val errStdoutText = errOutBuf.toString(Charsets.UTF_8)
            val errStderrText = errErrBuf.toString(Charsets.UTF_8)
            assertFalse(errStdoutText.contains("noise-during-init"))
            assertTrue(errStderrText.contains("noise-during-init"))
            val errReplies = jsonLines(errStdoutText)
            assertEquals(2, errReplies.size)
            assertEquals(false, MelJson.extractBoolean(errReplies[1], "ok"))
        } finally {
            System.setIn(origIn)
            System.setOut(origOut)
            System.setErr(origErr)
        }
    }
}
