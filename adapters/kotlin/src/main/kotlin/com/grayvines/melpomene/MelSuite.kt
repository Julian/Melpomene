// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Julian Berman
//
// Zero-dependency Melpomene Worker Protocol v1 adapter for Kotlin / JVM.
//
// Add `com.grayvines.melpomene:mel-suite` via Gradle (or drop this single file into a
// Kotlin/JVM benchmark module) and compose cases directly:
//   import com.grayvines.melpomene.MelSuite
//
//   fun main() {
//       MelSuite().apply {
//           case("solve_42") {
//               MelSuite.RunOut(parity = "ok", diagnostics = mapOf("nodes" to 42))
//           }
//       }.runMain()
//   }
//
// For lazy fixture initialization (skipping heavy setup on `--list` or filtered runs),
// untimed per-iteration setup/teardown/post-processing (`measureThen` / `measureEachThen`),
// or native Kotlin `suspend` functions, use `MelSuite.runMainSuspendWith` (or
// `MelSuite.runSuspendWith` for custom `Reader`/`Writer` streams):
//   runBlocking {
//       MelSuite.runMainSuspendWith { init, suite ->
//           if (init.isList) {
//               suite.caseMeta("db[cold]")
//               return@runMainSuspendWith
//           }
//           suite.caseTimed("db[cold]") { ctx ->
//               ctx.measureEachThen(
//                   setup = { resetCache() },
//                   finish = { rows -> MelSuite.RunOut(parity = rows.size) },
//               ) { queryDb() }
//           }
//       }
//   }

package com.grayvines.melpomene

import java.io.BufferedReader
import java.io.BufferedWriter
import java.io.File
import java.io.FileOutputStream
import java.io.IOException
import java.io.PrintStream
import java.io.Reader
import java.io.Writer
import java.util.Locale
import java.util.concurrent.CountDownLatch
import java.util.concurrent.atomic.AtomicBoolean
import java.util.concurrent.atomic.AtomicInteger
import java.util.concurrent.atomic.AtomicLong
import java.util.concurrent.atomic.AtomicReference
import kotlin.coroutines.Continuation
import kotlin.coroutines.EmptyCoroutineContext
import kotlin.coroutines.startCoroutine

private const val PROTOCOL_VERSION = 1
private const val DEFAULT_JIT_MIN_ITERS = 2_000
private const val MIN_TIMING_FD = 3
private const val HEX_RADIX = 16
private const val UNICODE_ESCAPE_LEN = 4
private const val CONTROL_CHAR_LIMIT = 0x20
private const val REPLACEMENT_CHAR = '\uFFFD'
private const val MAX_DIAGNOSTICS_BYTES = 16_384
private const val MAX_JSON_DEPTH = 64
private const val MAX_UINT32 = 0xFFFF_FFFFL
private const val TIMING_PER_ITER_MAX_ITERS = 64
private const val TIMING_MIN_UNTIMED_NS = 100_000L
private const val TIMING_MIN_ITER_NS = 50_000L
private const val TIMING_UNTIMED_RATIO_MUL = 10L
private val GROUP_SEPARATORS = listOf("[", "::")

class MelSuite(private val runtime: RuntimeOpts = RuntimeOpts()) {
    enum class Phase {
        WARM,
        CALIBRATE,
        MEASURE,
        SMOKE;

        internal companion object {
            fun fromWire(raw: String?): Phase =
                when (raw) {
                    "warm" -> WARM
                    "calibrate" -> CALIBRATE
                    "smoke" -> SMOKE
                    else -> MEASURE
                }
        }
    }

    enum class InitMode {
        BENCH,
        LIST,
        SMOKE;

        internal companion object {
            fun fromWire(raw: String?): InitMode =
                when (raw) {
                    "list" -> LIST
                    "smoke" -> SMOKE
                    else -> BENCH
                }
        }
    }

    data class InitCtx(
        val mode: InitMode,
        val filter: String?,
        val jit: Boolean,
        val seed: Long,
    ) {
        val isList: Boolean
            get() = mode == InitMode.LIST

        val isSmoke: Boolean
            get() = mode == InitMode.SMOKE

        fun selected(id: String): Boolean = filter == null || matchesFilter(filter, id)
    }

    data class RuntimeOpts(
        val jit: Boolean = true,
        val jitMinIters: Int? = DEFAULT_JIT_MIN_ITERS,
        val jitLoopIters: Int? = null,
        val minWarmIters: Int? = null,
        val minWarmMs: Int? = null,
    )

    data class CaseOpts(
        val group: String? = null,
        val cold: Boolean = false,
        val iters: Int? = null,
        val minIters: Int? = null,
        val maxIters: Int? = null,
        val warmupIters: Int? = null,
        val maxWarmupMs: Int? = null,
        val rounds: Int? = null,
        val targetMs: Int? = null,
        val extraInfo: Map<String, Any?>? = null,
        val diagnostics: Map<String, Any?>? = null,
    )

    data class RunOut(
        val parity: Any? = null,
        val extraInfo: Map<String, Any?>? = null,
        val diagnostics: Map<String, Any?>? = null,
    )

    data class TimedOut(val totalNs: Long, val out: RunOut)

    class ScopeTimer internal constructor(
        private val timingFd: MelTimingFd?,
        private val bracketTiming: Boolean,
    ) {
        private val elapsedNsAtomic = AtomicLong(0L)
        private val bracketNsAtomic = AtomicLong(0L)
        private val callsAtomic = AtomicInteger(0)
        private val inTimeAtomic = AtomicBoolean(false)
        private val expiredAtomic = AtomicBoolean(false)

        internal val elapsedNs: Long
            get() = elapsedNsAtomic.get()

        internal val bracketNs: Long
            get() = bracketNsAtomic.get()

        internal val calls: Int
            get() = callsAtomic.get()

        internal fun expire() {
            expiredAtomic.set(true)
        }

        suspend fun <R> time(block: suspend () -> R): R {
            check(!expiredAtomic.get()) {
                "ScopeTimer cannot be used outside its measureScoped iteration"
            }
            check(inTimeAtomic.compareAndSet(false, true)) {
                "nested ScopeTimer.time() calls are not allowed"
            }
            val activeFd = timingFd?.takeIf { bracketTiming && it.isEnabled }
            var opened = false
            try {
                if (activeFd != null) {
                    val b0 = System.nanoTime()
                    opened = activeFd.beginWindow()
                    val bdt = (System.nanoTime() - b0).coerceAtLeast(0L)
                    bracketNsAtomic.addAndGet(bdt)
                }
                val t0 = System.nanoTime()
                try {
                    val value = block()
                    blackholeSink = value
                    return value
                } finally {
                    val dt = (System.nanoTime() - t0).coerceAtLeast(0L)
                    if (opened && activeFd != null) {
                        val e0 = System.nanoTime()
                        activeFd.endWindow()
                        val edt = (System.nanoTime() - e0).coerceAtLeast(0L)
                        bracketNsAtomic.addAndGet(edt)
                    }
                    elapsedNsAtomic.addAndGet(dt)
                    callsAtomic.incrementAndGet()
                }
            } finally {
                inTimeAtomic.set(false)
            }
        }
    }

    class RunCtx internal constructor(
        val id: String,
        val iters: Int,
        val phase: Phase,
        val round: Int?,
        internal val timingFd: MelTimingFd?,
    ) {
        constructor(
            id: String,
            iters: Int,
            phase: Phase,
            round: Int?,
        ) : this(id = id, iters = iters, phase = phase, round = round, timingFd = null)

        init {
            require(iters >= 1) { "iters must be >= 1, got $iters" }
        }

        private fun activeTimingFd(): MelTimingFd? =
            timingFd?.takeIf { phase == Phase.MEASURE && it.isEnabled }

        suspend fun <T> measureThen(
            finish: (T) -> RunOut,
            body: suspend (Int) -> T,
        ): TimedOut {
            var last: Any? = null
            val tfd = activeTimingFd()
            val opened = tfd?.beginWindow() == true
            val t0 = System.nanoTime()
            val totalNs =
                try {
                    for (i in 0..<iters) {
                        val value = body(i)
                        blackholeSink = value
                        last = value
                    }
                    (System.nanoTime() - t0).coerceAtLeast(0L)
                } finally {
                    if (opened) tfd.endWindow()
                }
            @Suppress("UNCHECKED_CAST")
            return TimedOut(totalNs = totalNs, out = finish(last as T))
        }

        suspend fun measure(body: suspend (Int) -> RunOut): TimedOut =
            measureThen(finish = { it }, body = body)

        @Suppress("TooGenericExceptionCaught")
        suspend fun <S, T> measureEachThen(
            setup: suspend (Int) -> S,
            teardown: suspend (S) -> Unit = {},
            finish: (T) -> RunOut,
            body: suspend (S) -> T,
        ): TimedOut {
            val tfd = activeTimingFd()
            if (tfd == null) {
                var totalNs = 0L
                var last: Any? = null
                for (i in 0..<iters) {
                    val iterRes = runEachIter(i, setup, teardown, body, null)
                    totalNs += iterRes.workNs
                    last = iterRes.value
                }
                @Suppress("UNCHECKED_CAST")
                return TimedOut(totalNs = totalNs, out = finish(last as T))
            }
            var totalNs = 0L
            val firstRes = runEachIter(0, setup, teardown, body, tfd, measureUntimed = true)
            val work0Ns = firstRes.workNs
            totalNs += work0Ns
            var last: Any? = firstRes.value
            if (iters > 1) {
                if (shouldBracketPerIter(iters, work0Ns, firstRes.untimedNs)) {
                    for (i in 1..<iters) {
                        val iterRes = runEachIter(i, setup, teardown, body, tfd)
                        totalNs += iterRes.workNs
                        last = iterRes.value
                    }
                } else {
                    val opened = tfd.beginWindow()
                    try {
                        for (i in 1..<iters) {
                            val iterRes = runEachIter(i, setup, teardown, body, null)
                            totalNs += iterRes.workNs
                            last = iterRes.value
                        }
                    } finally {
                        if (opened) tfd.endWindow()
                    }
                }
            }
            @Suppress("UNCHECKED_CAST")
            return TimedOut(totalNs = totalNs, out = finish(last as T))
        }

        private class EachIterResult<T>(
            val workNs: Long,
            val value: T,
            val untimedNs: Long,
        )

        @Suppress("TooGenericExceptionCaught")
        private suspend fun <S, T> runEachIter(
            iterIdx: Int,
            setup: suspend (Int) -> S,
            teardown: suspend (S) -> Unit,
            body: suspend (S) -> T,
            bracketFd: MelTimingFd?,
            measureUntimed: Boolean = false,
        ): EachIterResult<T> {
            val u0 = if (measureUntimed) System.nanoTime() else 0L
            val state = setup(iterIdx)
            var untimedNs = if (measureUntimed) (System.nanoTime() - u0).coerceAtLeast(0L) else 0L
            var bodyErr: Throwable? = null
            var workNs = 0L
            val resultValue: T =
                try {
                    val opened = bracketFd?.beginWindow() == true
                    val t0 = System.nanoTime()
                    try {
                        val value = body(state)
                        blackholeSink = value
                        workNs = (System.nanoTime() - t0).coerceAtLeast(0L)
                        value
                    } finally {
                        if (opened) bracketFd.endWindow()
                    }
                } catch (err: Throwable) {
                    bodyErr = err
                    throw err
                } finally {
                    if (bodyErr == null) {
                        val td0 = if (measureUntimed) System.nanoTime() else 0L
                        teardown(state)
                        if (measureUntimed) {
                            untimedNs += (System.nanoTime() - td0).coerceAtLeast(0L)
                        }
                    } else {
                        try {
                            teardown(state)
                        } catch (teardownErr: Throwable) {
                            if (teardownErr !== bodyErr) {
                                bodyErr.addSuppressed(teardownErr)
                            }
                        }
                    }
                }
            return EachIterResult(
                workNs = workNs,
                value = resultValue,
                untimedNs = untimedNs,
            )
        }

        suspend fun <S> measureEach(
            setup: suspend (Int) -> S,
            teardown: suspend (S) -> Unit = {},
            body: suspend (S) -> RunOut,
        ): TimedOut =
            measureEachThen(setup = setup, teardown = teardown, finish = { it }, body = body)

        suspend fun <T> measureScopedThen(
            finish: (T) -> RunOut,
            body: suspend (Int, ScopeTimer) -> T,
        ): TimedOut {
            val tfd = activeTimingFd()
            if (tfd == null) {
                var totalNs = 0L
                var last: Any? = null
                for (i in 0..<iters) {
                    val iterRes = runScopedIter(i, body, null, false)
                    totalNs += iterRes.workNs
                    last = iterRes.value
                }
                @Suppress("UNCHECKED_CAST")
                return TimedOut(totalNs = totalNs, out = finish(last as T))
            }
            var totalNs = 0L
            val s0 = System.nanoTime()
            val firstRes = runScopedIter(0, body, tfd, true)
            val iter0Ns = (System.nanoTime() - s0).coerceAtLeast(0L)
            val work0Ns = firstRes.workNs
            totalNs += work0Ns
            var last: Any? = firstRes.value
            if (iters > 1) {
                val untimed0Ns = (iter0Ns - work0Ns - firstRes.bracketNs).coerceAtLeast(0L)
                if (shouldBracketPerIter(iters, work0Ns, untimed0Ns)) {
                    for (i in 1..<iters) {
                        val iterRes = runScopedIter(i, body, tfd, true)
                        totalNs += iterRes.workNs
                        last = iterRes.value
                    }
                } else {
                    val opened = tfd.beginWindow()
                    try {
                        for (i in 1..<iters) {
                            val iterRes = runScopedIter(i, body, null, false)
                            totalNs += iterRes.workNs
                            last = iterRes.value
                        }
                    } finally {
                        if (opened) tfd.endWindow()
                    }
                }
            }
            @Suppress("UNCHECKED_CAST")
            return TimedOut(totalNs = totalNs, out = finish(last as T))
        }

        private class ScopedIterResult<T>(
            val workNs: Long,
            val value: T,
            val bracketNs: Long,
        )

        private suspend fun <T> runScopedIter(
            iterIdx: Int,
            body: suspend (Int, ScopeTimer) -> T,
            tfd: MelTimingFd?,
            bracketTiming: Boolean,
        ): ScopedIterResult<T> {
            val timer = ScopeTimer(timingFd = tfd, bracketTiming = bracketTiming)
            val value =
                try {
                    body(iterIdx, timer)
                } finally {
                    timer.expire()
                }
            check(timer.calls > 0) {
                "measureScoped iteration completed without calling timer.time()"
            }
            blackholeSink = value
            return ScopedIterResult(
                workNs = timer.elapsedNs,
                value = value,
                bracketNs = timer.bracketNs,
            )
        }

        suspend fun measureScoped(body: suspend (Int, ScopeTimer) -> RunOut): TimedOut =
            measureScopedThen(finish = { it }, body = body)
    }

    private data class Entry(
        val id: String,
        val group: String,
        val skipped: String?,
        val opts: CaseOpts,
        val body: (suspend (RunCtx) -> TimedOut)?,
    )

    private val entries = mutableListOf<Entry>()
    private val seen = mutableSetOf<String>()

    fun case(
        id: String,
        opts: CaseOpts = CaseOpts(),
        body: suspend () -> RunOut,
    ) {
        caseTimed(id, opts) { ctx -> ctx.measure { body() } }
    }

    fun caseTimed(
        id: String,
        opts: CaseOpts = CaseOpts(),
        body: suspend (RunCtx) -> TimedOut,
    ) {
        addEntry(id = id, opts = opts, skipped = null, body = body)
    }

    fun caseMeta(id: String, opts: CaseOpts = CaseOpts()) {
        addEntry(id = id, opts = opts, skipped = null, body = null)
    }

    fun skip(
        id: String,
        reason: String = "skipped",
        opts: CaseOpts = CaseOpts(),
    ) {
        addEntry(id = id, opts = opts, skipped = reason.trim().ifEmpty { "skipped" }, body = null)
    }

    private fun addEntry(
        id: String,
        opts: CaseOpts,
        skipped: String?,
        body: (suspend (RunCtx) -> TimedOut)?,
    ) {
        require(id.isNotBlank()) { "suite case id must be non-blank" }
        require(seen.add(id)) { "duplicate suite case id: $id" }
        entries.add(
            Entry(
                id = id,
                group = opts.group?.trim()?.takeIf { it.isNotEmpty() } ?: defaultGroup(id),
                skipped = skipped,
                opts = opts,
                body = body,
            )
        )
    }

    suspend fun runSuspend(input: Reader, output: Writer) {
        driveWorkerStreams(input, output, singleInit { this })
    }

    fun run(input: Reader, output: Writer) {
        runSyncSuspend { runSuspend(input, output) }
    }

    suspend fun runMainSuspend() {
        driveWorkerStdio(singleInit { this })
    }

    fun runMain() {
        runSyncSuspend { runMainSuspend() }
    }

    internal fun buildInitReply(): Map<String, Any?> {
        val casesJson = entries.map(::entryToInitMap)
        val capabilities =
            if (File("/dev/fd").isDirectory) listOf("gc", "timing_fd") else listOf("gc")
        val runtimeMap =
            buildMap<String, Any?> {
                put("jit", runtime.jit)
                runtime.jitMinIters?.let { put("jit_min_iters", it) }
                runtime.jitLoopIters?.let { put("jit_loop_iters", it) }
                runtime.minWarmIters?.let { put("min_warm_iters", it) }
                runtime.minWarmMs?.let { put("min_warm_ms", it) }
            }
        return mapOf(
            "protocol" to PROTOCOL_VERSION,
            "cases" to casesJson,
            "capabilities" to capabilities,
            "runtime" to runtimeMap,
        )
    }

    internal suspend fun executeRun(line: String, timingFd: MelTimingFd): Map<String, Any?> {
        val idxLong = MelJson.extractLong(line, "idx") ?: error("missing idx")
        val itersLong = MelJson.extractLong(line, "iters") ?: error("missing iters")
        require(idxLong in 0L..<entries.size.toLong()) { "case idx out of range: $idxLong" }
        require(itersLong in 1L..Int.MAX_VALUE.toLong()) { "invalid iters: $itersLong" }
        val entry = entries[idxLong.toInt()]
        val fn = entry.body ?: error("cannot run skipped or metadata-only case '${entry.id}'")
        val phase = Phase.fromWire(MelJson.extractString(line, "phase"))
        val round =
            MelJson.extractLong(line, "round")
                ?.takeIf { it in 0L..Int.MAX_VALUE.toLong() }
                ?.toInt()
        val activeTiming = if (phase == Phase.MEASURE && timingFd.isEnabled) timingFd else null
        val ctx =
            RunCtx(
                id = entry.id,
                iters = itersLong.toInt(),
                phase = phase,
                round = round,
                timingFd = activeTiming,
            )
        val timed =
            try {
                fn(ctx)
            } finally {
                activeTiming?.endWindow()
            }
        require(timed.totalNs >= 0L) { "totalNs must be >= 0, got ${timed.totalNs}" }
        timed.out.diagnostics?.let(::validateDiagnosticsSize)
        return buildMap {
            put("iters", itersLong)
            put("total_ns", timed.totalNs)
            timed.out.parity?.let { put("parity", it) }
            (timed.out.extraInfo ?: entry.opts.extraInfo)?.let { put("extra_info", it) }
            timed.out.diagnostics?.let { put("diagnostics", it) }
        }
    }

    companion object {
        @Volatile internal var blackholeSink: Any? = null

        fun blackhole(value: Any?) {
            blackholeSink = value
        }

        suspend fun runSuspendWith(
            input: Reader,
            output: Writer,
            runtime: RuntimeOpts = RuntimeOpts(),
            setup: suspend (InitCtx, MelSuite) -> Unit,
        ) {
            driveWorkerStreams(
                input,
                output,
                singleInit { initCtx -> MelSuite(runtime).also { suite -> setup(initCtx, suite) } },
            )
        }

        fun runWith(
            input: Reader,
            output: Writer,
            runtime: RuntimeOpts = RuntimeOpts(),
            setup: (InitCtx, MelSuite) -> Unit,
        ) {
            runSyncSuspend {
                runSuspendWith(input, output, runtime) { init, suite -> setup(init, suite) }
            }
        }

        suspend fun runMainSuspendWith(
            runtime: RuntimeOpts = RuntimeOpts(),
            setup: suspend (InitCtx, MelSuite) -> Unit,
        ) {
            driveWorkerStdio(
                singleInit { initCtx -> MelSuite(runtime).also { suite -> setup(initCtx, suite) } }
            )
        }

        fun runMainWith(
            runtime: RuntimeOpts = RuntimeOpts(),
            setup: (InitCtx, MelSuite) -> Unit,
        ) {
            runSyncSuspend { runMainSuspendWith(runtime) { init, suite -> setup(init, suite) } }
        }

        fun matchesFilter(pattern: String, target: String): Boolean {
            val (pos, neg) = parseFilterClauses(pattern)
            val low = target.lowercase(Locale.US)
            val posOk = pos.isEmpty() || pos.any { clause -> clause.all { term -> term in low } }
            val negOk = neg.none { term -> term in low }
            return posOk && negOk
        }

        private fun entryToInitMap(entry: Entry): Map<String, Any?> = buildMap {
            put("id", entry.id)
            put("group", entry.group)
            entry.skipped?.let { put("skipped", it) }
            if (entry.opts.cold) put("cold", true)
            entry.opts.iters?.let { put("iters", it) }
            entry.opts.minIters?.let { put("min_iters", it) }
            entry.opts.maxIters?.let { put("max_iters", it) }
            entry.opts.warmupIters?.let { put("warmup_iters", it) }
            entry.opts.maxWarmupMs?.let { put("max_warmup_ms", it) }
            entry.opts.rounds?.let { put("rounds", it) }
            entry.opts.targetMs?.let { put("target_ms", it) }
            entry.opts.extraInfo?.let { put("extra_info", it) }
            entry.opts.diagnostics?.let { diag ->
                validateDiagnosticsSize(diag)
                put("diagnostics", diag)
            }
        }
    }
}

private fun singleInit(
    build: suspend (MelSuite.InitCtx) -> MelSuite
): suspend (MelSuite.InitCtx) -> MelSuite {
    var initialized = false
    return { initCtx ->
        check(!initialized) { "duplicate init command" }
        initialized = true
        build(initCtx)
    }
}

private fun validateDiagnosticsSize(diagnostics: Map<String, Any?>) {
    val bytes = MelJson.encode(diagnostics).toByteArray(Charsets.UTF_8).size
    require(bytes <= MAX_DIAGNOSTICS_BYTES) {
        "diagnostics JSON exceeds maximum size of $MAX_DIAGNOSTICS_BYTES bytes (got $bytes)"
    }
}

private suspend fun driveWorkerStreams(
    input: Reader,
    output: Writer,
    onInit: suspend (MelSuite.InitCtx) -> MelSuite,
) {
    driveWorkerIo(
        reader = input.buffered(),
        writer = output.buffered(),
        timingFd = MelTimingFd(null),
        onInit = onInit,
    )
}

private suspend fun driveWorkerStdio(onInit: suspend (MelSuite.InitCtx) -> MelSuite) {
    val protoOut: PrintStream = System.out
    protoOut.flush()
    // Redirect user `println(...)` calls to stderr so JSONL replies on real stdout stay clean.
    System.setOut(System.err)
    try {
        val reader = System.`in`.bufferedReader(Charsets.UTF_8)
        val writer = protoOut.bufferedWriter(Charsets.UTF_8)
        val timingFd = MelTimingFd.fromEnv()
        driveWorkerIo(reader = reader, writer = writer, timingFd = timingFd, onInit = onInit)
    } finally {
        System.setOut(protoOut)
    }
}

private suspend fun driveWorkerIo(
    reader: BufferedReader,
    writer: BufferedWriter,
    timingFd: MelTimingFd,
    onInit: suspend (MelSuite.InitCtx) -> MelSuite,
) {
    var suite: MelSuite? = null
    try {
        var keepRunning = true
        while (keepRunning) {
            val line = reader.readLine()?.trim() ?: break
            if (line.isNotEmpty()) {
                val outcome =
                    dispatchWorkerLine(
                        line = line,
                        currentSuite = suite,
                        timingFd = timingFd,
                        writer = writer,
                        onInit = onInit,
                    )
                suite = outcome.suite
                keepRunning = outcome.keepRunning
            }
        }
    } finally {
        closeTimingAndFlushQuietly(timingFd, writer)
    }
}

private fun closeTimingAndFlushQuietly(timingFd: MelTimingFd, writer: BufferedWriter) {
    try {
        timingFd.close()
    } finally {
        try {
            writer.flush()
        } catch (_: IOException) {
            // Ignore broken-pipe flush errors during teardown so stdout is always restored.
        }
    }
}

private data class DispatchOutcome(val suite: MelSuite?, val keepRunning: Boolean)

@Suppress("ExplicitGarbageCollectionCall")
private fun requestWorkerGc() {
    MelSuite.blackholeSink = null
    System.gc()
}

@Suppress("TooGenericExceptionCaught")
private suspend fun dispatchWorkerLine(
    line: String,
    currentSuite: MelSuite?,
    timingFd: MelTimingFd,
    writer: BufferedWriter,
    onInit: suspend (MelSuite.InitCtx) -> MelSuite,
): DispatchOutcome {
    return try {
        require(MelJson.validateObject(line)) { "malformed JSON request" }
        when (val cmd = MelJson.extractString(line, "cmd")) {
            "init" -> {
                val built = onInit(parseInitCtx(line))
                writeJsonLine(writer, MelJson.encode(built.buildInitReply()))
                DispatchOutcome(suite = built, keepRunning = true)
            }
            "gc" -> {
                checkNotNull(currentSuite) { "received 'gc' before 'init'" }
                requestWorkerGc()
                writeJsonLine(writer, """{"ok":true}""")
                DispatchOutcome(suite = currentSuite, keepRunning = true)
            }
            "run" -> {
                val active = checkNotNull(currentSuite) { "received 'run' before 'init'" }
                val reply = active.executeRun(line, timingFd)
                writeJsonLine(writer, MelJson.encode(reply))
                DispatchOutcome(suite = active, keepRunning = true)
            }
            "quit" -> {
                timingFd.close()
                DispatchOutcome(suite = currentSuite, keepRunning = false)
            }
            else -> {
                error("unknown worker command: $cmd")
            }
        }
    } catch (err: Throwable) {
        val msg =
            err.message?.takeIf { it.isNotBlank() }
                ?: err::class.java.simpleName.ifBlank { err::class.java.name }
        try {
            writeJsonLine(writer, MelJson.encode(mapOf("ok" to false, "error" to msg)))
        } catch (_: IOException) {
            // Preserve the original failure when stdout is already closed.
        }
        throw err
    }
}

private fun parseInitCtx(line: String): MelSuite.InitCtx {
    val mode = MelSuite.InitMode.fromWire(MelJson.extractString(line, "mode"))
    val filter = MelJson.extractString(line, "filter")?.trim()?.takeIf { it.isNotEmpty() }
    val jit = MelJson.extractBoolean(line, "jit") ?: false
    val seed = MelJson.extractLong(line, "seed")?.takeIf { it in 0L..MAX_UINT32 } ?: 1L
    return MelSuite.InitCtx(mode = mode, filter = filter, jit = jit, seed = seed)
}

private fun writeJsonLine(writer: BufferedWriter, payload: String) {
    writer.write(payload)
    writer.newLine()
    writer.flush()
}

private fun defaultGroup(id: String): String {
    var best = id.length
    for (sep in GROUP_SEPARATORS) {
        val idx = id.indexOf(sep)
        if (idx in 1..<best) best = idx
    }
    return if (best < id.length) id.substring(0, best) else id
}

private fun parseFilterClauses(pattern: String): Pair<List<List<String>>, List<String>> {
    val pos = mutableListOf<List<String>>()
    val neg = mutableListOf<String>()
    for (rawPart in pattern.splitToSequence(',')) {
        val part = rawPart.trim()
        if (part.isEmpty()) continue
        if (part.startsWith('!')) {
            val term = part.drop(1).trim().lowercase(Locale.US)
            if (term.isNotEmpty()) neg.add(term)
        } else {
            val subs =
                part.split('+').mapNotNull { raw ->
                    raw.trim().takeIf { it.isNotEmpty() }?.lowercase(Locale.US)
                }
            if (subs.isNotEmpty()) pos.add(subs)
        }
    }
    return pos to neg
}

private fun runSyncSuspend(block: suspend () -> Unit) {
    val latch = CountDownLatch(1)
    val outcome = AtomicReference<Result<Unit>>()
    block.startCoroutine(
        Continuation<Unit>(EmptyCoroutineContext) { result ->
            outcome.set(result)
            latch.countDown()
        }
    )
    if (outcome.get() == null) {
        try {
            latch.await()
        } catch (err: InterruptedException) {
            Thread.currentThread().interrupt()
            throw err
        }
    }
    outcome.get().getOrThrow()
}

private fun shouldBracketPerIter(iters: Int, work0Ns: Long, untimed0Ns: Long): Boolean =
    iters <= TIMING_PER_ITER_MAX_ITERS ||
        untimed0Ns >= TIMING_MIN_UNTIMED_NS ||
        (work0Ns + untimed0Ns >= TIMING_MIN_ITER_NS &&
            untimed0Ns * TIMING_UNTIMED_RATIO_MUL >= work0Ns)

internal class MelTimingFd(private val fd: Int?, initialStream: FileOutputStream? = null) :
    AutoCloseable {
    private var stream: FileOutputStream? = initialStream
    private var activeDepth = 0
    @Volatile private var disabled = fd == null

    val isEnabled: Boolean
        get() = !disabled && fd != null

    @Synchronized
    fun beginWindow(): Boolean {
        val targetFd = fd ?: return false
        if (disabled) return false
        if (activeDepth > 0) {
            activeDepth += 1
            return true
        }
        return if (writeSignal(targetFd, "READY\n")) {
            activeDepth = 1
            true
        } else {
            disabled = true
            false
        }
    }

    @Synchronized
    fun endWindow() {
        val targetFd = fd ?: return
        if (activeDepth == 0) return
        activeDepth -= 1
        if (activeDepth == 0 && !disabled) {
            if (!writeSignal(targetFd, "DONE\n")) {
                disabled = true
            }
        }
    }

    @Synchronized
    override fun close() {
        try {
            if (activeDepth > 0) {
                activeDepth = 1
                endWindow()
            }
        } finally {
            activeDepth = 0
            disabled = true
            closeStreamQuietly()
        }
    }

    private fun writeSignal(targetFd: Int, payload: String): Boolean =
        try {
            val out = stream ?: FileOutputStream("/dev/fd/$targetFd", true).also { stream = it }
            out.write(payload.toByteArray(Charsets.US_ASCII))
            out.flush()
            true
        } catch (_: IOException) {
            disabled = true
            closeStreamQuietly()
            false
        }

    private fun closeStreamQuietly() {
        val open = stream ?: return
        stream = null
        try {
            open.close()
        } catch (_: IOException) {
            // Ignore close failures during timing pipe teardown.
        }
    }

    companion object {
        fun fromEnv(): MelTimingFd {
            val raw = System.getenv("MEL_TIMING_FD")?.trim().orEmpty()
            val fd = raw.toIntOrNull()?.takeIf { it >= MIN_TIMING_FD } ?: return MelTimingFd(null)
            return try {
                MelTimingFd(fd, FileOutputStream("/dev/fd/$fd", true))
            } catch (_: IOException) {
                MelTimingFd(null)
            }
        }
    }
}

internal object MelJson {
    fun encode(value: Any?): String =
        when (value) {
            null -> "null"
            is Boolean,
            is Int,
            is Long,
            is Short,
            is Byte -> value.toString()
            is Double -> encodeFiniteNumber(value.isFinite(), value)
            is Float -> encodeFiniteNumber(value.isFinite(), value)
            is String -> escapeString(value)
            is Iterable<*> -> value.joinToString(",", "[", "]") { encode(it) }
            is Array<*> -> value.joinToString(",", "[", "]") { encode(it) }
            is Map<*, *> -> encodeMap(value)
            else -> encodePrimitiveArrayOrFallback(value)
        }

    private fun encodeFiniteNumber(finite: Boolean, value: Number): String {
        require(finite) { "non-finite floating-point value in JSON output: $value" }
        return value.toString()
    }

    private fun encodeMap(map: Map<*, *>): String =
        map.entries.joinToString(",", "{", "}") { (k, v) ->
            "${escapeString(k.toString())}:${encode(v)}"
        }

    private fun encodePrimitiveArrayOrFallback(value: Any): String =
        when (value) {
            is IntArray -> value.joinToString(",", "[", "]")
            is LongArray -> value.joinToString(",", "[", "]")
            is DoubleArray -> value.joinToString(",", "[", "]") { encode(it) }
            is FloatArray -> value.joinToString(",", "[", "]") { encode(it) }
            is BooleanArray -> value.joinToString(",", "[", "]")
            is ShortArray -> value.joinToString(",", "[", "]")
            is ByteArray -> value.joinToString(",", "[", "]")
            is CharArray -> value.joinToString(",", "[", "]") { escapeString(it.toString()) }
            else -> escapeString(value.toString())
        }

    private fun escapeString(s: String): String =
        buildString(s.length + 2) {
            append('"')
            var i = 0
            while (i < s.length) {
                val ch = s[i]
                if (ch.isHighSurrogate()) {
                    if (i + 1 < s.length && s[i + 1].isLowSurrogate()) {
                        append(ch)
                        append(s[i + 1])
                        i += 2
                    } else {
                        append(REPLACEMENT_CHAR)
                        i += 1
                    }
                } else if (ch.isLowSurrogate()) {
                    append(REPLACEMENT_CHAR)
                    i += 1
                } else {
                    appendEscapedChar(ch)
                    i += 1
                }
            }
            append('"')
        }

    private fun StringBuilder.appendEscapedChar(ch: Char) {
        when (ch) {
            '"' -> append("\\\"")
            '\\' -> append("\\\\")
            '\n' -> append("\\n")
            '\r' -> append("\\r")
            '\t' -> append("\\t")
            else ->
                if (ch.code < CONTROL_CHAR_LIMIT) {
                    append("\\u")
                        .append(ch.code.toString(HEX_RADIX).padStart(UNICODE_ESCAPE_LEN, '0'))
                } else {
                    append(ch)
                }
        }
    }

    fun validateObject(line: String): Boolean {
        val start = skipWs(line, 0)
        if (start >= line.length || line[start] != '{') return false
        val end = skipObject(line, start, 0) ?: return false
        return skipWs(line, end) == line.length
    }

    fun extractString(line: String, key: String): String? {
        val start = findFieldValueStart(line, key) ?: return null
        return parseStringAt(line, start)?.first
    }

    fun extractLong(line: String, key: String): Long? {
        val start = findFieldValueStart(line, key) ?: return null
        val end = scanIntegerEnd(line, start) ?: return null
        return line.substring(start, end).toLongOrNull()
    }

    fun extractBoolean(line: String, key: String): Boolean? {
        val start = findFieldValueStart(line, key) ?: return null
        return when {
            matchesLiteral(line, start, "true") -> true
            matchesLiteral(line, start, "false") -> false
            else -> null
        }
    }

    private fun scanIntegerEnd(s: String, start: Int): Int? {
        var i = start
        if (i < s.length && s[i] == '-') i += 1
        val digitStart = i
        while (i < s.length && s[i] in '0'..'9') i += 1
        val digitCount = i - digitStart
        val hasLeadingZero = digitCount > 1 && s[digitStart] == '0'
        return if (digitCount == 0 || hasLeadingZero || !isValueBoundary(s, i)) null else i
    }

    private fun matchesLiteral(s: String, start: Int, lit: String): Boolean =
        s.startsWith(lit, startIndex = start) && isValueBoundary(s, start + lit.length)

    private fun isValueBoundary(s: String, idx: Int): Boolean =
        idx >= s.length || isDelimiterChar(s[idx]) || isJsonWs(s[idx])

    private fun isDelimiterChar(c: Char): Boolean = c == ',' || c == '}' || c == ']'

    private fun skipWs(s: String, start: Int): Int {
        var i = start
        while (i < s.length && isJsonWs(s[i])) i += 1
        return i
    }

    private fun isJsonWs(c: Char): Boolean = c == ' ' || c == '\t' || c == '\r' || c == '\n'

    private fun isAsciiHexDigit(c: Char): Boolean = c in '0'..'9' || c in 'a'..'f' || c in 'A'..'F'

    private fun parseStringAt(s: String, start: Int): Pair<String, Int>? {
        if (start >= s.length || s[start] != '"') return null
        var i = start + 1
        val sb = StringBuilder()
        var found: Pair<String, Int>? = null
        var failed = false
        while (i < s.length && found == null && !failed) {
            val ch = s[i]
            i += 1
            when {
                ch == '"' -> found = sb.toString() to i
                ch == '\\' -> {
                    val next = decodeEscape(s, i, sb)
                    if (next == null) failed = true else i = next
                }
                ch.code < CONTROL_CHAR_LIMIT -> failed = true
                else -> sb.append(ch)
            }
        }
        return found
    }

    private fun decodeEscape(s: String, idx: Int, sb: StringBuilder): Int? {
        if (idx >= s.length) return null
        val esc = s[idx]
        if (esc == 'u') return decodeUnicodeEscape(s, idx + 1, sb)
        val decoded = decodeSimpleEscape(esc) ?: return null
        sb.append(decoded)
        return idx + 1
    }

    private fun parseHexCodeUnit(s: String, hexStart: Int): Char? {
        val end = hexStart + UNICODE_ESCAPE_LEN
        if (end > s.length) return null
        var validHex = true
        for (idx in hexStart..<end) {
            if (!isAsciiHexDigit(s[idx])) validHex = false
        }
        return if (validHex) Char(s.substring(hexStart, end).toInt(HEX_RADIX)) else null
    }

    private fun decodeUnicodeEscape(s: String, hexStart: Int, sb: StringBuilder): Int? {
        val unit = parseHexCodeUnit(s, hexStart) ?: return null
        val end = hexStart + UNICODE_ESCAPE_LEN
        return if (unit.isHighSurrogate()) {
            val lowUnit =
                if (s.startsWith("\\u", startIndex = end)) {
                    parseHexCodeUnit(s, end + 2)
                } else {
                    null
                }
            if (lowUnit != null && lowUnit.isLowSurrogate()) {
                sb.append(unit)
                sb.append(lowUnit)
                end + 2 + UNICODE_ESCAPE_LEN
            } else {
                sb.append(REPLACEMENT_CHAR)
                end
            }
        } else if (unit.isLowSurrogate()) {
            sb.append(REPLACEMENT_CHAR)
            end
        } else {
            sb.append(unit)
            end
        }
    }

    private fun decodeSimpleEscape(esc: Char): Char? =
        when (esc) {
            '"' -> '"'
            '\\' -> '\\'
            '/' -> '/'
            'b' -> '\b'
            'f' -> '\u000C'
            'n' -> '\n'
            'r' -> '\r'
            't' -> '\t'
            else -> null
        }

    private fun matchLiteralEnd(s: String, start: Int, lit: String): Int? =
        if (matchesLiteral(s, start, lit)) start + lit.length else null

    private fun skipValue(s: String, start: Int, depth: Int): Int? {
        if (depth > MAX_JSON_DEPTH) return null
        val i = skipWs(s, start)
        if (i >= s.length) return null
        return when (s[i]) {
            '"' -> parseStringAt(s, i)?.second
            '{' -> skipObject(s, i, depth)
            '[' -> skipArray(s, i, depth)
            't' -> matchLiteralEnd(s, i, "true")
            'f' -> matchLiteralEnd(s, i, "false")
            'n' -> matchLiteralEnd(s, i, "null")
            else -> skipNumber(s, i)
        }
    }

    private fun advanceContainer(s: String, afterVal: Int, closeChar: Char): Int? {
        val sep = skipWs(s, afterVal)
        if (sep >= s.length) return null
        return when (s[sep]) {
            closeChar -> -(sep + 1)
            ',' -> skipWs(s, sep + 1).takeIf { it < s.length && s[it] != closeChar }
            else -> null
        }
    }

    private fun skipObject(s: String, start: Int, depth: Int): Int? {
        var i = skipWs(s, start + 1)
        if (i < s.length && s[i] == '}') return i + 1
        var endIdx: Int? = null
        var failed = false
        while (endIdx == null && !failed) {
            val header = parseObjectFieldHeader(s, i)
            val afterVal = header?.let { skipValue(s, it.second, depth + 1) }
            val step = afterVal?.let { advanceContainer(s, it, '}') }
            when {
                step == null -> failed = true
                step < 0 -> endIdx = -step
                else -> i = step
            }
        }
        return endIdx
    }

    private fun skipArray(s: String, start: Int, depth: Int): Int? {
        var i = skipWs(s, start + 1)
        if (i < s.length && s[i] == ']') return i + 1
        var endIdx: Int? = null
        var failed = false
        while (endIdx == null && !failed) {
            val afterVal = skipValue(s, i, depth + 1)
            val step = afterVal?.let { advanceContainer(s, it, ']') }
            when {
                step == null -> failed = true
                step < 0 -> endIdx = -step
                else -> i = step
            }
        }
        return endIdx
    }

    private fun skipNumber(s: String, start: Int): Int? {
        var i = scanNumberIntPart(s, start) ?: return null
        if (i < s.length && s[i] == '.') {
            i = scanDigitsRequired(s, i + 1) ?: return null
        }
        if (i < s.length && (s[i] == 'e' || s[i] == 'E')) {
            var exp = i + 1
            if (exp < s.length && (s[exp] == '+' || s[exp] == '-')) exp += 1
            i = scanDigitsRequired(s, exp) ?: return null
        }
        return if (isValueBoundary(s, i)) i else null
    }

    private fun scanNumberIntPart(s: String, start: Int): Int? {
        var i = start
        if (i < s.length && s[i] == '-') i += 1
        if (i >= s.length) return null
        return when (s[i]) {
            '0' -> i + 1
            in '1'..'9' -> scanDigitsRequired(s, i)
            else -> null
        }
    }

    private fun scanDigitsRequired(s: String, start: Int): Int? {
        var i = start
        while (i < s.length && s[i] in '0'..'9') i += 1
        return if (i > start) i else null
    }

    private fun parseObjectFieldHeader(line: String, start: Int): Pair<String, Int>? {
        val (key, afterKey) = parseStringAt(line, start) ?: return null
        val colon = skipWs(line, afterKey)
        if (colon >= line.length || line[colon] != ':') return null
        return key to skipWs(line, colon + 1)
    }

    private fun advancePastFieldValue(line: String, valStart: Int): Int? {
        val afterVal = skipValue(line, valStart, 1) ?: return null
        val next = skipWs(line, afterVal)
        if (next >= line.length) return null
        return when (line[next]) {
            ',' -> skipWs(line, next + 1).takeIf { it < line.length && line[it] != '}' }
            '}' -> next
            else -> null
        }
    }

    private fun findFieldValueStart(line: String, targetKey: String): Int? {
        var i = skipWs(line, 0)
        if (i >= line.length || line[i] != '{') return null
        i = skipWs(line, i + 1)
        var found: Int? = null
        while (found == null && i in line.indices && line[i] != '}') {
            val header = parseObjectFieldHeader(line, i)
            when {
                header == null -> i = line.length
                header.first == targetKey -> found = header.second
                else -> i = advancePastFieldValue(line, header.second) ?: line.length
            }
        }
        return found
    }
}
