// Canonical Worker Protocol v1 conformance fixture for the Kotlin/JVM adapter.
// Lives in `src/test/kotlin` so it compiles with `testClasses` and never enters the published JAR.

package com.grayvines.melpomene

import java.io.File
import java.util.Locale

private const val UNTIMED_SLEEP_MS = 40L
private const val HUGE_DIAG_LEN = 16_500

private fun fastOpts(): MelSuite.CaseOpts =
    MelSuite.CaseOpts(
        group = "core",
        cold = true,
        iters = 2,
        minIters = 1,
        maxIters = 8,
        warmupIters = 0,
        maxWarmupMs = 50,
        rounds = 2,
        targetMs = 25,
        extraInfo = mapOf("flavor" to "fast"),
        diagnostics = mapOf("static_key" to 1),
    )

fun main() {
    val runtimeOpts =
        MelSuite.RuntimeOpts(
            jit = false,
            jitMinIters = null,
            minWarmIters = 4,
            minWarmMs = 12,
        )

    MelSuite.runMainWith(runtime = runtimeOpts) { init, s ->
        if (init.isList) {
            s.caseMeta("core[fast]", fastOpts())
            s.caseMeta(
                "core[slow]",
                MelSuite.CaseOpts(group = "core", extraInfo = mapOf("flavor" to "slow")),
            )
            s.caseMeta("math::sum", MelSuite.CaseOpts(iters = 3, warmupIters = 0))
            s.caseMeta("meta[only]")
            s.skip("disabled[one]", "not enabled", MelSuite.CaseOpts(group = "disabled"))
            s.caseMeta("bad[diag]")
            s.caseMeta("err[boom]")
            return@runMainWith
        }

        if (System.getenv("MEL_CONF_FAIL_ON_SETUP") == "1") {
            error("setup-failed: heavy init disabled")
        }

        if (init.selected("core[fast]")) {
            s.caseTimed("core[fast]", fastOpts()) { ctx ->
                ctx.measureEachThen(
                    setup = { i ->
                        Thread.sleep(UNTIMED_SLEEP_MS)
                        i + 1
                    },
                    teardown = { _ -> Thread.sleep(UNTIMED_SLEEP_MS) },
                    finish = { last ->
                        Thread.sleep(UNTIMED_SLEEP_MS)
                        val phaseWire = ctx.phase.name.lowercase(Locale.US)
                        val roundVal = ctx.round ?: 0
                        MelSuite.RunOut(
                            parity = "fast:$phaseWire:r$roundVal:s${init.seed}:v$last",
                            diagnostics = mapOf("iters" to ctx.iters, "phase" to phaseWire),
                        )
                    },
                ) { st ->
                    st * 10
                }
            }
        }

        if (init.selected("core[slow]")) {
            s.caseTimed(
                "core[slow]",
                MelSuite.CaseOpts(group = "core", extraInfo = mapOf("flavor" to "slow")),
            ) { ctx ->
                ctx.measure {
                    MelSuite.RunOut(parity = "slow_ok", extraInfo = mapOf("override" to true))
                }
            }
        }

        if (init.selected("math::sum")) {
            s.case("math::sum", MelSuite.CaseOpts(iters = 3, warmupIters = 0)) {
                MelSuite.RunOut(parity = "sum=42")
            }
        }

        if (init.selected("meta[only]")) {
            s.caseMeta("meta[only]")
        }

        if (init.selected("disabled[one]")) {
            s.skip("disabled[one]", "not enabled", MelSuite.CaseOpts(group = "disabled"))
        }

        if (init.selected("bad[diag]")) {
            val huge = "x".repeat(HUGE_DIAG_LEN)
            s.caseTimed("bad[diag]") { _ ->
                MelSuite.TimedOut(totalNs = 1L, out = MelSuite.RunOut(diagnostics = mapOf("blob" to huge)))
            }
        }

        if (init.selected("err[boom]")) {
            val marker = System.getenv("MEL_CONF_TEARDOWN_MARKER").orEmpty()
            s.caseTimed("err[boom]") { ctx ->
                ctx.measureEach(
                    setup = { i -> i },
                    teardown = { _ ->
                        if (marker.isNotEmpty()) {
                            File(marker).writeText("teardown-ran\n")
                        }
                        error("secondary-teardown-boom")
                    },
                ) { _ ->
                    error("primary-work-boom")
                }
            }
        }
    }
}
