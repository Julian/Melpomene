# Melpomene Suite Adapter for Kotlin / JVM (`mel-suite`)

Zero-dependency [Melpomene Worker Protocol v1](../README.md) adapter for Kotlin and the JVM (`com.grayvines.melpomene:mel-suite`, versioned in lockstep with Melpomene via [`VERSION`](../../VERSION)).

- **Zero runtime dependencies** beyond the Kotlin standard library.
- **JVM 17+ bytecode target** (compiled with `-Xjdk-release=17` and `-Werror`).
- **Native `suspend` support** (`runMainSuspend`, `runMainSuspendWith`, `runSuspend`, `runSuspendWith`).
- **Zero-overhead post-loop finishing & scoped timing** (`measureThen`, `measureEachThen`, `measureScoped` / `measureScopedThen` with `ScopeTimer.time`) keeps setup, structured coroutine/resource teardown (`coroutineScope`, `use`), and result formatting strictly outside both the timer and `MEL_TIMING_FD` profiling windows.
- **Stdout isolation** redirects `System.out` to `System.err` during `runMain*` sessions and always restores `System.out` on return or error.

## Installation

### Gradle dependency

```kotlin
dependencies {
    implementation("com.grayvines.melpomene:mel-suite:<version>")
}
```

### Local Gradle composite build

In `settings.gradle.kts`:

```kotlin
includeBuild("../../Melpomene/adapters/kotlin")
```

And in your module's `build.gradle.kts`:

```kotlin
dependencies {
    testImplementation("com.grayvines.melpomene:mel-suite")
}
```

### Single-file drop-in

Copy [`src/main/kotlin/com/grayvines/melpomene/MelSuite.kt`](src/main/kotlin/com/grayvines/melpomene/MelSuite.kt) directly into any Kotlin/JVM source tree (zero external imports).

## Usage

### Lazy init, untimed hooks, and `measureThen` / `measureEachThen`

```kotlin
import com.grayvines.melpomene.MelSuite

fun main() {
    MelSuite.runMainWith { init, suite ->
        if (init.isList) {
            suite.caseMeta("parse[large]")
            suite.caseMeta("db[cold]", MelSuite.CaseOpts(cold = true))
            return@runMainWith
        }

        if (init.selected("parse[large]")) {
            val payload = loadFixture()
            suite.caseTimed("parse[large]") { ctx ->
                ctx.measureThen(finish = { doc -> MelSuite.RunOut(parity = doc.checksum) }) {
                    parse(payload)
                }
            }
        }

        if (init.selected("db[cold]")) {
            suite.caseTimed("db[cold]", MelSuite.CaseOpts(cold = true)) { ctx ->
                ctx.measureEachThen(
                    setup = { openTempDb() },
                    teardown = { db -> db.close() },
                    finish = { rows -> MelSuite.RunOut(parity = rows.size) },
                ) { db ->
                    db.queryAll()
                }
            }
        }
    }
}
```

### Custom stream sessions (`runSuspendWith` / `runWith`)

Drive the protocol directly over arbitrary `Reader`/`Writer` streams without touching `System.in`/`System.out` (ideal for tests or embedded harnesses):

```kotlin
import com.grayvines.melpomene.MelSuite
import java.io.StringReader
import java.io.StringWriter

suspend fun runInMemory(input: String): String {
    val output = StringWriter()
    MelSuite.runSuspendWith(StringReader(input), output) { _, suite ->
        suite.case("fib") { MelSuite.RunOut(parity = 55) }
    }
    return output.toString()
}
```

## Development

Requires Gradle 9+ (matching Kotlin 2.5.0 and JUnit 6.1.3):

```sh
# Run tests and install into ~/.m2
gradle test publishToMavenLocal --configuration-cache
```
