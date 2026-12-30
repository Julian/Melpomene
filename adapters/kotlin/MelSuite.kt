// Zero-dependency Melpomene Worker Protocol v1 adapter for Kotlin / JVM.
//
// Drop this single file into a Kotlin/JVM benchmark module (add a `package ...` declaration
// at the top when using from a named package) and compose cases directly:
//   fun main() {
//       MelSuite().apply {
//           case("solve_42", cold = false) {
//               MelSuite.RunOut(parity = "ok", diagnostics = mapOf("nodes" to 42))
//           }
//       }.runMain()
//   }

import java.io.BufferedReader
import java.io.BufferedWriter
import java.io.InputStreamReader
import java.io.OutputStreamWriter

class MelSuite {
    data class RunOut(
        val parity: Any? = null,
        val extraInfo: Map<String, Any?>? = null,
        val diagnostics: Map<String, Any?>? = null,
    )

    private data class Entry(
        val id: String,
        val group: String,
        val skipped: String?,
        val cold: Boolean,
        val iters: Int?,
        val minIters: Int?,
        val maxIters: Int?,
        val warmupIters: Int?,
        val maxWarmupMs: Int?,
        val rounds: Int?,
        val targetMs: Int?,
        val extraInfo: Map<String, Any?>?,
        val diagnostics: Map<String, Any?>?,
        val body: (() -> RunOut)?,
    )

    private val entries = mutableListOf<Entry>()
    private val seen = mutableSetOf<String>()

    private fun defaultGroup(id: String): String {
        var best = id.length
        for (sep in listOf("[", "::")) {
            val idx = id.indexOf(sep)
            if (idx > 0 && idx < best) best = idx
        }
        return if (best < id.length) id.substring(0, best) else id
    }

    fun case(
        id: String,
        group: String? = null,
        cold: Boolean = false,
        iters: Int? = null,
        minIters: Int? = null,
        maxIters: Int? = null,
        warmupIters: Int? = null,
        maxWarmupMs: Int? = null,
        rounds: Int? = null,
        targetMs: Int? = null,
        extraInfo: Map<String, Any?>? = null,
        diagnostics: Map<String, Any?>? = null,
        body: () -> RunOut,
    ) {
        require(seen.add(id)) { "duplicate suite case id: $id" }
        entries.add(
            Entry(
                id = id,
                group = group ?: defaultGroup(id),
                skipped = null,
                cold = cold,
                iters = iters,
                minIters = minIters,
                maxIters = maxIters,
                warmupIters = warmupIters,
                maxWarmupMs = maxWarmupMs,
                rounds = rounds,
                targetMs = targetMs,
                extraInfo = extraInfo,
                diagnostics = diagnostics,
                body = body,
            )
        )
    }

    fun skip(
        id: String,
        reason: String = "skipped",
        group: String? = null,
        extraInfo: Map<String, Any?>? = null,
        diagnostics: Map<String, Any?>? = null,
    ) {
        require(seen.add(id)) { "duplicate suite case id: $id" }
        entries.add(
            Entry(
                id = id,
                group = group ?: defaultGroup(id),
                skipped = reason.ifEmpty { "skipped" },
                cold = false,
                iters = null,
                minIters = null,
                maxIters = null,
                warmupIters = null,
                maxWarmupMs = null,
                rounds = null,
                targetMs = null,
                extraInfo = extraInfo,
                diagnostics = diagnostics,
                body = null,
            )
        )
    }

    fun runMain() {
        val protoOut = System.out
        // Redirect user `println(...)` calls to stderr so JSONL protocol replies on real stdout stay clean.
        System.setOut(System.err)
        val reader = BufferedReader(InputStreamReader(System.`in`, Charsets.UTF_8))
        val writer = BufferedWriter(OutputStreamWriter(protoOut, Charsets.UTF_8))
        try {
            while (true) {
                val raw = reader.readLine() ?: break
                val line = raw.trim()
                if (line.isEmpty()) continue
                when (val cmd = extractJsonString(line, "cmd")) {
                    "init" -> {
                        val casesJson = entries.map { e ->
                            buildMap<String, Any?> {
                                put("id", e.id)
                                put("group", e.group)
                                e.skipped?.let { put("skipped", it) }
                                if (e.cold) put("cold", true)
                                e.iters?.let { put("iters", it) }
                                e.minIters?.let { put("min_iters", it) }
                                e.maxIters?.let { put("max_iters", it) }
                                e.warmupIters?.let { put("warmup_iters", it) }
                                e.maxWarmupMs?.let { put("max_warmup_ms", it) }
                                e.rounds?.let { put("rounds", it) }
                                e.targetMs?.let { put("target_ms", it) }
                                e.extraInfo?.let { put("extra_info", it) }
                                e.diagnostics?.let { put("diagnostics", it) }
                            }
                        }
                        val reply = mapOf(
                            "protocol" to 1,
                            "cases" to casesJson,
                            "capabilities" to listOf("gc"),
                            "runtime" to mapOf("jit" to true, "jit_min_iters" to 2000),
                        )
                        writer.write(toJson(reply))
                        writer.newLine()
                        writer.flush()
                    }
                    "gc" -> {
                        System.gc()
                        writer.write("""{"ok":true}""")
                        writer.newLine()
                        writer.flush()
                    }
                    "run" -> {
                        val idxLong = extractJsonLong(line, "idx") ?: error("missing idx")
                        val iters = extractJsonLong(line, "iters") ?: error("missing iters")
                        require(idxLong in 0L until entries.size.toLong()) { "case idx out of range: $idxLong" }
                        require(iters >= 1L) { "invalid iters: $iters" }
                        val entry = entries[idxLong.toInt()]
                        val fn = entry.body ?: error("cannot run skipped case '${entry.id}'")
                        val t0 = System.nanoTime()
                        var last = RunOut()
                        var i = 0L
                        while (i < iters) {
                            last = fn()
                            i++
                        }
                        val totalNs = System.nanoTime() - t0
                        val rep = buildMap<String, Any?> {
                            put("iters", iters)
                            put("total_ns", totalNs)
                            last.parity?.let { put("parity", it) }
                            (last.extraInfo ?: entry.extraInfo)?.let { put("extra_info", it) }
                            last.diagnostics?.let { put("diagnostics", it) }
                        }
                        writer.write(toJson(rep))
                        writer.newLine()
                        writer.flush()
                    }
                    "quit" -> return
                    else -> error("unknown worker command: $cmd")
                }
            }
        } finally {
            writer.flush()
            System.setOut(protoOut)
        }
    }

    companion object {
        private fun escapeJson(s: String): String = buildString(s.length + 2) {
            append('"')
            for (ch in s) {
                when (ch) {
                    '"' -> append("\\\"")
                    '\\' -> append("\\\\")
                    '\n' -> append("\\n")
                    '\r' -> append("\\r")
                    '\t' -> append("\\t")
                    else -> if (ch.code < 0x20) append("\\u").append(ch.code.toString(16).padStart(4, '0')) else append(ch)
                }
            }
            append('"')
        }

        private fun toJson(v: Any?): String = when (v) {
            null -> "null"
            is Boolean, is Int, is Long, is Short, is Byte -> v.toString()
            is Double -> {
                require(v.isFinite()) { "non-finite Double in JSON output: $v" }
                v.toString()
            }
            is Float -> {
                require(v.isFinite()) { "non-finite Float in JSON output: $v" }
                v.toString()
            }
            is String -> escapeJson(v)
            is Iterable<*> -> v.joinToString(",", "[", "]") { toJson(it) }
            is Array<*> -> v.joinToString(",", "[", "]") { toJson(it) }
            is IntArray -> v.joinToString(",", "[", "]")
            is LongArray -> v.joinToString(",", "[", "]")
            is DoubleArray -> v.joinToString(",", "[", "]") { toJson(it) }
            is FloatArray -> v.joinToString(",", "[", "]") { toJson(it) }
            is BooleanArray -> v.joinToString(",", "[", "]")
            is ShortArray -> v.joinToString(",", "[", "]")
            is ByteArray -> v.joinToString(",", "[", "]")
            is Map<*, *> -> v.entries.joinToString(",", "{", "}") { (k, mv) ->
                "${escapeJson(k.toString())}:${toJson(mv)}"
            }
            else -> escapeJson(v.toString())
        }

        private fun skipWs(s: String, start: Int): Int {
            var i = start
            while (i < s.length && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r' || s[i] == '\n')) i++
            return i
        }

        private fun parseJsonStringAt(s: String, start: Int): Pair<String, Int>? {
            if (start >= s.length || s[start] != '"') return null
            var i = start + 1
            val sb = StringBuilder()
            while (i < s.length) {
                val c = s[i++]
                when (c) {
                    '"' -> return sb.toString() to i
                    '\\' -> {
                        if (i >= s.length) return null
                        when (val e = s[i++]) {
                            '"' -> sb.append('"')
                            '\\' -> sb.append('\\')
                            '/' -> sb.append('/')
                            'b' -> sb.append('\b')
                            'f' -> sb.append('\u000C')
                            'n' -> sb.append('\n')
                            'r' -> sb.append('\r')
                            't' -> sb.append('\t')
                            'u' -> {
                                if (i + 4 > s.length) return null
                                val cp = s.substring(i, i + 4).toIntOrNull(16) ?: return null
                                sb.append(Char(cp))
                                i += 4
                            }
                            else -> sb.append(e)
                        }
                    }
                    else -> sb.append(c)
                }
            }
            return null
        }

        private fun skipJsonValue(s: String, start: Int): Int? {
            val i = skipWs(s, start)
            if (i >= s.length) return null
            return when (s[i]) {
                '"' -> parseJsonStringAt(s, i)?.second
                '{', '[' -> {
                    var depth = 0
                    var j = i
                    while (j < s.length) {
                        when (s[j]) {
                            '"' -> j = parseJsonStringAt(s, j)?.second ?: return null
                            '{', '[' -> { depth++; j++ }
                            '}', ']' -> {
                                depth--
                                j++
                                if (depth == 0) return j
                            }
                            else -> j++
                        }
                    }
                    null
                }
                else -> {
                    var j = i
                    while (j < s.length && s[j] != ',' && s[j] != '}' && s[j] != ']' &&
                        s[j] != ' ' && s[j] != '\t' && s[j] != '\r' && s[j] != '\n'
                    ) j++
                    j
                }
            }
        }

        // Top-level JSON object scanner that respects string literals and nested objects/arrays.
        private fun findFieldValueStart(line: String, targetKey: String): Int? {
            var i = skipWs(line, 0)
            if (i >= line.length || line[i] != '{') return null
            i = skipWs(line, i + 1)
            while (i < line.length) {
                if (line[i] == '}') return null
                val (key, afterKey) = parseJsonStringAt(line, i) ?: return null
                val colon = skipWs(line, afterKey)
                if (colon >= line.length || line[colon] != ':') return null
                val valStart = skipWs(line, colon + 1)
                if (key == targetKey) return valStart
                val afterVal = skipJsonValue(line, valStart) ?: return null
                i = skipWs(line, afterVal)
                if (i < line.length && line[i] == ',') i = skipWs(line, i + 1)
            }
            return null
        }

        private fun extractJsonString(line: String, key: String): String? {
            val start = findFieldValueStart(line, key) ?: return null
            return parseJsonStringAt(line, start)?.first
        }

        private fun extractJsonLong(line: String, key: String): Long? {
            var i = findFieldValueStart(line, key) ?: return null
            val start = i
            while (i < line.length && line[i] in '0'..'9') i++
            return if (i > start) line.substring(start, i).toLongOrNull() else null
        }
    }
}
