import org.gradle.api.tasks.compile.JavaCompile
import org.gradle.api.tasks.testing.logging.TestExceptionFormat
import org.gradle.jvm.tasks.Jar
import org.jetbrains.kotlin.gradle.dsl.JvmTarget

plugins {
    kotlin("jvm") version "2.5.0"
    `maven-publish`
    signing
}

group = "com.grayvines.melpomene"

fun Provider<String>.normalizedVersion(): Provider<String> =
    map { it.trim() }.filter { it.isNotEmpty() && it != Project.DEFAULT_VERSION }

val rootVersionFile = layout.projectDirectory.file("../../VERSION")

val cliVersion =
    providers.gradleProperty("melVersion").normalizedVersion().let { scoped ->
        if (gradle.parent == null) {
            scoped.orElse(providers.gradleProperty("version").normalizedVersion())
        } else {
            scoped
        }
    }

version =
    cliVersion
        .orElse(providers.environmentVariable("MEL_VERSION").normalizedVersion())
        .orElse(providers.fileContents(rootVersionFile).asText.normalizedVersion())
        .orElse("0.0.0-dev")
        .get()

java {
    sourceCompatibility = JavaVersion.VERSION_17
    targetCompatibility = JavaVersion.VERSION_17
    withSourcesJar()
    // Satisfies Maven Central's javadoc artifact requirement without adding a Dokka dependency.
    withJavadocJar()
}

tasks.withType<JavaCompile>().configureEach { options.release.set(17) }

kotlin {
    compilerOptions {
        jvmTarget.set(JvmTarget.JVM_17)
        allWarningsAsErrors.set(true)
        freeCompilerArgs.add("-Xjdk-release=17")
    }
}

val rootLicense = layout.projectDirectory.file("../../LICENSE")

tasks.withType<Jar>().configureEach { from(rootLicense) { into("META-INF") } }

dependencies {
    testImplementation("org.junit.jupiter:junit-jupiter:6.1.3")
    testRuntimeOnly("org.junit.platform:junit-platform-launcher:6.1.3")
}

tasks.test {
    useJUnitPlatform()
    testLogging {
        events("failed")
        exceptionFormat = TestExceptionFormat.FULL
    }
}

publishing {
    repositories {
        maven {
            name = "staging"
            url = uri(layout.buildDirectory.dir("staging-deploy"))
        }
    }
    publications {
        create<MavenPublication>("mavenJava") {
            from(components["java"])
            pom {
                name.set("Melpomene Suite Adapter (Kotlin/JVM)")
                description.set(
                    "Zero-dependency Melpomene Worker Protocol v1 benchmark suite adapter for Kotlin and JVM"
                )
                url.set("https://github.com/Julian/Melpomene")
                licenses {
                    license {
                        name.set("MIT License")
                        url.set("https://opensource.org/license/mit")
                    }
                }
                developers {
                    developer {
                        id.set("Julian")
                        name.set("Julian Berman")
                        url.set("https://github.com/Julian")
                    }
                }
                scm {
                    connection.set("scm:git:git://github.com/Julian/Melpomene.git")
                    developerConnection.set("scm:git:ssh://git@github.com/Julian/Melpomene.git")
                    url.set("https://github.com/Julian/Melpomene")
                }
            }
        }
    }
}

fun nonBlankPropOrEnv(prop: String, env: String): String? =
    providers
        .gradleProperty(prop)
        .filter { it.isNotBlank() }
        .orElse(providers.environmentVariable(env).filter { it.isNotBlank() })
        .orNull

val signingKey =
    nonBlankPropOrEnv("signingInMemoryKey", "SIGNING_KEY")?.let { raw ->
        val trimmed = raw.trimStart('\uFEFF').trim()
        val resolved =
            if (trimmed.startsWith("-----BEGIN PGP")) {
                trimmed
            } else {
                runCatching {
                        String(java.util.Base64.getMimeDecoder().decode(trimmed), Charsets.UTF_8)
                            .trimStart('\uFEFF')
                            .trim()
                    }
                    .getOrNull()
                    ?.takeIf { it.startsWith("-----BEGIN PGP") }
            }
        requireNotNull(resolved) {
            "SIGNING_KEY / signingInMemoryKey must be an ASCII-armored PGP private key (raw or Base64-encoded)."
        }
    }
val signingKeyId =
    nonBlankPropOrEnv("signingInMemoryKeyId", "SIGNING_KEY_ID")?.let { raw ->
        val hex = raw.filterNot(Char::isWhitespace).removePrefix("0x").removePrefix("0X")
        require(
            hex.length >= 8 && hex.all { it in '0'..'9' || it in 'a'..'f' || it in 'A'..'F' }
        ) {
            "SIGNING_KEY_ID / signingInMemoryKeyId must contain at least 8 hexadecimal characters."
        }
        hex.takeLast(8).uppercase()
    }
val signingPassword =
    nonBlankPropOrEnv("signingInMemoryKeyPassword", "SIGNING_KEY_PASSWORD").orEmpty()
val hasGpgKeyId = providers.gradleProperty("signing.keyId").filter { it.isNotBlank() }.isPresent

signing {
    isRequired = signingKey != null || hasGpgKeyId
    if (signingKey != null) {
        if (signingKeyId != null) {
            useInMemoryPgpKeys(signingKeyId, signingKey, signingPassword)
        } else {
            useInMemoryPgpKeys(signingKey, signingPassword)
        }
    }
    if (isRequired) {
        sign(publishing.publications["mavenJava"])
    }
}
