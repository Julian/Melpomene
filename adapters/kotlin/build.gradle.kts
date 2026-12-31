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

val signingKey = nonBlankPropOrEnv("signingInMemoryKey", "SIGNING_KEY")
val signingKeyId = nonBlankPropOrEnv("signingInMemoryKeyId", "SIGNING_KEY_ID")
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
