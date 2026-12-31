import com.vanniktech.maven.publish.JavadocJar
import com.vanniktech.maven.publish.KotlinJvm
import com.vanniktech.maven.publish.SourcesJar
import org.gradle.api.tasks.compile.JavaCompile
import org.gradle.api.tasks.testing.logging.TestExceptionFormat
import org.gradle.jvm.tasks.Jar
import org.jetbrains.kotlin.gradle.dsl.JvmTarget

plugins {
    kotlin("jvm") version "2.5.0"
    id("com.vanniktech.maven.publish") version "0.37.0"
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

mavenPublishing {
    configure(
        KotlinJvm(
            javadocJar = JavadocJar.Empty(),
            sourcesJar = SourcesJar.Sources(),
        )
    )
    publishToMavenCentral(automaticRelease = true)
    coordinates(group.toString(), project.name, version.toString())

    pom {
        name.set("Melpomene Suite Adapter (Kotlin/JVM)")
        description.set(
            "Zero-dependency Melpomene Worker Protocol v1 benchmark suite adapter for Kotlin and JVM"
        )
        inceptionYear.set("2026")
        url.set("https://github.com/Julian/Melpomene")
        licenses {
            license {
                name.set("MIT License")
                url.set("https://opensource.org/license/mit")
                distribution.set("https://opensource.org/license/mit")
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
