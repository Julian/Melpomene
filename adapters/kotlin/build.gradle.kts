import com.vanniktech.maven.publish.JavadocJar
import com.vanniktech.maven.publish.KotlinJvm
import com.vanniktech.maven.publish.SourcesJar
import java.io.File
import org.gradle.api.DefaultTask
import org.gradle.api.file.ConfigurableFileCollection
import org.gradle.api.file.RegularFileProperty
import org.gradle.api.tasks.InputFiles
import org.gradle.api.tasks.OutputFile
import org.gradle.api.tasks.PathSensitive
import org.gradle.api.tasks.PathSensitivity
import org.gradle.api.tasks.TaskAction
import org.gradle.api.tasks.compile.JavaCompile
import org.gradle.api.tasks.testing.logging.TestExceptionFormat
import org.gradle.jvm.tasks.Jar
import org.gradle.work.DisableCachingByDefault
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

@DisableCachingByDefault(because = "Writes machine-local absolute classpath paths")
abstract class WriteConformanceClasspathTask : DefaultTask() {
    @get:InputFiles
    @get:PathSensitive(PathSensitivity.ABSOLUTE)
    abstract val runtimeClasspath: ConfigurableFileCollection

    @get:OutputFile
    abstract val outputFile: RegularFileProperty

    @TaskAction
    fun writeClasspath() {
        val cp =
            runtimeClasspath.files
                .filter { it.exists() }
                .joinToString(File.pathSeparator) { it.absolutePath }
        val out = outputFile.get().asFile
        out.parentFile.mkdirs()
        out.writeText(cp)
    }
}

tasks.register<WriteConformanceClasspathTask>("writeConformanceClasspath") {
    group = "verification"
    description = "Writes the compiled test runtime classpath for cross-adapter conformance runs."
    runtimeClasspath.from(sourceSets.test.get().runtimeClasspath)
    outputFile.set(layout.buildDirectory.file("conformance-classpath.txt"))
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
