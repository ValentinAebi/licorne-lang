## Building the Licorne compiler

*This document contains instructions to build the Licorne compiler.
If you just want to try out Licorne, see the installation instructions in the [README](../README.md) instead.*

*These instructions are best effort and might not be up-to-date. In case of doubt please consider referring to the [CI workflow file](./.github/workflows/ci.yml).*

Requirements:
- Java >= 25
- Scala >= 3.8.0
- sbt

To build the compiler, run `sbt clean assembly` in the [`licorne-compiler` directory](./licorne-compiler). The Licorne compiler can then be found as a jar file in the [`licorne-compiler/target/scala-<version>` directory](./licorne-compiler/target/scala-3.8.0).

To type-check a program using the (jar of the) compiler, run `java -jar licorne-compiler.jar compile src_file.lic` (or `java -jar licorne-compiler.jar compile src/*` to compile all files in `./src`).

In order for the compiler to be able to find the sources of the standard library, you need to set the `LICORNE_HOME`
environment variable on the host machine, which should point to this directory.
Alternatively, you can use the `licorne-root` compiler flag.

If you want to use the parts of the standard library that are written in Java (currently only file IO), you need to compile them separately, using `javac`.
For those, Licorne expects the class files to be in the same directory as the corresponding Java source files.

Compiler help command: `java -jar .\licorne-compiler.jar help`
