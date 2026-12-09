# The Licorne programming language 🦄

Licorne is an experimental Kotlin-like programming language exploring refinement types and language-based support 
for lightweight verification.

**[Language tour](./licorne-docs/language-tour.md) | [Example program](https://github.com/ValentinAebi/licorne-calculator-example)**

Some of Licorne's features:
 - Refinement types: `Int with it % 2 == 0`
 - Dependent integer range types: `[0 ..< array.length()]`
 - Nullable/non-nullable types
 - Function-wide bidirectional type inference
 - Smart casts (think of Kotlin's smart casts, but generalized to refinement types)
 - Automated type simplification
 - Constrained generics, with covariance and contravariance
 - Union and intersection types: `A | B`, `A & B`


## Disclaimer
Licorne is an early stage research language. It is quite unstable and we expect its compiler and standard library 
to contain bugs. You're of course still welcome to try it out!


## Code examples

Example programs: [toy calculator](https://github.com/ValentinAebi/licorne-calculator-example), [sudoku solver](https://github.com/ValentinAebi/licorne-sudoku-example)

More code examples can be found in the test resource directories 
[here (typecheck tests)](licorne-compiler/src/test/res/analyzer-tests) and 
[here (full compilation tests)](licorne-compiler/src/test/res/execution-tests).


## Installation instructions

*This section contains instructions to install Licorne from a pre-built jar file. If you want to build the compiler,
see the [dedicated document](./licorne-docs/compiler-build-instructions.md) instead.*

Requirements: Java ≥ 25

1. Download the latest release and extract its content.
2. Set the `LICORNE_HOME` environment variable to point to the root directory `.../licorne-v0.3.x`. 
This directory should contain the `licorne-stdlib` folder and the jar of the compiler. If you don't want to or cannot set the 
environment variable, you can use the `licorne-root` compiler flag instead (`-licorne-root=.../licorne-v0.3.x`).
3. Copy the compiler jar to the root directory of your Licorne program.

From the root folder of your Licorne program, you can now compile the code using 
`java -jar licorne-compiler.jar compile` or `java -jar licorne-compiler.jar run` 
(assuming that your sources are located in `./src`).
You can use the compiler's help command `java -jar .\licorne-compiler.jar help` to learn about the available commands
and their options, e.g. how to pass arguments to the program.
Depending on your OS/terminal, you might need to wrap the (entire) command in quotes if you pass options or arguments, 
e.g. `java -jar .\licorne-compiler.jar "run -timing=STDOUT -ir-dir=./debug-ircorne"`.

Note that Licorne recompiles the standard library on every compilation run. It is thus normal if compiling even a small 
program takes a few seconds.


## SMT solver integration

Licorne uses [Z3](https://github.com/z3prover/z3) via the [KSMT](https://github.com/UnitTestBot/ksmt) API. KSMT bundles Z3 into the compiler jar, so there is no need to install it separately.


## Research papers

[Practical range refinement types with inference](https://arxiv.org/abs/2607.00824) (SEFM 2026)


## Project name and history

"Licorne" stands for "<b>L</b>ightweight <b>I</b>nferen<b>C</b>e <b>O</b>f <b>R</b>efi<b>NE</b>ments", and means "unicorn" in French.

Licorne evolved from a toy language called Rattlesnake:
[[Grattlesnake v0.2](https://github.com/epfl-systemf/grattlesnake-lang)],
[[Rattlesnake v0.1](https://github.com/ValentinAebi/licorne-lang/tree/rattlesnake-v0.1)].
