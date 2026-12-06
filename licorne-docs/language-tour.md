# Licorne language tour

- [Disclaimer](#disclaimer)
- [Design principles](#design-principles)
- [Language features](#language-features)
    - [Packages, Imports](#packages-imports)
    - [Classes, Interfaces, Datatypes](#classes-interfaces-datatypes)
    - [Visibility](#visibility)
    - [Types, Type aliases](#types-type-aliases)
        - [Primitive types](#primitive-types)
        - [Type aliases](#type-aliases)
        - [Generics, Type parameter bounds, Variance](#generics-type-parameter-bounds-variance)
        - [Refinement types, Range types](#refinement-types-range-types)
        - [Nullable types](#nullable-types)
        - [Almost-primitive types](#almost-primitive-types)
        - [Closure types](#closure-types)
        - [Union and intersection types](#union-and-intersection-types)
        - [Ternary types](#ternary-types)
    - [Primitive operations](#primitive-operations)
    - [Functions](#functions)
    - [Variables, Control-flow, Smart-casts](#variables-control-flow-smart-casts)
    - [Casts, Hybrid casts](#casts-hybrid-casts)
    - [Arrays](#arrays)
    - [Error handling, `panic`](#error-handling-panic)
    - [Higher-order functions, Closures](#higher-order-functions-closures)
    - [Purity](#purity)
- [Integer handling modes](#integer-handling-modes)
- [Overview of the standard library](#overview-of-the-standard-library)
    - [`licorne.closures`](#licorneclosures)
    - [`licorne.core`](#licornecore)
    - [`licorne.collections`](#licornecollections)
    - [`licorne.io`](#licorneio)

---

## Disclaimer
Licorne is an early stage research language. Its implementation probably contains a fair amount of bugs. 
Furthermore, the language is subject to frequent changes, and it's possible that the 
language tour does not stay completely up-to-date when the language evolves.

---

## Design principles

Licorne is an experimental general-purpose language that integrates lightweight verification techniques while 
aiming to stay easy to use for non-experts of formal methods. Its design draws ideas from 
Kotlin (it also inherits most of Kotlin's syntax), Scala, and to a lesser extent Java and Rust. Licorne aims 
at generalizing Kotlin's mechanisms like smart casts and non-nullable types to enforce more complex 
properties, expressed as refinement types. Its core design principles are as follows:

- **Expressive types**: types can be refined using arbitrary properties, as long as they are provably pure.
- **Flow-sensitivity** is the general case (not a special case like Kotlin's smart-casts): 
types are assigned to variable occurrences rather than to variables themselves.
- **Style-agnosticism**: Licorne should, to the extent to which this is possible, be able to reason 
about any reasonable way of writing a piece of code, rather than only supporting a specific style. The most 
obvious example is that imperative patterns like loops are supported even in the presence of refinements, 
rather than enforcing a purely functional style.
- **Low rigidity and annotation overhead**: developers should be able to write, modify, read, and understand code 
easily, without having to rely on an AI agent every time they touch the codebase. The code should thus not be cluttered 
with annotations and assertions that make the code harder to read and need to be updated on every change in the 
neighboring code. Type inference should aim to infer most types, but its aggressivity should be limited to avoid 
nonsensical types in error messages when typing fails.

It's worth noting that Licorne's type-checker runs on a (control-flow preserving) SSA intermediate representation 
rather than an AST as in classic compilers.

As a rule of thumb, if you know Kotlin and recognize a Kotlin construct in Licorne, then it probably 
works the same way.

---

## Language features

Note: in the following, the pairs of words *method/function*, as well as *closure/lambda*, are used interchangeably.

### Packages, Imports

Licorne files are organized in packages, which should be declared at the top of every file. Files without a package 
declaration are considered parts of the default package. The compiler checks that the declared package is consistent 
with the directory containing the file (unless specified otherwise, see the corresponding compiler option).

Types declared in the same package are accessible without imports. Types defined in other packages should be 
explicitly imported. Also methods defined on objects can be imported. Wildcard imports are supported only for 
methods. Types defined in the `licorne.core` package of the standard library are imported automatically in 
every file, unless they are shadowed by a local type definition. Also, some methods like `Console.println` are 
automatically imported.

```kotlin
package com.example                     // current file belongs to com.example

import licorne.collections.ArrayList    // import ArrayList type
import SomeObject.bar                   // import bar method defined in SomeObject
import AnotherObject.*                  // import all methods defined in AnotherObject
```


### Classes, Interfaces, Datatypes

Licorne supports object-oriented constructs: **classes, interfaces, and (singleton) objects**.
It also supports datatypes: **sealed interfaces** implemented by **data classes**.

Interfaces can define methods that their descendants must implement.
A class can subtype an arbitrary number of interfaces and interfaces can subtype other interfaces
(as long as there is no cycle). All classes subtype `licorne.core.AnyObj`.
Data classes can subtype all interfaces. Classes can subtype only non-sealed interfaces. Sealed interfaces can 
subtype non-sealed ones, but not the other way around.
Objects are singletons, like in Kotlin or Scala. They can implement non-sealed interfaces only.
Sealed interfaces must be defined in the same file as their descendants.

Importantly, **Licorne does not support Java-style inheritance**: abstract classes don't exist. However, interfaces can 
provide an implementation of methods. Such methods are final by default, unless the `open` modifier is specified.

```kotlin
class Book(
    name: String?,                              // constructor-only argument
    val author: String,                         // private field
    public pagesCnt: Cnt,                       // public field
    var currPage: PageNumber(this)? = null      // private reassignable field, with default initializer
) : ArtWork, OwnableItem {      // Book implements ArtWork, OwnableItem
    val title = if (name == null) "untitled" else name      // private field, with initializer
    
    fun openAtPage(page: PageNumber(this)) {        // method definition
        ...
    }
}
```

The compiler synthesizes constructors for classes, based on their declaration. In the example above, it would 
generate two constructors: one that takes all 4 arguments, another one that takes 3 arguments and initializes 
`currPage` with the default value. Both constructors also initialize `title` using the initializer provided 
at field declaration site. Fields with default values must always appear at the end of the parameters list.

Constructor calls are treated as calls to `new` on the companion object of the class 
(they appear as `Book::companion.new` in error messages). User-defined methods in companion objects are however not
(yet) supported, meaning that it's currently not possible to explicitly overload constructors.

Method overloads are supported only when the overloads vary in their number of parameters. Method descriptors are 
pairs (method name, parameters count), they can appear in error messages as e.g. `foo(#2)` (method named `foo` 
that takes 2 parameters).

**Data classes** are similar to classes, except that their fields cannot be `var` and are always `public`
(the `public` modifier is implicit in this case, adding it will result in an error).


### Visibility

In Licorne (unlike in Kotlin or Scala), **all class fields are private**. The `private` modifier cannot be used in front 
of their definition.
The `public` modifier can be used in front of (non-`var`) constructor fields (see e.g. `pagesCnt` in the example above) 
to generate an accessor for the field (`pagesCnt()` in the example above). Fields marked as `public` will be tracked 
in the return type of the constructor (e.g. instantiating a `Book` with `pagesCnt` 350 will result in a value of type 
`Book with it.pagesCnt() == 350`).

**Methods are public by default**, but can be made private by preceding them with the `private` keyword. It is also 
possible to lift modularity on the body of the method using the `@public` annotation: `fun foo(): Int = @public 0` 
will cause calls to `foo` to be treated as if `foo` was defined as follows: `fun foo(): (Int with it == 0) = 0`.

Type definitions are public by default (meaning that they can be imported by any package).
Their visibility can however be restricted to their defining file using the `private` modifier, or to an 
enclosing package using the `private(com.my.package)` syntax.


### Types, Type aliases

#### Primitive types
Licorne supports the following primitive types:
- `Int`: integers
- `Boolean`
- `Double`
- `Null`: singleton type whose single value is `null`
- `Any`: supertype of all non-nullable types
- `Unit`: type of a method that returns no value
- `Nothing`: type of an expression that cannot return (i.e. throws/terminates the program)

#### Type aliases
Like in Kotlin, type aliases are defined using the `typealias` keyword. However, unlike in Kotlin, typealiases can 
be dependent types (i.e. they can mention program values). For instance, the alias `PageNumber` can be defined as follows:
```kotlin
typealias PageNumber(book: Book) = [1 .. book.pagesCnt()]
```
Type aliases can be declared `opaque`. This is *not* equivalent to Scala's opaque types.
In Licorne, opaque type aliases are opaque only to the type simplifier
(a mechanism that simplifies complex types, among others when displaying types in error messages). A type alias being 
opaque only means that the type simplifier will never use their definition to come up with a simpler type 
(e.g. `NonNegativeInt & [..max]` can be simplified to `[0..max]` only if typealias `NonNegativeInt` is not opaque).

#### Generics, Type parameter bounds, Variance
Licorne supports generic types in type definitions and method definitions. **The syntax uses square brackets**, like 
Scala: `Foo[A, B, C]` (inequalities in refinements don't work well with Kotlin/Java-style `<>` generics).
Type parameters can have an **upper bound** (`Foo[T : UB]`) and/or a **lower bound** (`Foo[T super LB]`).
Type parameters defined on types (as opposed to those defined on functions) can additionally be covariant or contravariant. 
The syntax for variance is identical to Kotlin: `Foo[out Cov, in Contra]` is **covariant** in `Cov` and **contravariant** in `Contra`,
meaning that `Cov` can only appear in output positions (e.g. method return type) and `Contra` can only appear in input 
positions (e.g. method parameter type).
Use-site variance is currently not supported. It is also worth noting that type parameters without an upper bound are 
assumed to be nullable: non-nullable type parameters should use `Any` as an upper-bound.

#### Refinement types, Range types
In Licorne, **types can be refined using a predicate**. `T with p(it)` is the subtype of `T` whose values satisfy 
predicate `p`, e.g. `Int with it % 2 == 0` is the type of even integers. `it` merely refers to the value being 
qualified by this type. Seeing types as sets, `T with p(it)` is equivalent to `{x : T | p(x)}`. Refinement types 
can be dependent: `Int with it >= min` where `min` is a program value. In this document (and in the type systems 
literature), we use the term *base type* to refer to `T` in `T with p(it)`. Crucially, `p` must be pure 
(see the section on purity below).

**Range types** are a special kind of refinements on integer types. A range type `[min .. max]` 
(where `min` or `max` can be omitted if the type is a semi-bounded range) is equivalent to `Int with min <= it && it <= max`. 
Similarly, `[start ..< end]` is equivalent to `Int with start <= it && it < end`. Such types are particularly useful 
to express the validity of collection accesses:
```kotlin
typealias Index[T](array: Array[T]) = [0 ..< array.size()]
```

**Set types** are another restricted kind of refinement types. A set type is a refinement type constraining its values 
to be one of a set of constants. E.g. `{"yes", "no", "undecided"}` is equivalent to 
`String with it == "yes" || it == "no" || it == "undecided"`. Unlike range types, set types cannot be dependent
(i.e. all set elements have to be constants) and are strictly equivalent to the equivalent "normal" refinement type
(they are basically treated as syntactic sugar).

Importantly, refinements are currently not supported on `Double`.

#### Nullable types
Like in Kotlin, any non-nullable type `T` has a nullable counterpart `T?`.
In principle, `T?` is equivalent to the union type `T | Null`
(although it's possible that the compiler treats them slightly differently in some edge cases).
Similarly, `T? with it != null` is in principle equivalent to `T`.

#### Almost-primitive types
`String` and `Char` are not considered primitive types, but are still treated specially by the compiler. `Char` is
considered a subtype of `Int` and can be refined similarly. Refined `Char`s are treated as chars as long as one of their 
bounds is a char literal. Otherwise, it's necessary to use a conversion `c as Char` to guarantee that they are treated 
as chars rather than integers. Code involving `String` uses Java's `String` type under the hood, but is still checked 
against the (refined) definition of `licorne.core.String`.

#### Closure types
Types of closures are similar to those of Kotlin: `(Param1, Param2, ...) -> Result`.

#### Union and intersection types
Union and intersection types are closely inspired from their Scala counterparts. `A & B` means 
"all elements that are part of `A` *and* of `B`". `A | B` means "all elements that are parts of `A` *or* of `B`".

#### Ternary types
Ternary types are the type-level counterpart of `if`-expressions (or equivalently, *ternary operators* in Java or C).
`if (cond) S else T` is dependent on program term `cond` and means "if `cond` evaluates to `true` then the element has 
to be part of `S`, and if `cond` evaluates to `false` then the element has to be part of `T`". These types are mostly 
useful to express conditional termination:
```kotlin
fun assert(cond: Boolean): if (cond) Unit else Nothing
```
The compiler uses ternary types for smart-casting: given `assert(x >= 0)` with `x` of type `Int`, it refines the type of `x` to `[0..]`.
However, the typer will never synthesize a ternary type from scratch: it will use ternary types only in the presence of 
a ternary type annotation, which can be back-propagated thanks to bidirectional type checking.


### Primitive operations
Licorne supports the classical operations on numeric values (`+`, `-`, `*`, `/`, `%`). For any such operation `°`, 
`Int°Int` evaluates to `Int` but `Int°Double`, `Double°Int`, and `Double°Double` evaluate to `Double`. In the `Int°Int` 
case, if at least one of the operand types is a range, the typer will use abstract interpretation to (try to) 
infer a result type more precise than `Int`.

Other supported operations include comparisons `<`, `>=`, etc., as well as logical operators (`&&`, `||`), and 
`++` for `String` concatenation. Bitwise operators are not currently supported. Numeric operators and `++` can 
be grouped with the assignment operator `=`: `+=`, `++=`, etc..


### Functions
The syntax of functions is as follows:
```kotlin
private open pure fun funName(arg1: ArgType1, arg2: ArgType2, ... where ...): ReturnType {
    ...
}
```
where
- `private`, `open` (see above) and `pure` (see below) are optional
- `where ...` is optional and introduces a precondition (e.g. `fun foo(x: Int, y: Int where x + y >= 0)`), that can be
used as an alternative to refinement types in cases where the constraint is not natural to express as a refinement on 
one of the parameter types. Note that this should not be confused with Kotlin's `where` clause that expresses bounds 
on type parameters (this clause is not supported in Licorne).


### Variables, Control-flow, Smart-casts
The following constructs are supported:
- `if`, with an arbitrary number of `else if` and an optional `else` branch. `if` can be used both as a statement or 
as an expression.
```kotlin
if (cond1) {
    ...
} else if (cond2) {
    ...
} else {
    ...
}
```
```kotlin
val x = if (cond) a else b
```
- `while` loops
```kotlin
while (cond) {
    ...
}
```
- C/Java-style `for` loop:
```kotlin
for (var i = 0; i < end; i += 1) {
    ...
}
```
- `for`each loop, where `collection` can be any value that provides an `iterator___()` method. Again, the syntax is the 
one of Kotlin.
```kotlin
for (element in collection) {
    ...
}
```

In Licorne, several occurrences of the same variable can have different types. This mainly involves two mechanisms:
- Type updates: an assignment to a variable can change its type: given `x` with type `[0..]` before the update,
`x += 1` changes `x`'s type to `[1..]`.
- Smart-casts: whenever a control-flow condition provides information on the nature of a value, this information is 
merged into its type. This mechanism allows Licorne to support Kotlin-style smart-casts:
```kotlin
val animal: Animal = ...
if (animal is Dog) {
    animal.bark()
}
```
but also predicate-based refinements:
```kotlin
val i: Int = ...
if (i >= 0) {
    // i : [0..]
} else {
    // i : [..<0]
}
```
Furthermore, Licorne can reason by type elimination. Given the following datatype:
```kotlin
sealed interface Result[out T]
data class Success[out T](val value: T) : Result[T]
data class Failure(val msg: String) : Result[Nothing]
```
the type-checker is able to perform the following judgments:
```kotlin
val r: Result[Dog] = ...
if (r is Failure) {
    println(r.msg())
    return
}
// If r was a Failure, the control-flow would have exited.
// We know that r has type Result, a sealed interface that can only be a Failure or a Success.
// Hence, r is a Success and one can call its value() accessor
r.value().bark()
```
Scala-style pattern matching and Kotlin's `when` expression have no direct counterpart in Licorne, but completeness checks 
are supported:
```kotlin
typealias Operator = {'+', '-', '*', '/'}   // set type definition

private fun mkExpr(lhs: Expr, op: Operator, rhs: Expr): Expr =
    if (op == '+') Plus(lhs, rhs)
    else if (op == '-') Minus(lhs, rhs)
    else if (op == '*') Times(lhs, rhs)
    else if (op == '/') Div(lhs, rhs)
    // no default/else branch
```

### Casts, Hybrid casts

Downcasts work in a way similar to Kotlin: `animal as Dog`. Downcasts to generic types are allowed only if the type 
of the cast value allows the typer to unambiguously figure out the type of the resulting expression.

Hybrid casts are a generalization of Kotlin's `!!` operator. They have two roles:
- `x!!` with `x` of type `T?` asserts that `x != null` and evaluates to `T` (like in Kotlin).
- `foo(x!!)` with `x` of type `Int` and `foo`'s first argument having type `[0..]` generates a runtime assertion for `x >= 0`.

Hybrid casts cannot be used when the base type of the target type differs from the base type of the known type of 
the cast value.


### Arrays
Licorne provides access to JVM's arrays using `licorne.core.Array` as a facade. All array elements are boxed (like in Kotlin),
which allows arrays to seamlessly interact with generics. Array literals can be created using the `[elem1, elem2, ...]` syntax.


### Error handling, `panic`
Licorne currently does not have an exception mechanism. It however provides a `panic` expression that crashes the 
program with an error message.
```kotlin
panic "something went wrong"
```


### Higher-order functions, Closures
Closures in Licorne work similarly as in Kotlin. Closures passed as the last argument to a method call can 
be taken out from the parameters list. Closures taking zero or one parameter can omit the parameters list and use 
`it` to refer to the unique parameter (in the single-parameter case).
```kotlin
fun func0(f: () -> Unit)
fun func1(f: (Int) -> Unit)
fun func2(f: (Int, String) -> Int)

func0 { println("Hello") }
func1 { println(it + 1) }
func1 { arg -> println(arg + 1) }
func2 { arg1, arg2 -> arg1 + arg2.size() }
```

Note that eta-expansion is not supported in Licorne: `func1(println)` is not valid code.


### Purity
Dependent types (refinement types, range types, and ternary types) can only depend on *stable* program terms.
Such terms can involve mathematical and logical operators, constants, and values, among others. In many cases,
it's also convenient to use functions as predicates or bounds. For these cases, Licorne provides a (restricted) 
purity analysis mechanism. Functions can be annotated as `pure`, in which case the following restrictions apply (among others):
- the function is not allowed to read from the heap or write to it, except when accessing `val` fields (whose accessor is pure anyway)
- the function is allowed to invoke another function only if the other function is also pure

This mechanism is very restrictive as it lacks an escape analysis mechanism (e.g. using an `ArrayList` inside a pure 
method is not allowed even if it is never leaked). We plan to improve it in the future, but it already covers 
a significant number of cases in a straightforward manner.

---

## Integer handling modes

By default, Licorne checks integer overflows only at runtime. This means that the type-checker treats integer values 
as mathematical integers and encodes them to the `Int` sort when querying the SMT solver. The compiler provides an 
option to check overflows at compile-time by encoding integers to bitvectors (`-smt-int=bitvec`). This option is 
experimental and largely untested, and should not be used for now.

---

## Overview of the standard library

The standard library currently contains the following packages.

### `licorne.closures`
Classes used by the compiler for the compilation of closures. These are not meant to be used directly, although they 
are not explicitly hidden.

### `licorne.core`
- Facade classes like `String` and `Array`: these classes give access to JVM's array primitives and `java.lang.String`, 
with refined signatures to verify some properties (mainly index bounds)
- Language primitives directly defined in Licorne, like tuples and some iterators

### `licorne.collections`
The standard library currently provides two implementations of sequences: `ArrayList` (mutable) and `LList` (immutable).
It also provides a simple but inefficient implementation of (mutable) sets and maps: `LinearSet`, `LinearMap`.
`HashSet` and `HashMap`, among others, are planned.

### `licorne.io`
Primitives to access the console and read and write files. Some parts are written in Java, with a Licorne facade.
