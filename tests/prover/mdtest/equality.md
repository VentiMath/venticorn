# Equality

## Proving Functional Structure Identity

```acorn
type Foo: axiom

structure Bar {
    value: Foo -> Foo
}

let a: Bar = axiom
let b: Bar = axiom

axiom rule1 {
    a.value = b.value
}

theorem goal {
    a = b
}
```

## Extensionality Without Witness For Uninhabited Type

```acorn
// Elem is uninhabited - it's an axiom type with no constructors
type Elem: axiom

// A wrapper structure containing a function over Elem
structure Wrapper {
    value: Elem -> Elem
}

let a: Wrapper = axiom
let b: Wrapper = axiom

// Axiom that a.value = b.value (normalizes to a.value(x) = b.value(x))
axiom values_equal {
    a.value = b.value
}

// Goal: prove a = b (requires extensionality to derive a.value = b.value first)
theorem goal {
    a = b
}
```

## Verify Reflexivity

```acorn
define is_reflexive[T](f: (T, T) -> Bool) -> Bool {
    forall(t: T) {
        f(t, t)
    }
}

define lte_from[T](lt: (T, T) -> Bool, x: T, y: T) -> Bool {
    lt(x, y) or x = y
}

theorem lte_is_reflexive[T](lt: (T, T) -> Bool) {
    is_reflexive(lte_from(lt))
} by {
    forall(x: T) {
        x = x
        lte_from(lt)(x, x)
    }
}
```

## Rewrite With Variable Renumbering

```acorn
type Thing: axiom
let t: Thing = axiom
let t2: Thing = axiom
let f: Thing -> Bool = axiom
let g: (Thing, Thing) -> Thing = axiom
let h: Thing -> Thing = axiom

axiom g_sym(x: Thing, y: Thing) { g(x, y) = g(y, x) }
axiom h_of_g_t { h(g(t, t2)) = t }
theorem goal { h(g(t2, t)) = t }
```

## Boolean Equality From Mutual Implication

```acorn
type Foo: axiom

let a: Foo -> Bool = axiom
let b: Foo -> Bool = axiom

axiom a_imp_b(x: Foo) {
    a(x) implies b(x)
}

axiom b_imp_a(x: Foo) {
    b(x) implies a(x)
}

theorem prove_a_imp_b(x: Foo) {
    a(x) implies b(x)
}

theorem prove_b_imp_a(x: Foo) {
    b(x) implies a(x)
}

theorem prove_eq(x: Foo) {
    a(x) = b(x)
}
```
