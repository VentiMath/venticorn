# Lowering and proof text

The elaborator resolves names and types before lowering. In
`src/elaborator/lowering.rs`, the exact readers preserve source order, repeated
literals and binder slots. The clause reader used for kernel lookup normalizes
only after the expression has been checked. A malformed suffix rejects the
entire claim.

Declaration lowering in `src/elaborator/normalization.rs` can publish witness
groups. A certificate can only refer to symbols already visible in its proof
scope. Its premise and its instantiated conclusion are checked separately.

Lowering starts with a type-checked value. Proposition lowering may introduce
witnesses and split a formula into several clauses. Only the declaration path
may extend the symbol table. Reading a certificate uses a private copy of the
goal scope. A name present in a later declaration cannot justify a proof.

Quoting reads a kernel clause back into a typed value. The first occurrence of
each variable determines its displayed slot. All occurrences share that slot,
including those under applications. An empty disjunction prints as false.

## Applications in certificates

A line of the form `function(x: T, y: T) { p(y, x) }(a, b)` makes two demands.
The checker must establish the universal premise, then instantiate it as
`p(b, a)`. Reducing the outer call before checking the premise discards this
distinction.

* Reduce nested applications inside each argument independently.
* Read the premise structurally, retaining binder numbers, repeated literals
  and their signs. Apply the same permutation to the argument map whenever
  slots are renumbered. Unused binders must never shift the remaining inputs.
* Compare normalized clauses for proof lookup. A matching printed string
  alone cannot establish a round trip.
* Keep an explicit conjunction separate from a single quoted clause.
  Distributing a disjunction over a conjunction can produce several clauses
  and belongs to general proposition lowering.

Round-trip tests should include negative equalities, nested quantifiers,
swapped arguments, captured variables and empty disjunctions. Check
idempotence and the type of each argument as well as the final instance.
