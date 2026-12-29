# Prover examples

Put each positive example under a descriptive heading inside a fenced `ac`
or `acorn` block. Every example is checked in its own project. Use Rust tests
for rejected proofs and assertions about intermediate results.

Run `cargo test --test prover_test mdtests`. Set `VENTICORN_MDTEST_FILTER`
to a path or heading fragment to narrow the run. Add `-- --nocapture` to see
each file, line and heading. An empty selection fails.
