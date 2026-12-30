# Venticorn project engine

This crate couples project elaboration to proof search and checking. The
same elaborated declarations determine the obligations, local variables
and witnesses in a certificate. A different elaboration can change the
meaning of a saved proof even when the source files match.

The engine is adapted from Acorn under the Apache License, Version 2.0.
See the repository LICENSE and NOTICE. It reads a local mathematical
project and contains no bundled library or editor server.

Run its tests with `cargo test -p venticorn-project --lib`. Add
`--no-default-features` to check the build without ONNX.
