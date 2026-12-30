<!-- Modified for Venticorn. -->
# Proof-scoring models

VentiCorn uses ONNX models to rank proof-search steps. The proof checker
validates the resulting proofs independently of the scores.

| Engine | Embedded model |
| --- | --- |
| [Format 27 projects](../../crates/project/src/prover/scoring_model.rs) | `model-20260705-consistent-h128-l3.onnx` |
| [Original library engine](../../src/saturation/ort_model.rs) | `model-2024-09-25-15-33-10.onnx` |

The default build embeds the models at compile time. A built executable can run
without this directory. [Training](../../python/README.md) a new model leaves
the embedded versions unchanged until you update the corresponding source and rebuild.

Run `cargo test --workspace --locked` to test both engines. Add `--no-default-features`
to test the heuristic scorer without the native ONNX runtime.
