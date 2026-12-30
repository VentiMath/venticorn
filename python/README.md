# Proof-scoring tools

Python tools for training and analyzing proof-search scoring models. Install the dependencies from `pyproject.toml` with `uv sync`. The original notebook workflow additionally requires a generated dataset and a CUDA-capable PyTorch installation; the Rust prover itself does not require Python.

## Train from an evaluation trace

Run these commands from the repository root in the Python environment.
The trace trainer works on CPU. It splits entire searches between training
and validation to keep steps of the same search together.

~~~sh
PYTHONPATH=python/src python -m venticorn_training.cli run.jsonl --inspect-only
PYTHONPATH=python/src python -m venticorn_training.cli run.jsonl --out candidate.onnx
~~~

The exporter checks the ONNX model and leaves the bundled scorer unchanged.

Select columns from the accompanying .meta.json file by name.
Use --features legacy to restrict training to the nine original inputs.
The adjacent .features.json file records the order expected by a trained model.

Pass .jsonl.gz files directly to the trainer for compressed traces.

The project suite writes .jsonl.zst. Pass compressed files directly to the trainer and keep their .meta.json files alongside them.

Use python -m venticorn_training.shard_cli with trace paths and --out to write a new shard directory. Pass the directory to the trainer in place of the individual traces.

Set --trace-shard-rows to bound each trace part. Keep all parts from the same run together.

Keep all positive steps when downsampling negatives. Record the sampling seed and compare widths on the same held-out searches.

## Repeating a run

Select one suite directory explicitly before conversion. Save its manifest, feature order, seed and sampling rate. Use a new destination when changing those settings. Compare validation loss and fresh search results before changing the default weights.

Different queue policies and skip counts for one module and goal now stay on the same side of the training split.

Pass --fast to scripts/eval-suite.sh for buckets 0–4 and 90–94. Compare only runs using identical buckets.

Train against the feature names recorded by the selected run. The model sidecar determines the input order at evaluation time.
