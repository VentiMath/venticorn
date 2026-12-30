# Proof-scoring tools

Python tools for training and analyzing proof-search scoring models. From the repository root, run `uv sync --project python` and activate the environment in `python/.venv`. The original notebook workflow also requires a generated dataset and a CUDA-capable PyTorch installation. Python is optional for proof search.

## Train from an evaluation trace

Run these commands from the repository root in the Python environment.
The trace trainer works on CPU. It splits entire searches between training
and validation to keep steps of the same search together.

~~~sh
PYTHONPATH=python/src python -m venticorn_training.cli run.jsonl.zst --inspect-only
PYTHONPATH=python/src python -m venticorn_training.cli run.jsonl.zst --out candidate.onnx
~~~

The exporter checks the ONNX model and leaves the bundled scorer unchanged.

Create a trace with `venticorn eval --trace-out run.jsonl.zst` from a format 27 project. Keep `run.meta.json` beside it. Pass the compressed file directly to the trainer. Repeat `--feature NAME` to select columns by name. The exported `.features.json` file records the input order expected by the model.

Use `python -m venticorn_training.shard_cli` with trace paths and `--out` to write a new shard directory. Pass the directory to the trainer in place of the individual traces.

Set --trace-shard-rows to bound each trace part. Keep all parts from the same run together.

Keep all positive steps when downsampling negatives. Record the sampling seed and compare widths on the same held-out searches.

## Repeating a run

Select one suite directory explicitly before conversion. Save its manifest, feature order, seed and sampling rate. Use a new destination when changing those settings. Compare validation loss and fresh search results before changing the default weights.

Different queue policies and skip counts for one module and goal now stay on the same side of the training split.

Pass --fast to scripts/eval-suite.sh for buckets 0–4 and 90–94. Compare only runs using identical buckets.

Train against the feature names recorded by the selected run. The model sidecar determines the input order at evaluation time.
