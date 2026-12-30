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

Use v2 traces with the nine features listed in the accompanying .meta.json file.

Pass .jsonl.gz files directly to the trainer for compressed traces.
