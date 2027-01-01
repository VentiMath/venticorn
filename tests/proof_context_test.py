"""Check the source context for cloud builds without Docker or cloud access."""

from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from cloud.prepare_context import prepare  # noqa: E402


class ProofContextTest(unittest.TestCase):
    def test_stages_search_and_replay_from_the_same_checkout(self):
        with TemporaryDirectory() as directory:
            context = Path(directory) / "runtime"
            prepare(context)

            # Check the actual checkout, including the learned scoring inputs.
            # An empty Cargo target stub is insufficient for fresh searches.
            for name in (
                "Cargo.toml",
                "Cargo.lock",
                "build.rs",
                "src/bin/venticorn.rs",
                "src/saturation/ort_model.rs",
                "crates/project/Cargo.toml",
                "crates/project/src/bin/venticorn-replay.rs",
                "crates/project/src/certificate.rs",
                "crates/project/src/certificate_trace.rs",
                "crates/project/src/prover/scorer.rs",
                "crates/project/src/prover/scoring_model.rs",
                "files/models/model-2024-09-25-15-33-10.onnx",
                "files/models/model-20260705-consistent-h128-l3.onnx",
                "files/models/model-20260705-consistent-h128-l3.features.json",
                "vscode/extension/acornlib/nat.ac",
                "vscode/extension/acornlib/LICENSE",
                "vscode/extension/acornlib/NOTICE",
            ):
                with self.subTest(path=name):
                    expected = (ROOT / name).read_bytes()
                    self.assertTrue(expected)
                    self.assertEqual(
                        sha256((context / name).read_bytes()).digest(),
                        sha256(expected).digest(),
                    )

            for name in (
                "Dockerfile",
                "server.py",
                "compact.py",
                "dependency_plan.py",
                "extended.py",
                "reuse.py",
            ):
                with self.subTest(path=name):
                    self.assertEqual(
                        (context / name).read_bytes(),
                        (ROOT / "cloud" / name).read_bytes(),
                    )


if __name__ == "__main__":
    unittest.main()
