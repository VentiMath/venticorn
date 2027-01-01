#!/usr/bin/env python3
"""Exercise the private proof API in process, without cloud credentials or a prover."""

from pathlib import Path
import sys
import unittest
from unittest.mock import Mock, call, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cloud.proof_library import Library, ProofError, ProverTimeout
from cloud.server import LiveCatalog, create_app


class ProofServerTest(unittest.TestCase):
    def setUp(self):
        self.library = Mock(spec=Library)
        self.library.digest = "a" * 64
        self.client = create_app(self.library).test_client()

    def test_health_does_not_initialize_library(self):
        with patch.object(LiveCatalog, "from_env") as load:
            load.return_value.current.return_value = self.library
            client = create_app().test_client()
            self.assertEqual(client.get("/v1/health").json, {"ok": True})
            load.assert_not_called()
            self.library.catalog.return_value = {"theorems": [23]}
            for _ in range(2):
                self.assertEqual(client.get("/v1/library").json, {"theorems": [23]})
            load.assert_called_once_with()

    def test_metadata_replay_and_search_are_separate(self):
        self.library.theorem.return_value = {"number": 23}
        self.library.check.return_value = {"checked": 1135}
        self.library.prove.return_value = {"proved": 23}
        self.assertEqual(self.client.get("/v1/theorems/23").json, {"number": 23})
        self.assertEqual(self.client.post("/v1/check").json, {"checked": 1135})
        self.assertEqual(self.client.post("/v1/theorems/23/prove").json, {"proved": 23})
        self.assertEqual(
            self.library.method_calls, [call.theorem(23), call.check(), call.prove(23)]
        )

    def test_archive_is_an_attachment(self):
        self.library.archive.return_value = b"PK\x03\x04\x00\xff"
        response = self.client.get("/v1/library.zip")
        self.assertEqual(response.data, self.library.archive.return_value)
        self.assertEqual(response.mimetype, "application/zip")
        disposition = response.headers["Content-Disposition"]
        self.assertTrue(disposition.startswith("attachment;"))
        self.assertIn(f"venticorn-{self.library.digest}.zip", disposition)

    def test_invalid_requests_never_reach_the_library(self):
        self.assertEqual(self.client.get("/v1/theorems/path").status_code, 404)
        self.assertEqual(self.client.get("/v1/check").status_code, 405)
        self.assertEqual(self.client.get("/v1/theorems/23/prove").status_code, 405)
        self.assertEqual(self.client.post("/v1/library").status_code, 405)
        self.assertEqual(self.client.get("/v1/library?digest=other").status_code, 400)
        self.assertEqual(self.client.post("/v1/check", data=b"upload").status_code, 400)
        streamed = self.client.post(
            "/v1/check",
            data=b"upload",
            environ_overrides={"CONTENT_LENGTH": "", "wsgi.input_terminated": True},
        )
        self.assertEqual(streamed.status_code, 400)
        response = self.client.post("/v1/theorems/23/prove", json={"timeout": 0})
        self.assertEqual(response.status_code, 400)
        self.assertNotIn("Access-Control-Allow-Origin", response.headers)
        self.assertEqual(self.library.method_calls, [])

    def test_timed_out_catalog_goal_is_unverified(self):
        self.library.prove.side_effect = ProverTimeout("private worker detail")
        response = self.client.post("/v1/theorems/23/prove")
        self.assertEqual(response.status_code, 504)
        self.assertEqual(response.json["status"], "unverified")
        self.assertNotIn(b"private worker detail", response.data)

    def test_unknown_theorems_and_failures_are_sanitized(self):
        self.library.theorem.side_effect = KeyError("secret")
        self.library.prove.side_effect = KeyError("secret")
        self.library.check.side_effect = ProofError("secret")
        self.library.catalog.side_effect = RuntimeError("secret")
        for response, status in [
            (self.client.get("/v1/theorems/99"), 404),
            (self.client.post("/v1/theorems/99/prove"), 404),
            (self.client.post("/v1/check"), 422),
            (self.client.get("/v1/library"), 500),
        ]:
            self.assertEqual(response.status_code, status)
            self.assertIn("error", response.json)
            self.assertNotIn(b"secret", response.data)


if __name__ == "__main__":
    unittest.main()
