"""Offline transport fixtures only: no network, secrets, Lean or proof acceptance."""
import base64
import contextlib
import copy
import hashlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import urllib.error

import trine_breaking_evidence_review_6e3577 as L


class Response(io.BytesIO):
    def __init__(self, data):
        super().__init__(data)
        self.status = 200
        self.headers = {"Content-Length": str(len(data))}


class TransportTests(unittest.TestCase):
    def test_unfilled_context_fails_before_network_or_environment_use(self):
        unfilled = {"git_blob": "UNFILLED", "sha256": "UNFILLED", "bytes": 0}
        with patch.object(L, "CONTEXT_PIN", unfilled), \
                patch.object(L, "api_open", side_effect=AssertionError("network forbidden")):
            with self.assertRaisesRegex(L.Refused, "Unfilled"):
                L.main()

    def test_only_explicit_fixed_repository_get_routes_are_admitted(self):
        for path in ("git/refs/heads/main", "pulls/106", "git/commits/" + "a" * 40,
                     "https://foreign.example/actions/jobs/1/logs",
                     "actions/artifacts/1/zip?forward=token", "../other/repo"):
            with self.subTest(path=path):
                with self.assertRaises(L.Refused):
                    L.api_route(path)
        self.assertEqual(L.api_route("actions/jobs/1/logs"), L.API + "actions/jobs/1/logs")
        self.assertIsNone(L.NoRedirect().redirect_request(None, None, 302, "", {}, "https://foreign.example"))

    def test_authorization_is_sent_only_to_fixed_api_request(self):
        captured = []

        class Capture:
            def open(self, request, timeout):
                captured.append(request)
                return Response(b"{}")

        with patch.dict(os.environ, GH_TOKEN="SYNTHETIC_SENTINEL_TOKEN"), \
                patch.object(L, "opener", return_value=Capture()):
            with L.api_open("actions/jobs/1"):
                pass
        request = captured[0]
        self.assertEqual(request.full_url, L.API + "actions/jobs/1")
        self.assertEqual(request.get_method(), "GET")
        self.assertEqual(request.get_header("Authorization"), "Bearer SYNTHETIC_SENTINEL_TOKEN")

    def test_signed_redirects_never_receive_authorization_or_cookie(self):
        captured = []
        body = b"\xef\xbb\xbfcomplete unmodified job log\n"

        class Chain:
            def open(self, request, timeout):
                captured.append(request)
                if len(captured) == 1:
                    raise urllib.error.HTTPError(
                        request.full_url, 302, "redirect",
                        {"Location": "https://second.blob.core.windows.net/container/object?sig=synthetic"},
                        io.BytesIO())
                return Response(body)

        with tempfile.TemporaryDirectory() as directory, \
                patch.dict(os.environ, GH_TOKEN="SYNTHETIC_SENTINEL_TOKEN"), \
                patch.object(L, "signed_location", return_value="https://first.blob.core.windows.net/container/object?sig=synthetic"), \
                patch.object(L, "opener", return_value=Chain()):
            target = Path(directory) / "job.log"
            receipt = L.download("actions/jobs/1/logs", target, len(body),
                                 hashlib.sha256(body).hexdigest(), 1024, 10)
            self.assertEqual(target.read_bytes(), body)
            self.assertEqual(receipt["bytes"], len(body))
        self.assertEqual(len(captured), 2)
        for request in captured:
            self.assertIsNone(request.get_header("Authorization"))
            self.assertIsNone(request.get_header("Cookie"))
            self.assertNotIn("SYNTHETIC_SENTINEL_TOKEN", repr(request.header_items()))

    def test_unsafe_signed_redirect_is_refused_before_request(self):
        for location in ("http://first.blob.core.windows.net/file",
                         "https://user:password@first.blob.core.windows.net/file",
                         "https://unreviewed.example/file"):
            with self.subTest(location=location), tempfile.TemporaryDirectory() as directory, \
                    patch.object(L, "signed_location", return_value=location), \
                    patch.object(L, "opener", side_effect=AssertionError("unsafe request")):
                with self.assertRaises(L.Refused):
                    L.download("actions/jobs/1/logs", Path(directory) / "log",
                               1, hashlib.sha256(b"x").hexdigest(), 1024, 10)

    def test_changed_body_hash_or_size_is_rejected(self):
        class Body:
            def open(self, request, timeout):
                return Response(b"actual")

        for size, digest in ((6, "0" * 64), (5, hashlib.sha256(b"actua").hexdigest())):
            with self.subTest(size=size), tempfile.TemporaryDirectory() as directory, \
                    patch.object(L, "signed_location", return_value="https://first.blob.core.windows.net/object"), \
                    patch.object(L, "opener", return_value=Body()):
                with self.assertRaises(L.Refused):
                    L.download("actions/jobs/1/logs", Path(directory) / "log",
                               size, digest, 1024, 10)

    def test_inline_parts_reconstruct_exact_bytes_even_across_utf8_boundaries(self):
        body = '{"source":"synthetic-α∂","acceptance":"none"}\n'.encode()
        out = io.StringIO()
        with patch.object(L, "PART_BYTES", 4), contextlib.redirect_stdout(out):
            result = L.emit_report(body)
        lines = out.getvalue().splitlines()
        parts = [json.loads(line.split(" ", 1)[1]) for line in lines
                 if line.startswith("TRINE_BREAKING_RECOVERY_REVIEW_PART ")]
        decoded = []
        for index, part in enumerate(parts):
            self.assertEqual(part["index"], index)
            chunk = base64.b64decode(part["base64"], validate=True)
            self.assertEqual(part["bytes"], len(chunk))
            self.assertEqual(part["sha256"], hashlib.sha256(chunk).hexdigest())
            decoded.append(chunk)
        self.assertEqual(b"".join(decoded), body)
        self.assertEqual(result["sha256"], hashlib.sha256(body).hexdigest())

    def test_oversized_report_is_refused_without_partial_acceptance_output(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out), self.assertRaises(L.Refused):
            L.emit_report(b"x" * (L.REPORT_LIMIT + 1))
        self.assertEqual(out.getvalue(), "")

    def test_mutable_pr_association_is_ignored_but_immutable_head_is_not(self):
        expected = {"id": 123, "run_attempt": 1, "head_sha": "a" * 40,
                    "path": "fixed.yml", "event": "pull_request", "status": "completed",
                    "conclusion": "success", "head_branch": "fixed",
                    "repository": {"full_name": L.REPOSITORY},
                    "head_repository": {"full_name": L.REPOSITORY},
                    "pull_requests": [{"number": 112}]}
        actual = copy.deepcopy(expected)
        actual["pull_requests"] = []
        L.compare_run(actual, expected, True)
        actual["head_sha"] = "b" * 40
        with self.assertRaises(L.Refused):
            L.compare_run(actual, expected, True)


if __name__ == "__main__":
    unittest.main()
