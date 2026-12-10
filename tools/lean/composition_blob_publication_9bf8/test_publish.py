#!/usr/bin/env python3
"""Small, offline integrity tests; no GitHub request or repository mutation."""
import copy
import gzip
import importlib.util
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("publisher", Path(__file__).with_name("publish.py"))
p = importlib.util.module_from_spec(spec)
spec.loader.exec_module(p)
PROOF = "63059797f4d0c3bce619ba41c3ae927948f96889"
DOC = p.DOCS + "transport-test.json"

class FakeBlobs:
    def __init__(self, chunks):
        self.chunks = chunks
        self.created = []
    def get_blob(self, sha):
        return self.chunks[sha]
    def create_blob(self, data):
        self.created.append(data)
        return p.blob_id(data)

def fixture(files=None, entries=None, trailing_tar=b"", trailing_gzip=b""):
    if files is None:
        files = {"blueprint/index.html": b"x" * (2 * p.CHUNK + 17), DOC: b'{"ok":true}\n'}
    if entries is None:
        entries = [(name, data, tarfile.REGTYPE, "") for name, data in files.items()]
    raw = io.BytesIO()
    with tarfile.open(fileobj=raw, mode="w", format=tarfile.USTAR_FORMAT) as archive:
        for name, data, kind, link in entries:
            info = tarfile.TarInfo(name)
            info.size, info.type, info.linkname = len(data), kind, link
            archive.addfile(info, io.BytesIO(data) if kind == tarfile.REGTYPE else None)
    bundle = gzip.compress(raw.getvalue() + trailing_tar, mtime=0) + trailing_gzip
    chunks, records = {}, []
    for index, start in enumerate(range(0, len(bundle), 512)):
        data = bundle[start:start + 512]
        sha = p.blob_id(data)
        chunks[sha] = data
        records.append({"index": index, "gitBlob": sha, "bytes": len(data), "sha256": p.sha(data)})
    manifest = {
        "schema": "composition-blob-publication-manifest-9bf8/v1",
        "operation": p.OPERATION, "acceptance": p.ACCEPTANCE,
        "sourceContext": {"action": p.ACTION, "proofSourceCommit": PROOF},
        "bundle": {"format": "gzip-ustar", "bytes": len(bundle), "sha256": p.sha(bundle),
                   "chunks": records},
        "files": [{"path": name, "bytes": len(data), "sha256": p.sha(data), "gitBlob": p.blob_id(data)}
                  for name, data in files.items()]
    }
    return manifest, FakeBlobs(chunks), files

class IntegrityTests(unittest.TestCase):
    def assert_rejected(self, manifest, client, message):
        with tempfile.TemporaryDirectory() as directory:
            with self.assertRaisesRegex(ValueError, message):
                p.prepare(manifest, PROOF, client, Path(directory))
        self.assertEqual(client.created, [])

    def test_complete_bundle_and_exact_unreferenced_blobs(self):
        manifest, client, files = fixture()
        with tempfile.TemporaryDirectory() as directory:
            records, staged = p.prepare(manifest, PROOF, client, Path(directory))
            self.assertEqual(client.created, [])
            progress = []
            result = p.create_verified(records, staged, client, lambda value: progress.append(dict(value)))
            self.assertEqual({name: row["gitBlob"] for name, row in result.items()},
                             {name: p.blob_id(data) for name, data in files.items()})
            self.assertEqual(client.created, [files[name] for name in sorted(files)])
            self.assertEqual(len(progress), len(files))

    def test_rejects_chunk_bundle_and_member_corruption_before_post(self):
        for fault, message in [
            ("chunk", "Chunk body differs"), ("bundle", "Complete bundle identity differs"),
            ("member", "Payload file identity differs")]:
            with self.subTest(fault=fault):
                manifest, client, _ = fixture()
                if fault == "chunk":
                    key = manifest["bundle"]["chunks"][0]["gitBlob"]
                    value = client.chunks[key]
                    client.chunks[key] = bytes([value[0] ^ 1]) + value[1:]
                elif fault == "bundle":
                    manifest["bundle"]["sha256"] = "0" * 64
                else:
                    manifest["files"][0]["sha256"] = "0" * 64
                self.assert_rejected(manifest, client, message)

    def test_rejects_unlisted_duplicate_link_and_missing_members(self):
        files = {DOC: b"one", p.DOCS + "other.json": b"two"}
        cases = [
            ([(DOC, b"one", tarfile.REGTYPE, ""),
              (p.DOCS + "unlisted.json", b"x", tarfile.REGTYPE, "")], "Unlisted archive path"),
            ([(DOC, b"one", tarfile.REGTYPE, ""),
              (DOC, b"one", tarfile.REGTYPE, "")], "Duplicate archive path"),
            ([(DOC, b"", tarfile.SYMTYPE, "../../outside")], "Archive links/directories/extensions"),
            ([(DOC, b"one", tarfile.REGTYPE, "")], "exactly the listed files"),
        ]
        for entries, message in cases:
            with self.subTest(message=message):
                manifest, client, _ = fixture(files=files, entries=entries)
                self.assert_rejected(manifest, client, message)

    def test_rejects_trailing_tar_and_concatenated_gzip(self):
        for kwargs, message in [
            ({"trailing_tar": b"x"}, "Nonzero trailing tar"),
            ({"trailing_gzip": gzip.compress(b"hidden", mtime=0)}, "gzip data")]:
            with self.subTest(message=message):
                manifest, client, _ = fixture(**kwargs)
                self.assert_rejected(manifest, client, message)

    def test_rejects_forbidden_paths_duplicates_and_budgets(self):
        forbidden = [
            "../blueprint/index.html", "blueprint/../index.html",
            "JainFirst/Unconditional/Test.lean", "tools/lean/ci.py",
            ".github/workflows/lean-ci.yml", p.DOCS + "../escape",
            p.DOCS + "proof.lean", p.DOCS + "/double.json",
        ]
        for name in forbidden:
            with self.subTest(path=name):
                manifest, client, _ = fixture(files={name: b"x"})
                self.assert_rejected(manifest, client, "path|Lean source")
        manifest, client, _ = fixture()
        manifest["files"].append(copy.deepcopy(manifest["files"][0]))
        self.assert_rejected(manifest, client, "Duplicate manifest path")
        manifest, client, _ = fixture()
        manifest["files"][0]["bytes"] = p.MAX_FILE + 1
        self.assert_rejected(manifest, client, "Invalid file size")
        manifest, client, _ = fixture()
        manifest["bundle"]["chunks"][0]["bytes"] = p.CHUNK + 1
        self.assert_rejected(manifest, client, "Invalid chunk size")

    def test_staged_changes_rejected_before_post(self):
        manifest, client, _ = fixture()
        with tempfile.TemporaryDirectory() as directory:
            records, staged = p.prepare(manifest, PROOF, client, Path(directory))
            staged[sorted(staged)[0]].write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "Verified staging file changed"):
                p.create_verified(records, staged, client, lambda _: None)
        self.assertEqual(client.created, [])

    def test_api_scope_rejects_ref_and_foreign_paths_before_network(self):
        client = p.GitHubBlobs("synthetic-offline-test-token")
        with patch.object(client.opener, "open") as network:
            for method, suffix, body in [
                ("POST", "/git/refs", {}), ("POST", "/git/trees", {}),
                ("POST", "/git/commits", {}), ("DELETE", "/git/blobs/" + "a" * 40, None),
                ("GET", "https://example.invalid/git/blobs/" + "a" * 40, None)]:
                with self.subTest(suffix=suffix), self.assertRaisesRegex(ValueError, "Git-blob endpoints"):
                    client.request(method, suffix, body)
            network.assert_not_called()

    def test_disabled_config_and_duplicate_json_fail_closed(self):
        configuration = {
            "schema": "composition-blob-publication-target-9bf8/v1",
            "enabled": False, "proofSourceCommit": PROOF, "manifestSha256": "0" * 64,
            "pinnedFiles": {}, "protectedControls": {}
        }
        with patch.object(p.subprocess, "check_output") as git:
            with self.assertRaisesRegex(ValueError, "configuration is disabled"):
                p.verify_self(configuration)
            git.assert_not_called()
        with self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
            p.parse_json('{"files": [], "files": []}')

if __name__ == "__main__":
    unittest.main(verbosity=2)
