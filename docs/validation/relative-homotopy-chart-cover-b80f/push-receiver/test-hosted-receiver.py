"""Offline structural/security probes for the owned hosted-checkpoint receiver."""
import contextlib
import gzip
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import struct
import tarfile
import tempfile
import unittest
import warnings
import zipfile

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("hosted_receiver", HERE / "receive-hosted-checkpoint.py")
receiver = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(receiver)


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


class Fixture:
    def __init__(self, directory, mutation=None):
        self.directory = Path(directory)
        self.prefix = "runs/1796850000000000000"
        self.roots = sorted(receiver.OWNED)
        self.sources = {m: receiver.sha((m + " source").encode()) for m in self.roots}
        self.identity = {"schema": receiver.SCHEMA, "platform": "Linux", "architecture": "x86_64",
            "compiler_version": "synthetic offline compiler", "lake_version": "synthetic offline Lake",
            "compiler_sha256": "c" * 64, "configuration": {"lean-toolchain": "d" * 64}}
        self.run = {"id": 48452364555, "run_attempt": 1, "head_sha": "f" * 40,
            "event": "push", "path": receiver.PUSH_WORKFLOW, "head_branch": receiver.PUSH_BRANCH,
            "head_commit": {"id": "f" * 40, "tree_id": "b" * 40},
            "head_repository": {"full_name": receiver.REPOSITORY},
            "repository": {"full_name": receiver.REPOSITORY}, "status": "completed", "conclusion": "success"}
        producer = {"GITHUB_REPOSITORY": receiver.REPOSITORY, "GITHUB_RUN_ID": str(self.run["id"]),
            "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
            "GITHUB_SHA": "f" * 40, "GITHUB_WORKFLOW_SHA": "f" * 40}
        self.plan = {"schema": receiver.SCHEMA, "action": receiver.ACTION,
            "source_commit": "f" * 40, "whole_project": False, "roots": self.roots,
            "source_sha256": self.sources, "audits": [receiver.OWN_PREFIX + "Audit"]}
        self.files = {}; records = []
        for module in self.roots:
            log = ("synthetic log: " + module + "\n").encode()
            self.files[self.prefix + "/logs/" + module + ".log"] = log
            outputs = {}
            for suffix in receiver.FACETS:
                relative = "strict/" + module.replace(".", "/") + suffix
                data = ("synthetic binary facet " + module + suffix).encode()
                self.files[self.prefix + "/" + relative] = data
                outputs[relative] = receiver.sha(data)
            records.append({"module": module, "status": "passed", "exit_code": 0,
                "inputs_stable": True, "source_sha256": self.sources[module],
                "compiler_sha256": self.identity["compiler_sha256"],
                "compiler_command": ["synthetic-lean", "-DwarningAsError=true", "-j1"],
                "imports_sha256": {}, "outputs_sha256": outputs, "log_sha256": receiver.sha(log)})
        self.summary = {"schema": receiver.SCHEMA, "identity": self.identity, "plan": self.plan,
            "status": "strict-roots-passed-review-required", "exit_code": 0}
        self.results = {"records": records, "audits": self.plan["audits"]}
        self.inherited = {"owned_roots": self.roots, "borrowed": {}, "inputs_stable": True}
        if mutation == "scope-shrink":
            self.plan["roots"] = sorted(receiver.OWNED)[:-1]
            self.plan["source_sha256"] = {m: self.sources[m] for m in self.plan["roots"]}
        if mutation == "progress":
            self.run["conclusion"] = "failure"; self.summary["status"] = "failed"; self.summary["exit_code"] = 1
            self.results["records"] = records[:2]
            self.inherited["inputs_stable"] = None
            keep = {r["module"] for r in records[:2]}
            self.files = {p: data for p, data in self.files.items()
                if any(p == self.prefix + "/logs/" + m + ".log" or
                    p.startswith(self.prefix + "/strict/" + m.replace(".", "/") + ".") for m in keep)}
        for name, value in (("plan.json", self.plan), ("summary.json", self.summary),
                            ("strict-results.json", self.results), ("strict-inherited.json", self.inherited)):
            self.files[self.prefix + "/" + name] = encoded(value)
        abi = receiver.sha(json.dumps(self.identity, sort_keys=True).encode())[:32]
        self.unselected = "cache/" + abi + "/dependency.olean"
        self.files[self.unselected] = b"unselected dependency binary"
        self.marker = {"schema": receiver.SCHEMA, "identity": self.identity,
            "producer": producer, "source_commit": "f" * 40, "acceptance": "cache-and-progress-only",
            "files_sha256": {p: receiver.sha(data) for p, data in self.files.items()}}
        if mutation == "member-hash":
            self.marker["files_sha256"][self.unselected] = "0" * 64
        if mutation == "path":
            self.files["../escape"] = b"bad"
            self.marker["files_sha256"]["../escape"] = receiver.sha(b"bad")
        self.write_archive(mutation)

    def write_archive(self, mutation):
        raw = io.BytesIO()
        with tarfile.open(fileobj=raw, mode="w", format=tarfile.PAX_FORMAT) as archive:
            def add(name, data, link=False):
                info = tarfile.TarInfo(name); info.size = len(data)
                if name == self.unselected and mutation == "pax-size":
                    info.pax_headers = {"size": str(receiver.MAX_MEMBER + 1)}
                if name == self.unselected and mutation == "pax-link":
                    info.pax_headers = {"linkpath": "elsewhere"}
                if link:
                    info.type = tarfile.SYMTYPE; info.linkname = "elsewhere"; info.size = 0
                archive.addfile(info, io.BytesIO(data))
            add("checkpoint.json", encoded(self.marker))
            for path, data in self.files.items():
                add(path, data, mutation == "link" and path == self.unselected)
            if mutation == "duplicate-tar":
                add(self.unselected, self.files[self.unselected])
        tar_bytes = raw.getvalue()
        if mutation == "truncated-tar":
            tar_bytes = tar_bytes.rstrip(b"\0")[:-1]
        if mutation == "missing-end-padding":
            end = len(tar_bytes.rstrip(b"\0"))
            tar_bytes = tar_bytes[:((end + 511) // 512) * 512 + 512]
        compressed = gzip.compress(tar_bytes, mtime=0)
        checksum = receiver.sha(compressed).encode() + b"  checkpoint.tar.gz\n"
        if mutation == "gzip-hash":
            checksum = b"0" * 64 + b"  checkpoint.tar.gz\n"
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_STORED) as outer:
            outer.writestr("checkpoint.tar.gzXjunk" if mutation == "nul-zip" else "checkpoint.tar.gz", compressed)
            outer.writestr("checkpoint.sha256", checksum)
            if mutation == "duplicate-zip":
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", UserWarning)
                    outer.writestr("checkpoint.sha256", checksum)
        payload = buffer.getvalue()
        if mutation == "nul-zip":
            payload = payload.replace(b"checkpoint.tar.gzXjunk", b"checkpoint.tar.gz\0junk")
        if mutation in ("zip64", "zip64-count-only"):
            end = len(payload) - 22
            fields = struct.unpack("<4s4H2IH", payload[end:])
            rec = struct.pack("<4sQ2H2I4Q", b"PK\x06\x06", 44, 45, 45, 0, 0,
                fields[3], fields[4], fields[5], fields[6])
            locator = struct.pack("<4sIQI", b"PK\x06\x07", 0, end, 1)
            sizes = (0xffffffff, 0xffffffff) if mutation == "zip64" else (fields[5], fields[6])
            sentinel = struct.pack("<4s4H2IH", b"PK\x05\x06", 0, 0, 65535, 65535, *sizes, 0)
            payload = payload[:end] + rec + locator + sentinel
        if mutation == "truncated-zip":
            payload = payload[:-12]
        self.archive = self.directory / "fixture.zip"; self.archive.write_bytes(payload)
        self.artifact = {"id": 123, "name": "lean-checkpoint-1", "expired": False,
            "workflow_run": {"id": self.run["id"], "head_sha": self.run["head_sha"]},
            "digest": "sha256:" + receiver.sha(payload), "size_in_bytes": len(payload)}
        self.pins = {"schema": "jain-b80f-push-hosted-receiver-pins/v1", "repository": receiver.REPOSITORY,
            "artifact_id": 123, "run_id": self.run["id"], "run_attempt": 1,
            "head_sha": self.run["head_sha"], "integration_commit": "f" * 40,
            "workflow_sha": "f" * 40, "owned_source_commit": "d" * 40,
            "validation_tree": "a" * 40, "integration_tree": "b" * 40,
            "source_sha256": self.sources, "identity": self.identity,
            "outer_zip_sha256": receiver.sha(payload), "outer_zip_bytes": len(payload),
            "artifact_metadata_sha256": receiver.sha(encoded(self.artifact)),
            "run_metadata_sha256": receiver.sha(encoded(self.run))}
        if mutation == "outer-hash":
            self.pins["outer_zip_sha256"] = "0" * 64; self.artifact["digest"] = "sha256:" + "0" * 64
            self.pins["artifact_metadata_sha256"] = receiver.sha(encoded(self.artifact))
        if mutation == "provider-hash":
            self.pins["artifact_metadata_sha256"] = "0" * 64
        for name, value in (("pins.json", self.pins), ("artifact.json", self.artifact), ("run.json", self.run)):
            (self.directory / name).write_bytes(encoded(value))

    def receive(self, mode="final"):
        return receiver.receive(self.directory / "pins.json", self.directory / "artifact.json",
            self.directory / "run.json", self.directory / "result", local_zip=self.archive, mode=mode)


class ReceiverTests(unittest.TestCase):
    def test_safe_subset_preserves_complete11_records(self):
        with tempfile.TemporaryDirectory() as directory:
            fixture = Fixture(directory); report = fixture.receive(); target = Path(directory) / "result"
            self.assertEqual(report["actual_gate_root_count"], 11)
            self.assertEqual(report["exported_owned_root_count"], 11)
            self.assertEqual(report["complete_owned_root_count"], 11)
            self.assertEqual(report["exported_owned_log_count"], 11)
            self.assertEqual(report["exported_owned_facet_count"], 66)
            self.assertEqual(report["proof_acceptance"], "not-performed-independent-review-required")
            self.assertTrue(report["reported_complete_fresh_pass"])
            self.assertEqual(len(list((target / fixture.prefix / "strict").rglob("*.*"))), 66)
            self.assertEqual(len(list((target / fixture.prefix / "logs").iterdir())), 11)
            self.assertFalse((target / "cache").exists())
            self.assertEqual((target / fixture.prefix / "strict-results.json").read_bytes(), encoded(fixture.results))
            self.assertEqual((target / fixture.prefix / "strict-inherited.json").read_bytes(), encoded(fixture.inherited))


    def test_strict_push_producer_provenance(self):
        cases = ("old-pr-schema", "pr-event", "foreign-branch", "foreign-workflow",
                 "foreign-head-commit", "foreign-head-tree", "different-compiled-commit",
                 "different-workflow-commit")
        for case in cases:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                fixture = Fixture(directory)
                if case == "old-pr-schema":
                    fixture.pins["schema"] = "jain-b80f-hosted-receiver-pins/v1"
                elif case == "pr-event":
                    fixture.run["event"] = "pull_request"
                elif case == "foreign-branch":
                    fixture.run["head_branch"] = "main"
                elif case == "foreign-workflow":
                    fixture.run["path"] = ".github/workflows/lean-ci.yml"
                elif case == "foreign-head-commit":
                    fixture.run["head_commit"]["id"] = "e" * 40
                elif case == "foreign-head-tree":
                    fixture.run["head_commit"]["tree_id"] = "e" * 40
                elif case == "different-compiled-commit":
                    fixture.pins["integration_commit"] = "e" * 40
                elif case == "different-workflow-commit":
                    fixture.pins["workflow_sha"] = "e" * 40
                fixture.pins["run_metadata_sha256"] = receiver.sha(encoded(fixture.run))
                (Path(directory) / "run.json").write_bytes(encoded(fixture.run))
                (Path(directory) / "pins.json").write_bytes(encoded(fixture.pins))
                with self.assertRaises(receiver.Rejected):
                    fixture.receive()
                self.assertFalse((Path(directory) / "result").exists())
                self.assertFalse(list(Path(directory).glob(".hosted-checkpoint-*")))

    def test_malformed_inputs_leave_no_output(self):
        for case in ("outer-hash", "member-hash", "gzip-hash", "provider-hash", "truncated-zip", "truncated-tar", "missing-end-padding", "path",
                     "duplicate-tar", "duplicate-zip", "link", "pax-size", "pax-link", "nul-zip", "scope-shrink"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                fixture = Fixture(directory, case)
                with self.assertRaises(Exception):
                    fixture.receive()
                self.assertFalse((Path(directory) / "result").exists())
                self.assertFalse(list(Path(directory).glob(".hosted-checkpoint-*")))
                self.assertFalse((Path(directory).parent / "escape").exists())

    def test_zip64_end_records(self):
        for case in ("zip64", "zip64-count-only"):
            with self.subTest(case=case), tempfile.TemporaryDirectory() as directory:
                fixture = Fixture(directory, case)
                self.assertTrue(fixture.receive()["reported_complete_fresh_pass"])

    def test_progress_never_becomes_final_acceptance(self):
        with tempfile.TemporaryDirectory() as directory:
            fixture = Fixture(directory, "progress")
            with self.assertRaises(receiver.Rejected):
                fixture.receive()
            report = fixture.receive("progress")
            self.assertFalse(report["reported_complete_fresh_pass"])
            self.assertEqual(report["reported_record_count"], 2)
            self.assertEqual(report["actual_gate_root_count"], 11)
            self.assertEqual(report["intended_owned_root_count"], 11)
            self.assertEqual(report["exported_owned_root_count"], 2)
            self.assertEqual(report["complete_owned_root_count"], 2)

    def test_existing_empty_output_is_not_replaced(self):
        with tempfile.TemporaryDirectory() as directory:
            fixture = Fixture(directory); output = Path(directory) / "result"; output.mkdir()
            before = output.stat().st_ino
            with self.assertRaises(receiver.Rejected):
                fixture.receive()
            self.assertEqual(output.stat().st_ino, before)
            staged = Path(directory) / "stage"; staged.mkdir()
            with self.assertRaises(FileExistsError):
                receiver.commit_no_replace(staged, output)
            self.assertTrue(staged.is_dir())

    def test_json_duplicate_and_unsafe_names(self):
        with self.assertRaises(receiver.Rejected):
            receiver.decode(b'{"a":1,"a":2}')
        for name in (".", "/absolute", "../parent", "a/../b", "a//b", "a\\b", "a/./b", "C:/x", "a\x00b"):
            with self.subTest(name=name), self.assertRaises(receiver.Rejected):
                receiver.safe_name(name)


class FakeResponse(io.BytesIO):
    def __init__(self, data, start, end, total, status=206, etag='"fixed"'):
        super().__init__(data)
        self.status = status
        self.headers = {"Content-Range": f"bytes {start}-{end}/{total}",
            "Content-Length": str(end - start + 1), "ETag": etag}


class RangeTests(unittest.TestCase):
    def make(self, data, mutation=None):
        calls = []
        def open_url(request, timeout):
            self.assertEqual(timeout, 30)
            start, end = map(int, request.headers["Range"].removeprefix("bytes=").split("-"))
            calls.append((start, end)); body = data[start:end + 1]
            if mutation == "changed" and len(calls) > 1:
                body = bytes([body[0] ^ 1]) + body[1:]
            if mutation == "truncated":
                body = body[:-1]
            response = FakeResponse(body, start, end, len(data), status=200 if mutation == "status" else 206)
            if mutation == "content-range":
                response.headers["Content-Range"] = "bytes 0-0/1"
            if mutation == "etag" and len(calls) > 1:
                response.headers["ETag"] = '"changed"'
            return response
        opener = receiver.HTTPRanges("https://offline.invalid/archive?secret=never-networked", len(data), open_url)
        return receiver.VerifiedRanges(len(data), opener, receiver.sha(data), block_size=1024), calls

    def test_whole_digest_and_nonsequential_ranges(self):
        data = bytes(range(256)) * 23
        source, calls = self.make(data); source.verify()
        self.assertEqual(calls, [(0, len(data) - 1)])
        source.seek(-31, io.SEEK_END); self.assertEqual(source.read(), data[-31:])
        source.seek(100); self.assertEqual(source.read(3000), data[100:3100])
        source.seek(1020); self.assertEqual(source.read(12), data[1020:1032])
        source.seek(len(data)); self.assertEqual(source.read(10), b"")
        self.assertGreater(len(calls), 1)

    def test_range_transport_failures_and_changed_object(self):
        for case in ("status", "content-range", "truncated", "changed", "etag"):
            with self.subTest(case=case):
                source, calls = self.make(b"abcdef" * 1000, case)
                with self.assertRaises(receiver.Rejected):
                    source.verify(); source.read(1)

    def test_signed_url_never_in_error(self):
        def bad_open(*args, **kwargs):
            raise OSError("https://offline.invalid/?secret=do-not-copy")
        opener = receiver.HTTPRanges("https://offline.invalid/?secret=do-not-copy", 3, bad_open)
        source = receiver.VerifiedRanges(3, opener, receiver.sha(b"abc"))
        with self.assertRaises(receiver.Rejected) as caught:
            source.verify()
        self.assertNotIn("secret", str(caught.exception))
        self.assertNotIn("https://", str(caught.exception))
        with self.assertRaises(receiver.Rejected) as malformed:
            receiver.HTTPRanges("https://[bad-host?secret=do-not-copy", 3)
        self.assertNotIn("secret", str(malformed.exception))


if __name__ == "__main__":
    unittest.main()
