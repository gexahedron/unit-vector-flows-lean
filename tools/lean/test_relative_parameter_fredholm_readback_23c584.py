"""Transport-only tests; fixtures do not represent mathematical proof acceptance."""
import base64
from contextlib import redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SOURCE = Path(__file__).with_name("relative_parameter_fredholm_readback_23c584.py")
SPEC = importlib.util.spec_from_file_location("fredholm_readback", SOURCE)
readback = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(readback)


def encoded(value):
    return (json.dumps(value, sort_keys=True) + "\n").encode()


class ReadbackTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name)
        self.root = self.base / "evidence"
        self.root.mkdir()
        self.name = "contracts/MovingAudit.json"
        self.data = encoded({"complete_type": "∀ x : ℝ, x = x\n" * 2000})
        self.payload = self.root / self.name
        self.payload.parent.mkdir()
        self.payload.write_bytes(self.data)
        self.status = {
            "status": "evidence-consistent; independent mathematical review required",
            "evidence_complete": True, "checkpoint_complete": True,
            "provider_authenticated": True, "blueprint_status_change": False,
            "mathematical_acceptance": "pending independent review",
        }
        status_raw = encoded(self.status)
        self.metadata = {"bytes": len(self.data), "sha256": readback.sha(self.data)}
        self.index = {"complete_retained_files": {self.name: self.metadata},
                      "verification_sha256": readback.sha(status_raw)}
        index_raw = encoded(self.index)
        (self.root / "verification.json").write_bytes(status_raw)
        (self.root / "evidence-files.json").write_bytes(index_raw)
        self.request = {
            "schema": readback.SCHEMA,
            "verification_sha256": readback.sha(status_raw),
            "evidence_files_sha256": readback.sha(index_raw),
            "max_export_bytes": readback.MAX_EXPORT,
            "files": [{"path": self.name, **self.metadata, "start": 0,
                       "end": len(self.data), "whole_file": True}],
        }
        self.request_path = self.base / "selection.json"

    def capture(self):
        self.request_path.write_bytes(encoded(self.request))
        output = io.StringIO()
        with redirect_stdout(output):
            readback.run(self.root, self.request_path)
        return [tuple(line.split(" ", 1)) for line in output.getvalue().splitlines()]

    def preflight_rejects(self):
        self.request_path.write_bytes(encoded(self.request))
        output = io.StringIO()
        with redirect_stdout(output), self.assertRaises((ValueError, FileNotFoundError)):
            readback.run(self.root, self.request_path)
        self.assertEqual(output.getvalue(), "")

    def recover(self, frames):
        self.assertEqual(frames[0][0], "FREDHOLM_READBACK_BEGIN")
        self.assertEqual(frames[-1][0], "FREDHOLM_READBACK_END")
        start, end = json.loads(frames[0][1]), json.loads(frames[-1][1])
        for key, value in start.items():
            self.assertEqual(end[key], value)
        self.assertTrue(end["transport_complete"])
        self.assertEqual(end["mathematical_acceptance"], "pending independent review")
        row = start["files"][0]
        offset, result = row["start"], bytearray()
        for tag, raw in frames[1:-1]:
            self.assertEqual(tag, "FREDHOLM_READBACK_CHUNK")
            chunk = json.loads(raw)
            part = base64.b64decode(chunk["base64"], validate=True)
            self.assertEqual(chunk["path"], row["path"])
            self.assertEqual(chunk["offset"], offset)
            self.assertEqual(chunk["bytes"], len(part))
            self.assertEqual(chunk["sha256"], readback.sha(part))
            self.assertLessEqual(len(part), readback.CHUNK)
            offset += len(part)
            result.extend(part)
        self.assertEqual(offset, row["end"])
        self.assertEqual(end["chunks"], len(frames) - 2)
        self.assertEqual(len(result), start["export_bytes"])
        return bytes(result)

    def test_complete_roundtrip_and_metadata_bootstrap(self):
        self.assertEqual(self.recover(self.capture()), self.data)
        path = "evidence-files.json"
        data = (self.root / path).read_bytes()
        self.request["files"] = [{"path": path, "bytes": len(data),
            "sha256": readback.sha(data), "start": 0, "end": len(data), "whole_file": True}]
        self.assertEqual(self.recover(self.capture()), data)

    def test_exact_partial_range_roundtrip(self):
        row = self.request["files"][0]
        row.update(start=17, end=len(self.data) - 11, whole_file=False)
        self.assertEqual(self.recover(self.capture()), self.data[17:-11])

    def test_missing_or_tampered_file_emits_no_frames(self):
        self.payload.unlink()
        self.preflight_rejects()
        self.payload.write_bytes(b"x" * len(self.data))
        self.preflight_rejects()

    def test_unsafe_path_and_symlink_emits_no_frames(self):
        row = self.request["files"][0]
        for name in ("../escape", "/tmp/escape", "contracts/../escape", "contracts//escape", "a\\b"):
            with self.subTest(name=name):
                row["path"] = name
                self.preflight_rejects()
        row["path"] = self.name
        target = self.base / "outside"
        target.write_bytes(self.data)
        self.payload.unlink()
        self.payload.symlink_to(target)
        self.preflight_rejects()

    def test_range_gap_and_limit_emits_no_frames(self):
        row = self.request["files"][0]
        for values in ({"start": 1}, {"end": len(self.data) - 1},
                       {"end": len(self.data) + 1}, {"start": -1}):
            with self.subTest(values=values):
                old = dict(row)
                row.update(values)
                self.preflight_rejects()
                row.update(old)
        self.request["max_export_bytes"] = len(self.data) - 1
        self.preflight_rejects()

    def test_wrong_metadata_or_incomplete_receiver_emits_no_frames(self):
        self.request["verification_sha256"] = "0" * 64
        self.preflight_rejects()
        self.status["evidence_complete"] = False
        status_raw = encoded(self.status)
        (self.root / "verification.json").write_bytes(status_raw)
        self.request["verification_sha256"] = readback.sha(status_raw)
        self.index["verification_sha256"] = readback.sha(status_raw)
        index_raw = encoded(self.index)
        (self.root / "evidence-files.json").write_bytes(index_raw)
        self.request["evidence_files_sha256"] = readback.sha(index_raw)
        self.preflight_rejects()

    def test_mid_export_tamper_never_emits_complete_end(self):
        self.request_path.write_bytes(encoded(self.request))
        output, original = io.StringIO(), readback.emit

        def mutate(tag, value):
            original(tag, value)
            if tag == "FREDHOLM_READBACK_BEGIN":
                self.payload.write_bytes(b"x" * len(self.data))

        with redirect_stdout(output), patch.object(readback, "emit", mutate), self.assertRaises(ValueError):
            readback.run(self.root, self.request_path)
        self.assertIn("FREDHOLM_READBACK_BEGIN", output.getvalue())
        self.assertNotIn("FREDHOLM_READBACK_END", output.getvalue())

    def test_readback_requires_every_contiguous_frame(self):
        frames = self.capture()
        self.assertGreater(len(frames), 3)
        with self.assertRaises(AssertionError):
            self.recover(frames[:1] + frames[2:])


if __name__ == "__main__":
    unittest.main()
