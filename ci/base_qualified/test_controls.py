"""Bounded synthetic controls; no provider access or Lean compilation."""
import hashlib
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import common_ci
import checkpoint_transport as transport
import qualify_namespace as qn
import restore_raw
import validate
from ci_common import PARTS


class ControlTests(unittest.TestCase):
    def test_complete_archive_stream_and_corruption(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            marker = json.dumps(transport.MARKER).encode()
            payload = {"build/ci-cache-pin.json": marker, "build/logs/M.log": b"genuine log\n",
                       "build/logs/Unselected.log": b"also authenticated\n"}
            inventory = {"files": {n: {"bytes": len(v), "sha256": hashlib.sha256(v).hexdigest()}
                                    for n, v in payload.items()}}
            inventory_bytes = json.dumps(inventory).encode()
            def make(name, corrupt=False, linked=False):
                with tarfile.open(root / name, "w:gz") as archive:
                    for n, v in payload.items():
                        data = b"altered" if corrupt and n.endswith("Unselected.log") else v
                        item = tarfile.TarInfo(n)
                        item.size = len(data)
                        if linked and n.endswith("M.log"):
                            item.type, item.linkname = tarfile.SYMTYPE, "/etc/passwd"
                        archive.addfile(item, io.BytesIO(data))
                    item = tarfile.TarInfo("inventory.json")
                    item.size = len(inventory_bytes)
                    archive.addfile(item, io.BytesIO(inventory_bytes))
            chosen = {"build/ci-cache-pin.json", "build/logs/M.log"}
            make("good.tar.gz")
            target = root / "good"
            target.mkdir()
            selected = restore_raw.stream_verified(root / "good.tar.gz", inventory_bytes, inventory, chosen, target)
            self.assertEqual(set(selected), chosen)
            self.assertFalse((target / "build/logs/Unselected.log").exists())
            for name, flags in (("bad.tar.gz", {"corrupt": True}), ("link.tar.gz", {"linked": True})):
                make(name, **flags)
                target = root / name.replace(".tar.gz", "")
                target.mkdir()
                with self.assertRaises(RuntimeError):
                    restore_raw.stream_verified(root / name, inventory_bytes, inventory, chosen, target)

    def test_cycle_and_descendant_order(self):
        nodes = {"A": {"imports": ["B", "B"]}, "B": {"imports": ["C"]}, "C": {"imports": []}}
        self.assertEqual(qn.topo(nodes, set(nodes)), ["C", "B", "A"])
        nodes["C"]["imports"] = ["A"]
        with self.assertRaises(RuntimeError):
            qn.topo(nodes, set(nodes))

    def test_private_owned_output_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            root, modules = Path(directory), ["JainFirst.Test.One", "JainFirst.Test.Two"]
            run = root / "run"
            private = run / "strict"
            records = []
            for module in modules:
                stem = private / Path(*module.split("."))
                stem.parent.mkdir(parents=True, exist_ok=True)
                outputs = {}
                for suffix in PARTS:
                    path = Path(str(stem) + suffix)
                    path.write_bytes(b"fresh")
                    outputs[str(path.relative_to(run))] = hashlib.sha256(b"fresh").hexdigest()
                records.append({"module": module, "status": "passed", "outputs_sha256": outputs,
                                "imports_sha256": {}})
            direct = private / "JainFirst/Test/One.olean"
            records[1]["imports_sha256"] = {str(direct): hashlib.sha256(b"fresh").hexdigest()}
            validate.review_receipts(records, private, run, modules)
            stale = root / "cached/JainFirst/Test/One.olean"
            stale.parent.mkdir(parents=True)
            stale.write_bytes(b"fresh")
            records[1]["imports_sha256"] = {str(stale): hashlib.sha256(b"fresh").hexdigest()}
            with self.assertRaises(RuntimeError):
                validate.review_receipts(records, private, run, modules)
            records[1]["imports_sha256"] = {str(direct): hashlib.sha256(b"fresh").hexdigest()}
            (private / "JainFirst/Test/One.ir.sig").unlink()
            with self.assertRaises(RuntimeError):
                validate.review_receipts(records, private, run, modules)

    def test_unchanged_common_namespace_excludes_all_owned_companions(self):
        with tempfile.TemporaryDirectory() as directory:
            root, run = Path(directory), Path(directory) / "run"
            source = root / ".lake/build/lib/lean/JainFirst/Test"
            source.mkdir(parents=True)
            for name in ("Own.olean", "Own.ir.sig", "Own.olean.hash", "Other.olean", "Other.trace"):
                (source / name).write_bytes(b"original")
            with common_ci.fresh_project_namespace(root, run, ["JainFirst.Test.Own"]) as borrowed:
                fresh = run / "strict/JainFirst/Test"
                self.assertFalse(list(fresh.glob("Own.*")))
                self.assertEqual(len(borrowed), 2)
                (fresh / "Own.olean").write_bytes(b"fresh")
            self.assertEqual((source / "Own.olean").read_bytes(), b"original")
            self.assertEqual((run / "strict/JainFirst/Test/Own.olean").read_bytes(), b"fresh")
            self.assertFalse((run / "strict/JainFirst/Test/Other.olean").exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
