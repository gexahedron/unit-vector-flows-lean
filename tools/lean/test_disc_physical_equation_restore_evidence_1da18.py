"""Archive/path/hash rejection tests; no accepted verification fixture is created."""
import hashlib
import copy
import io
import os
from pathlib import Path
import stat
import tempfile
import unittest
from unittest import mock
import warnings
import zipfile

import disc_physical_equation_restore_evidence_1da18 as restore


class RestorationTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(
            prefix="disc-reception-test-", dir=os.environ.get("DISC_EQUATION_TEST_ROOT"))
        self.base = Path(self.temporary.name)

    def tearDown(self):
        self.temporary.cleanup()

    def archive(self, rows):
        data = io.BytesIO()
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", UserWarning)
            with zipfile.ZipFile(data, "w", compression=zipfile.ZIP_STORED) as archive:
                for name, body in rows:
                    archive.writestr(name, body)
        return data.getvalue()

    def inspect(self, data, files=None):
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            return restore.inspect_archive(archive, files or {"note.txt": restore.sha(b"note")})

    def parts(self, data):
        split = len(data) // 3
        bodies = [data[:split], data[split:2*split], data[2*split:]]
        parts = []
        for index, body in enumerate(bodies):
            name = f"{restore.ARCHIVE_NAME}.parts/{index:06d}.bin"
            target = self.base / name
            target.parent.mkdir(exist_ok=True)
            target.write_bytes(body)
            parts.append({"path": name, "sha256": restore.sha(body), "bytes": len(body)})
        return {"path": restore.ARCHIVE_NAME, "sha256": restore.sha(data), "bytes": len(data), "parts": parts}

    def test_exact_parts_with_missing_path_file_or_omitted_path_field(self):
        data = self.archive([("received/note.txt", b"note")])
        spec = self.parts(data)
        for omit_path in (False, True):
            current = copy.deepcopy(spec)
            if omit_path:
                current.pop("path")
            with self.subTest(omit_path=omit_path), restore.archive_source(self.base, current) as (stream, mode, verified):
                self.assertEqual(stream.read(), data)
                self.assertEqual(mode, "verified-parts")
                self.assertTrue(verified)
                restore.check_archive_bytes(stream, len(data), restore.sha(data))
            self.assertFalse((self.base / restore.ARCHIVE_NAME).exists())

    def test_wrong_part_hash_size_order_path_and_joined_hash(self):
        data = self.archive([("received/note.txt", b"note")])
        spec = self.parts(data)
        changes = [
            lambda x: x["parts"][0].update(sha256="0"*64),
            lambda x: x["parts"][0].update(bytes=x["parts"][0]["bytes"]+1),
            lambda x: x["parts"].reverse(),
            lambda x: x["parts"][0].update(path="../outside.bin"),
            lambda x: x.update(sha256="0"*64),
        ]
        for index, change in enumerate(changes):
            altered = copy.deepcopy(spec)
            change(altered)
            with self.subTest(change=index), self.assertRaises(ValueError):
                with restore.archive_source(self.base, altered):
                    pass
        self.assertFalse((self.base / restore.ARCHIVE_NAME).exists())

    def test_missing_and_symlink_parts_fail_closed(self):
        data = self.archive([("received/note.txt", b"note")])
        spec = self.parts(data)
        first = self.base / spec["parts"][0]["path"]
        original = first.read_bytes()
        first.unlink()
        with self.assertRaises(FileNotFoundError):
            with restore.archive_source(self.base, spec):
                pass
        other = self.base / "other.bin"
        other.write_bytes(original)
        first.symlink_to(other)
        with self.assertRaises(OSError):
            with restore.archive_source(self.base, spec):
                pass

    def test_standalone_archive_remains_supported(self):
        data = self.archive([("received/note.txt", b"note")])
        (self.base / restore.ARCHIVE_NAME).write_bytes(data)
        spec = {"path": restore.ARCHIVE_NAME, "bytes": len(data), "sha256": restore.sha(data)}
        with restore.archive_source(self.base, spec) as (stream, mode, verified):
            self.assertEqual(stream.read(), data)
            self.assertEqual(mode, "standalone")
            self.assertFalse(verified)

    def test_supplied_parts_are_checked_even_with_standalone_archive(self):
        data = self.archive([("received/note.txt", b"note")])
        spec = self.parts(data)
        (self.base / restore.ARCHIVE_NAME).write_bytes(data)
        with restore.archive_source(self.base, spec) as (stream, mode, verified):
            self.assertEqual(stream.read(), data)
            self.assertEqual(mode, "standalone")
            self.assertTrue(verified)
        first = self.base / spec["parts"][0]["path"]
        first.write_bytes(b"!"*first.stat().st_size)
        with self.assertRaises(ValueError):
            with restore.archive_source(self.base, spec):
                pass
        first.unlink()
        with self.assertRaises(FileNotFoundError):
            with restore.archive_source(self.base, spec):
                pass

    def test_missing_standalone_without_parts_and_empty_parts_rejected(self):
        spec = {"path": restore.ARCHIVE_NAME, "bytes": 1, "sha256": restore.sha(b"x")}
        with self.assertRaises(ValueError):
            with restore.archive_source(self.base, spec):
                pass
        spec["parts"] = []
        with self.assertRaises(ValueError):
            restore.archive_specification(spec)

    def test_exact_restore_idempotent_and_nonreceived_prefixes_ignored(self):
        data = self.archive([("received/nested/note.txt", b"note"),
                             ("controller/execution.json", b"{}"), ("incoming/job.log", b"log")])
        files = {"nested/note.txt": restore.sha(b"note")}
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            selected, _ = restore.inspect_archive(archive, files)
            destination = self.base / "new"
            self.assertEqual(restore.check_destinations(destination, selected, files), 0)
            self.assertFalse(destination.exists())
            self.assertEqual(restore.materialize(archive, destination, selected, files), 1)
            self.assertEqual(restore.materialize(archive, destination, selected, files), 0)
            self.assertEqual((destination / "nested/note.txt").read_bytes(), b"note")
            self.assertFalse((destination / "controller").exists())
            self.assertFalse((destination / "incoming").exists())

    def test_wrong_whole_archive_hash_and_size(self):
        data = self.archive([("received/note.txt", b"note")])
        path = self.base / "archive.zip"
        path.write_bytes(data)
        with restore.regular_file(path, restore.MAX_ARCHIVE) as stream:
            for size, digest in [(len(data), "0" * 64), (len(data) + 1, restore.sha(data))]:
                with self.subTest(size=size, digest=digest), self.assertRaises(ValueError):
                    restore.check_archive_bytes(stream, size, digest)
            restore.check_archive_bytes(stream, len(data), restore.sha(data))

    def test_received_hash_missing_and_extra_members(self):
        good = self.archive([("received/note.txt", b"note")])
        for files in [{"note.txt": "0"*64}, {"missing.txt": restore.sha(b"note")},
                      {"note.txt": restore.sha(b"note"), "missing.txt": restore.sha(b"x")}]:
            with self.subTest(files=files), self.assertRaises(ValueError):
                self.inspect(good, files)

    def test_duplicate_and_alias_paths(self):
        for bad in ["received/../outside", "/received/note.txt", "received\\note.txt",
                    "received/./note.txt", "received//note.txt", "received/note.txt/.."]:
            with self.subTest(path=bad), self.assertRaises(ValueError):
                self.inspect(self.archive([(bad, b"note")]))
        with self.assertRaises(ValueError):
            self.inspect(self.archive([("received/note.txt", b"note"), ("received/note.txt", b"note")]))
        raw = self.archive([("received/aXb", b"note")]).replace(b"received/aXb", b"received/a\0b")
        with self.assertRaises(ValueError):
            self.inspect(raw, {"a": restore.sha(b"note")})

    def test_unknown_prefix_and_linked_zip_member(self):
        with self.assertRaises(ValueError):
            self.inspect(self.archive([("foreign/note.txt", b"note")]))
        link = zipfile.ZipInfo("received/note.txt")
        link.create_system = 3
        link.external_attr = (stat.S_IFLNK | 0o777) << 16
        with self.assertRaises(ValueError):
            self.inspect(self.archive([(link, b"note")]))

    def test_zip_file_directory_collision(self):
        raw = self.archive([("received/note.txt", b"note"),
                            ("controller/a", b"x"), ("controller/a/b", b"y")])
        with self.assertRaises(ValueError):
            self.inspect(raw)

    def test_bounded_members_expansion_and_count(self):
        data = self.archive([("received/note.txt", b"note"), ("controller/log", b"test")])
        for bound, limit in [("MAX_MEMBER", 3), ("MAX_EXPANDED", 7), ("MAX_MEMBERS", 1)]:
            with self.subTest(bound=bound), mock.patch.object(restore, bound, limit), self.assertRaises(ValueError):
                self.inspect(data)

    def test_corrupt_member_crc(self):
        raw = bytearray(self.archive([("received/note.txt", b"note")]))
        offset = raw.index(b"note", raw.index(b"received/note.txt") + len(b"received/note.txt"))
        raw[offset] ^= 1
        with self.assertRaises((ValueError, zipfile.BadZipFile)):
            self.inspect(bytes(raw))

    def test_existing_different_file_is_never_overwritten(self):
        data = self.archive([("received/note.txt", b"note")])
        (self.base / "note.txt").write_bytes(b"keep")
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            selected, _ = restore.inspect_archive(archive, {"note.txt": restore.sha(b"note")})
            with self.assertRaises(ValueError):
                restore.check_destinations(self.base, selected, {"note.txt": restore.sha(b"note")})
            with self.assertRaises(ValueError):
                restore.materialize(archive, self.base, selected, {"note.txt": restore.sha(b"note")})
        self.assertEqual((self.base / "note.txt").read_bytes(), b"keep")

    def test_destination_file_and_ancestor_symlinks_are_rejected(self):
        data = self.archive([("received/note.txt", b"note")])
        outside = self.base / "outside"
        outside.mkdir()
        (outside / "note.txt").write_bytes(b"note")
        destination = self.base / "destination"
        destination.mkdir()
        (destination / "note.txt").symlink_to(outside / "note.txt")
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            selected, _ = restore.inspect_archive(archive, {"note.txt": restore.sha(b"note")})
            with self.assertRaises(OSError):
                restore.check_destinations(destination, selected, {"note.txt": restore.sha(b"note")})
            (self.base / "shortcut").symlink_to(outside, target_is_directory=True)
            with self.assertRaises(OSError):
                restore.check_destinations(self.base / "shortcut", selected, {"note.txt": restore.sha(b"note")})
        self.assertEqual((outside / "note.txt").read_bytes(), b"note")

    def test_special_destination_does_not_block(self):
        os.mkfifo(self.base / "note.txt")
        parent = restore.directory(self.base)
        try:
            with self.assertRaises(ValueError):
                restore.existing(parent, "note.txt", restore.sha(b"note"), 4)
        finally:
            os.close(parent)

    def test_input_symlink_and_fifo_rejected(self):
        target = self.base / "target"
        target.write_bytes(b"test")
        (self.base / "link").symlink_to(target)
        with self.assertRaises(OSError):
            restore.regular_file(self.base / "link", 100)
        os.mkfifo(self.base / "fifo")
        with self.assertRaises(ValueError):
            restore.regular_file(self.base / "fifo", 100)

    def test_temporary_name_collision_preserves_existing_file(self):
        data = self.archive([("received/note.txt", b"note")])
        keep = self.base / (".disc-reception-" + "0"*32)
        keep.write_bytes(b"keep")
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            selected, _ = restore.inspect_archive(archive, {"note.txt": restore.sha(b"note")})
            with mock.patch.object(restore.secrets, "token_hex", return_value="0"*32), self.assertRaises(FileExistsError):
                restore.materialize(archive, self.base, selected, {"note.txt": restore.sha(b"note")})
        self.assertEqual(keep.read_bytes(), b"keep")
        self.assertFalse((self.base / "note.txt").exists())

    def test_duplicate_json_nonfinite_and_bad_manifest_hash(self):
        for raw in [b'{"x":1,"x":2}', b'{"x":NaN}']:
            with self.assertRaises(ValueError):
                restore.decode(raw)
        with self.assertRaises(ValueError):
            restore.load_manifest(b"{}", "0"*64)


if __name__ == "__main__":
    unittest.main()
