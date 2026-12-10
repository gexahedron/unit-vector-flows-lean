#!/usr/bin/env python3
"""Small transport-only boundary checks; no proof, artifact or Git-object writes."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--checker", type=Path, required=True)
    p.add_argument("--report", type=Path, required=True)
    args = p.parse_args()
    before = hashlib.sha256(args.checker.read_bytes()).hexdigest()
    spec = importlib.util.spec_from_file_location("reassembly", args.checker)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    outcomes = []

    def rejects(label, call):
        try:
            call()
        except ValueError:
            outcomes.append({"check": label, "passed": True})
        else:
            raise AssertionError(label + " was accepted")

    for raw in (b"", b"publication bytes\n", bytes(range(256))):
        actual = subprocess.run(["git", "hash-object", "--stdin"], input=raw,
                                check=True, capture_output=True).stdout.decode().strip()
        assert mod.blob_sha(raw) == actual
    outcomes.append({"check": "three Git blob identities match read-only git hash-object", "passed": True})
    rejects("duplicate JSON key", lambda: mod.parse_json(b'{"x": 1, "x": 2}'))
    assert mod.parse_json(b'{"x": 1}') == {"x": 1}
    for suffix in ("../escape", "raw-archive//part", "raw-archive/./part", "raw-archive\\part"):
        rejects("noncanonical path " + suffix, lambda suffix=suffix: mod.safe_public_path(mod.DEST + suffix))
    rejects("wrong destination", lambda: mod.safe_public_path("docs/other/file.txt"))
    assert mod.safe_public_path(mod.DEST + "raw-archive/part-00000.bin.b64")
    for value in (True, 0, -1, 33):
        rejects("bounded integer " + repr(value), lambda value=value: mod.positive_int(value, 32, "fixture"))
    with tempfile.TemporaryDirectory(prefix="ea06-raw-payload-fixture-") as temporary:
        directory = Path(temporary)
        rejects("output inside input store", lambda: mod.publication_output_path(directory / "output", directory))
        rejects("output equals input store", lambda: mod.publication_output_path(directory, directory))
        alias = directory.parent / (directory.name + "-alias")
        alias.symlink_to(directory, target_is_directory=True)
        try:
            rejects("output parent symlink enters input store",
                    lambda: mod.publication_output_path(alias / "output", directory))
        finally:
            alias.unlink()
        raw = b"raw payload; this is not a Git repository\n"
        oid = mod.blob_sha(raw)
        payload = directory / oid
        payload.write_bytes(raw)
        reader = mod.LocalObjects(directory, {oid})
        assert reader.read(oid, 1024) == raw
        outcomes.append({"check": "exact local raw payload is readable", "passed": True})
        rejects("payload bound", lambda: reader.read(oid, 1))
        payload.write_bytes(raw + b"mutation")
        rejects("changed payload Git identity", lambda: reader.read(oid, 1024))
        payload.write_bytes(raw)
        extra = directory / ("a" * 40)
        extra.write_bytes(b"extra")
        rejects("unexpected local object", reader.check_set)
        extra.unlink()
        payload.unlink()
        rejects("missing local object", reader.check_set)
        target = directory / "target"
        target.write_bytes(raw)
        payload.symlink_to(target)
        rejects("symlink payload", lambda: mod.LocalObjects(directory, {oid}))
    after = hashlib.sha256(args.checker.read_bytes()).hexdigest()
    assert before == after
    result = {"schema": "jain-ea06-reassembly-boundary-test/v1", "checker_sha256": before,
              "all_checks_passed": True, "check_count": len(outcomes), "checks": outcomes,
              "git_operations": "read-only git hash-object --stdin; no -w",
              "artifact_scans": 0, "git_writes": 0, "network_calls": 0,
              "actual_reassembly_executed": False, "mathematical_acceptance": "none"}
    assert not args.report.exists()
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"checks": len(outcomes), "report_sha256": hashlib.sha256(args.report.read_bytes()).hexdigest(),
                      "checker_sha256": before, "acceptance": "none"}, sort_keys=True))


if __name__ == "__main__":
    main()
