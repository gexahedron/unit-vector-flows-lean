#!/usr/bin/env python3
"""Run both closed synthetic scopes through the actual receiver/helper/parser/root verifier."""
import base64
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("source_receiver_fixture", HERE / "test_receive_source_checkpoint_440d.py")
fixture_module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture_module)

def repack(members):
    result = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=result, compresslevel=9, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as package:
            for name, data in members:
                info = tarfile.TarInfo(name)
                info.size = len(data); info.mode = 0o644; info.mtime = 0
                package.addfile(info, io.BytesIO(data))
    return result.getvalue()

def archive_fields(data):
    return {"archive_base64": base64.b64encode(data).decode(),
            "archive_bytes": len(data), "archive_sha256": hashlib.sha256(data).hexdigest()}

def run_scope(scope_preset):
    scope = fixture_module.receiver.SCOPE_PRESETS[scope_preset]
    count = len(scope["roots"])
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        fixture = fixture_module.Fixture(root, scope_preset=scope_preset)
        shutil.copyfile(root / "artifact.json", root / "artifact-provider.json")
        shutil.copyfile(root / "run.json", root / "workflow-run.json")
        consumer = {"GITHUB_REPOSITORY": fixture_module.receiver.REPOSITORY,
            "GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": "0" * 40}
        environment = {**os.environ, **consumer}
        environment.pop("GITHUB_OUTPUT", None)
        helper = HERE / "hosted-source-transport-440d.py"
        output = root / "transport"
        prepared = subprocess.run([sys.executable, str(helper), "prepare", "--inputs", str(root),
            "--zip", str(fixture.archive), "--out", str(output)],
            check=True, capture_output=True, text=True, env=environment)
        transport = json.loads((output / "transport.json").read_bytes())
        assert transport["scope_preset"] == scope_preset
        assert transport["actual_gate_roots"] == count and transport["owned_roots"] == count
        logs = []
        for index in range(transport["part_count"]):
            emitted = subprocess.run([sys.executable, str(helper), "emit", "--out", str(output),
                "--part", str(index)], check=True, capture_output=True, text=True, env=environment)
            payload = (prepared.stdout if index == 0 else "") + emitted.stdout
            logs.append({"job_id": 1000 + index,
                "content": "".join("2026-12-10T00:00:00.1234567Z " + line + "\r\n"
                    for line in payload.splitlines())})
        original_archive = (output / "owned-evidence.tar.gz").read_bytes()
        with tarfile.open(fileobj=io.BytesIO(original_archive), mode="r:gz") as package:
            members = [(info.name, package.extractfile(info).read()) for info in package.getmembers()]
        last_facet = sorted(name for name, _ in members if "/strict/" in name)[-1]
        changed = [(name, bytes([data[0] ^ 1]) + data[1:] if name == last_facet else data)
                   for name, data in members]
        missing = [(name, data) for name, data in members if name != last_facet]
        duplicate = members + [(name, data) for name, data in members if name == last_facet]
        mutations = {
            "changed-last-facet": archive_fields(repack(changed)),
            "missing-last-facet": archive_fields(repack(missing)),
            "duplicate-last-facet": archive_fields(repack(duplicate)),
            "trailing-gzip-byte": archive_fields(original_archive + b"\0"),
        }
        parsed = subprocess.run(["node", str(HERE / "test_source_archive_440d.js")],
            input=json.dumps({"logs": logs, "expected": {
                "consumer": consumer, "receive_job_id": 1000, "scope_preset": scope_preset,
                "pins_json": (root / "pins.json").read_text()},
                "checkpoint_text": fixture_module.encoded(fixture.marker).decode(),
                "archive_mutations": mutations}),
            check=True, capture_output=True, text=True)
        checked = json.loads(parsed.stdout)
        result, archive_result = checked["recovered"], checked["archive_result"]
        archive = base64.b64decode(result["archive_base64"], validate=True)
        assert archive == original_archive
        expected_logs = {fixture.prefix + "/logs/" + m + ".log" for m in scope["roots"]}
        assert len(expected_logs) == count
        assert {p for p in result["files"] if "/logs/" in p} == expected_logs
        assert len(result["files"]) == count + 9
        for name in expected_logs:
            assert result["files"][name]["text"].encode() == fixture.files[name]
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as package:
            names = set(package.getnames())
            assert len(names) == 7 * count + 11
            facets = {p for p in names if "/strict/" in p}
            assert len(facets) == 6 * count
            for path, original in fixture.files.items():
                if path != fixture.unselected:
                    assert package.extractfile(path).read() == original
            for name in ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json"):
                path = fixture.prefix + "/" + name
                assert result["files"][path]["text"].encode() == fixture.files[path]
            assert package.extractfile("checkpoint.json").read() == fixture_module.encoded(fixture.marker)
            assert not any(p.startswith("cache/") for p in names)
            report = json.loads(package.extractfile("receiver-report.json").read())
            assert report["scope_preset"] == scope_preset and report["actual_gate_root_count"] == count
            assert report["exported_owned_log_count"] == count
            assert report["exported_owned_facet_count"] == 6 * count
        assert archive_result["regular_members"] == 7 * count + 11
        assert archive_result["original_checkpoint_exact"] is True
        print(json.dumps({"scope_preset": scope_preset, "scope": count, "owned_logs": count,
            "owned_facets": 6 * count, "original_records": count,
            "actual_helper_prepare_emit_parser_root_roundtrip": "passed",
            "original_metadata_and_all_selected_body_bytes": "preserved",
            "archive_bytes": len(archive), "archive_sha256": hashlib.sha256(archive).hexdigest(),
            "part_count": transport["part_count"], "root_archive_verification": archive_result,
            "actual_producer_evidence": "not-received"}, sort_keys=True))

if __name__ == "__main__":
    for scope_preset in fixture_module.receiver.SCOPE_PRESETS:
        run_scope(scope_preset)
