#!/usr/bin/env python3
"""Offline Equation-only archive resource-bound test; never receives a real producer."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MIB = 1024**2
FACET_BYTES = 17 * MIB + 65536
def module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(value)
    return value
fixture_module = module("limit_fixture", HERE / "test_receive_source_checkpoint_440d.py")
helper = module("limit_helper", HERE / "hosted-source-transport-440d.py")

def run_scope(scope_preset):
    with tempfile.TemporaryDirectory(prefix="eq32-") as temporary:
        root = Path(temporary)
        fixture = fixture_module.Fixture(root, scope_preset=scope_preset)
        # One original facet becomes reproducible incompressible data. All original
        # receipt, inventory, provider, and outer-archive hashes are then regenerated.
        data = random.Random(0x440D).randbytes(FACET_BYTES)
        large_module = fixture.roots[-1]
        relative = "strict/" + large_module.replace(".", "/") + ".olean.private"
        path = fixture.prefix + "/" + relative
        assert path in fixture.files
        fixture.files[path] = data
        data_sha = hashlib.sha256(data).hexdigest()
        record = next(row for row in fixture.results["records"] if row["module"] == large_module)
        record["outputs_sha256"][relative] = data_sha
        fixture.files[fixture.prefix + "/strict-results.json"] = fixture_module.encoded(fixture.results)
        fixture.marker["files_sha256"] = {
            name: hashlib.sha256(body).hexdigest() for name, body in fixture.files.items()}
        fixture.write_archive(None)
        del data
        shutil.copyfile(root / "artifact.json", root / "artifact-provider.json")
        shutil.copyfile(root / "run.json", root / "workflow-run.json")
        consumer = {"GITHUB_REPOSITORY": fixture_module.receiver.REPOSITORY,
            "GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": "0" * 40}
        environment = {**os.environ, **consumer}
        environment.pop("GITHUB_OUTPUT", None)
        output = root / "transport"
        prepared = subprocess.run([sys.executable, str(HERE / "hosted-source-transport-440d.py"),
            "prepare", "--inputs", str(root), "--zip", str(fixture.archive), "--out", str(output)],
            capture_output=True, text=True, env=environment)
        archive = output / "owned-evidence.tar.gz"
        verified = root / "transport-verified"
        archive_bytes = archive.stat().st_size
        assert 16 * MIB < archive_bytes <= 32 * MIB, archive_bytes
        limit = 32 * MIB if scope_preset == "equation57" else 16 * MIB
        size_lines = [line for line in prepared.stdout.splitlines()
                      if line.startswith("JAIN440D_ARCHIVE_SIZE ")]
        assert len(size_lines) == 1
        size_marker = json.loads(size_lines[0].split(" ", 1)[1])
        assert size_marker == {"scope_preset": scope_preset, "archive_bytes": archive_bytes,
                               "archive_limit_bytes": limit}
        receiver_report = json.loads((verified / "receiver-report.json").read_bytes())
        count = len(fixture.roots)
        assert receiver_report["reported_complete_fresh_pass"] is True
        assert receiver_report["exported_owned_log_count"] == count
        assert receiver_report["exported_owned_facet_count"] == 6 * count
        for name, body in fixture.files.items():
            if name != fixture.unselected:
                assert (verified / name).read_bytes() == body

        if scope_preset == "equation57":
            assert prepared.returncode == 0, prepared.stderr
            assert prepared.stdout.index("JAIN440D_ARCHIVE_SIZE ") < prepared.stdout.index("JAIN440D_TRANSPORT_READY ")
            transport = json.loads((output / "transport.json").read_bytes())
            first_output = prepared.stdout
        else:
            assert prepared.returncode != 0
            assert "Actual owned archive exceeds reviewed preset transport bound" in prepared.stderr
            assert "JAIN440D_TRANSPORT_READY " not in prepared.stdout
            assert not (output / "transport.json").exists()
            # Test-only over-limit frames bypass prepare's failed resource guard.
            # They exercise the parser/root backstops, and must both be rejected.
            output = root / "test-only-overlimit-frames"
            output.mkdir()
            prefix = fixture.prefix
            audit = prefix + "/logs/" + fixture.scope["audit"] + ".log"
            metadata = ["receiver-report.json", "consumer-manifest.json"] + [
                prefix + "/" + name for name in
                ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")
            ] + ["provider/artifact.json", "provider/run.json", "expected-pins.json"]
            other_logs = sorted(prefix + "/logs/" + m + ".log" for m in fixture.roots
                                if m != fixture.scope["audit"])
            archive_info = {"archive_bytes": archive_bytes, "archive_sha256": helper.digest(archive)}
            parts, sha, size = helper.split_payload(
                helper.protocol(verified, [audit, *metadata, *other_logs], archive, archive_info), output)
            transport = {"schema": "jain-440d-log-transport/v1", "scope_preset": scope_preset,
                "consumer": consumer, **archive_info, "payload_bytes": size, "payload_sha256": sha,
                "parts": parts, "part_count": len(parts), "actual_gate_roots": count, "owned_roots": count}
            helper.write_json(output / "transport.json", transport)
            first_output = helper.framing("TRANSPORT_READY", {key: transport[key] for key in (
                "scope_preset", "archive_sha256", "archive_bytes", "payload_sha256",
                "payload_bytes", "part_count", "actual_gate_roots", "owned_roots")}) + "\n"
        logs = []
        for index in range(transport["part_count"]):
            emitted = subprocess.run([sys.executable, str(HERE / "hosted-source-transport-440d.py"),
                "emit", "--out", str(output), "--part", str(index)],
                check=True, capture_output=True, text=True, env=environment)
            text = (first_output if index == 0 else "") + emitted.stdout
            logs.append({"job_id": 1000 + index, "content":
                "".join("2026-12-10T00:00:00.1234567Z " + line + "\r\n" for line in text.splitlines())})
        argument = {"scope_preset": scope_preset, "logs": logs, "archive_path": str(archive),
            "expected": {"consumer": consumer, "receive_job_id": 1000, "scope_preset": scope_preset,
                         "pins_json": (root / "pins.json").read_text()},
            "checkpoint_text": fixture_module.encoded(fixture.marker).decode(),
            "large_facet": {"path": path, "bytes": FACET_BYTES, "sha256": data_sha}}
        if scope_preset == "coherent12":
            names = [audit, *metadata, *other_logs]
            argument["test_only_direct_recovered"] = {
                "schema": "jain-440d-cloud-received-log-transport/v1",
                "transport_verification": "all-parts-full-text-and-archive-digests-verified",
                "scope_preset": scope_preset, "consumer": consumer,
                "parts": [{"index": 0, "job_id": 1000}],
                **archive_info, "archive_base64": base64.b64encode(archive.read_bytes()).decode(),
                "files": {name: {"text": (verified / name).read_bytes().decode("utf-8"),
                    "bytes": (verified / name).stat().st_size, "sha256": helper.digest(verified / name)}
                    for name in names}}
        checked = subprocess.run(["node", "--max-old-space-size=768",
            str(HERE / "test_source_archive_limits_440d.js")],
            input=json.dumps(argument), capture_output=True, text=True, check=True)
        result = json.loads(checked.stdout)
        assert 1 < transport["part_count"] <= 32
        print(json.dumps({"scope_preset": scope_preset, "original_facet": argument["large_facet"],
            "size_marker": size_marker, "helper_exit_code": prepared.returncode,
            "part_count": transport["part_count"], "archive_sha256": helper.digest(archive),
            "all_selected_original_bytes_preserved": True, "checks": result,
            "actual_producer_evidence": "not-received",
            "fixture": "synthetic; Python Random(0x440D).randbytes(17 MiB + 65536)"}, sort_keys=True))

if __name__ == "__main__":
    for scope in ("equation57", "coherent12"):
        run_scope(scope)
