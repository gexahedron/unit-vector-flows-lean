#!/usr/bin/env python3
"""Exercise the V2 receiver/helper/parser with one source-bound synthetic 110-root checkpoint."""
import base64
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
spec = importlib.util.spec_from_file_location("receiver_v2_fixture", HERE / "test_receive_hosted_checkpoint_v2.py")
fixture_module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture_module)

def main():
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        fixture = fixture_module.Fixture(root)
        shutil.copyfile(root / "artifact.json", root / "artifact-provider.json")
        shutil.copyfile(root / "run.json", root / "workflow-run.json")
        consumer = {"GITHUB_REPOSITORY": fixture_module.receiver.REPOSITORY,
            "GITHUB_RUN_ID": "123", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_SHA": "0" * 40}
        environment = {**os.environ, **consumer}
        environment.pop("GITHUB_OUTPUT", None)
        helper = HERE / "hosted-log-transport-v2.py"
        output = root / "transport"
        prepared = subprocess.run([sys.executable, str(helper), "prepare", "--inputs", str(root),
            "--zip", str(fixture.archive), "--out", str(output)],
            check=True, capture_output=True, text=True, env=environment)
        transport = json.loads((output / "transport.json").read_bytes())
        assert transport["actual_gate_roots"] == 110 and transport["owned_roots"] == 9
        logs = []
        for index in range(transport["part_count"]):
            emitted = subprocess.run([sys.executable, str(helper), "emit", "--out", str(output),
                "--part", str(index)], check=True, capture_output=True, text=True, env=environment)
            logs.append({"job_id": 1000 + index,
                "content": (prepared.stdout if index == 0 else "") + emitted.stdout})
        command = (
            'const fs=require("fs");'
            'const {parseHostedEvidenceLogs}=require(process.argv[1]);'
            'const input=JSON.parse(fs.readFileSync(0,"utf8"));'
            'process.stdout.write(JSON.stringify(parseHostedEvidenceLogs(input.logs,input.expected)));')
        parsed = subprocess.run(["node", "-e", command, str(HERE / "hosted-log-parser-v2.js")],
            input=json.dumps({"logs": logs, "expected": {"consumer": consumer, "receive_job_id": 1000}}),
            check=True, capture_output=True, text=True)
        result = json.loads(parsed.stdout)
        archive = base64.b64decode(result["archive_base64"], validate=True)
        assert archive == (output / "owned-evidence.tar.gz").read_bytes()
        expected_logs = {fixture.prefix + "/logs/" + m + ".log" for m in fixture_module.receiver.OWNED}
        assert len(expected_logs) == 9
        assert {p for p in result["files"] if "/logs/" in p} == expected_logs
        for name in expected_logs:
            assert result["files"][name]["text"].encode() == fixture.files[name]
        with tarfile.open(fileobj=io.BytesIO(archive), mode="r:gz") as package:
            names = set(package.getnames())
            facets = {p for p in names if "/strict/" in p}
            assert len(facets) == 54
            for name in ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json"):
                path = fixture.prefix + "/" + name
                assert package.extractfile(path).read() == fixture.files[path]
                assert result["files"][path]["text"].encode() == fixture.files[path]
            assert not any(p.startswith("cache/") for p in names)
            report = json.loads(package.extractfile("receiver-report.json").read())
            assert report["actual_gate_root_count"] == 110
            assert report["exported_owned_log_count"] == 9
            assert report["exported_owned_facet_count"] == 54
        print(json.dumps({"scope": 110, "owned_logs": 9, "owned_facets": 54,
            "actual_helper_prepare_emit_parser_roundtrip": "passed",
            "original_metadata_bytes": "preserved", "archive_bytes": len(archive),
            "archive_sha256": hashlib.sha256(archive).hexdigest(),
            "part_count": transport["part_count"], "actual_producer_evidence": "not-received"},
            sort_keys=True))

if __name__ == "__main__":
    main()
