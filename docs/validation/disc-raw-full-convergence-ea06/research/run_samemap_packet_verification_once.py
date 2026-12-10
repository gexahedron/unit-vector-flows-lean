#!/usr/bin/env python3
"""Observe one execution of the frozen packet checker; no acceptance decision."""
import argparse
import datetime
import hashlib
import json
import pathlib
import resource
import subprocess
import sys
import time

PROOF = "b16e565dcfd96800a8d0958e3277662a0ba11c66"
CONTROLLER = "73ab19d6fe54cac02db49102597651e06beec029"
RUN = 48570163175
ATTEMPT = 1
PINS = {
    "verify_disc_raw_packet_samemap_retry.py": "c9a1c507ecf4d5ebe4fb95eb263a5ec45465fee7578538efcc7465a2ad87567e",
    "finite_ledger_reader_samemap_repaired.py": "b6bb57c7aa9147ec1714d711c78a2e005921b5b660d2d2d7a3f5e38a1c815b44",
    "finite-audit-review-criteria-samemap-b16e56.json": "e845496b58f52a2603e2311986ca4d7ba3029ca3b5730c298e436a286129f7a8",
}

def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet-dir", required=True, type=pathlib.Path)
    parser.add_argument("--git-repo", required=True, type=pathlib.Path)
    parser.add_argument("--output-dir", required=True, type=pathlib.Path)
    args = parser.parse_args()
    controls = pathlib.Path(__file__).resolve().parent
    packet, git, output = args.packet_dir.resolve(), args.git_repo.resolve(), args.output_dir.resolve()
    if sys.platform != "linux":
        raise ValueError("Resource observation is defined for this Linux executor")
    for name, expected in PINS.items():
        if sha(controls / name) != expected:
            raise ValueError("Frozen verifier/finite input differs: " + name)
    pairs = [
        ("--authority-json", packet / "acquisition-authority.json"),
        ("--outer-zip", packet / "artifact.zip"),
        ("--archive", packet / "evidence.tar.gz"),
        ("--checksum-file", packet / "evidence.sha256"),
        ("--outside-manifest", packet / "manifest.json"),
        ("--ledger-reader", controls / "finite_ledger_reader_samemap_repaired.py"),
        ("--criteria", controls / "finite-audit-review-criteria-samemap-b16e56.json"),
    ]
    verifier = controls / "verify_disc_raw_packet_samemap_retry.py"
    paths = [path for _, path in pairs] + [verifier]
    before = {str(path): sha(path) for path in paths}
    self_before = sha(pathlib.Path(__file__).resolve())
    output.mkdir(parents=True, exist_ok=False)
    report_path = output / "verification-report.json"
    stdout_path = output / "verification-stdout.log"
    command = [sys.executable, str(verifier)]
    for flag, path in pairs:
        command.extend([flag, str(path)])
    command.extend(["--git-repo", str(git), "--output", str(report_path)])
    start_utc, start = now(), time.monotonic()
    with stdout_path.open("xb") as stream:
        child = subprocess.run(command, cwd=packet, stdout=stream, stderr=subprocess.STDOUT,
                               check=False)
    elapsed, finish_utc = time.monotonic() - start, now()
    after = {str(path): sha(path) for path in paths}
    self_after = sha(pathlib.Path(__file__).resolve())
    stable = before == after and self_before == self_after
    report = json.loads(report_path.read_bytes()) if report_path.is_file() else None
    identity = bool(report is not None
        and report.get("schema") == "jain-disc-raw-ea06-independent-packet-reconciliation/v1"
        and report.get("proof_commit") == PROOF
        and report.get("controller_commit") == CONTROLLER
        and report.get("hosted_run") == RUN and report.get("attempt") == ATTEMPT
        and report.get("review_script_sha256") == PINS[verifier.name]
        and report.get("input_boundary_stable") is True
        and report.get("immutable_input_files_sha256") == before)
    receipt = {
        "schema": "ea06-disc-raw-verifier-invocation/v1",
        "proof_commit": PROOF, "controller_commit": CONTROLLER,
        "hosted_run": RUN, "attempt": ATTEMPT,
        "command": command, "cwd": str(packet),
        "started_utc": start_utc, "finished_utc": finish_utc,
        "elapsed_seconds": elapsed,
        "peak_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "exit_code": child.returncode,
        "verifier_sha256": PINS[verifier.name],
        "invocation_driver_sha256": self_before,
        "invocation_driver_sha256_after": self_after,
        "input_files_sha256": before, "input_files_sha256_after": after,
        "input_boundary_stable": stable,
        "report_identity_matches": identity,
        "stdout_path": str(stdout_path), "stdout_sha256": sha(stdout_path),
        "report_path": str(report_path),
        "report_sha256": sha(report_path) if report is not None else None,
        "finite_ledger_report_sha256": report.get("finite_ledger_report_sha256") if report else None,
        "streamed_member_index_sha256": report.get("streamed_member_index_sha256") if report else None,
        "acceptance": "none; actual checker invocation observation only; independent original-contract review remains separate",
    }
    with (output / "verification-invocation.json").open("x") as stream:
        json.dump(receipt, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({key: receipt[key] for key in
        ("exit_code", "elapsed_seconds", "peak_rss_kib", "input_boundary_stable",
         "report_identity_matches", "report_sha256", "acceptance")}, sort_keys=True))
    return 0 if child.returncode == 0 and stable and identity else 1

if __name__ == "__main__":
    raise SystemExit(main())
