#!/usr/bin/env python3
"""Read-only GitHub recovery of seven already approved content-addressed objects.

The only GitHub requests here are fixed GETs. The working checkout is local to
this disposable runner; no Git refs, commits, or repository contents are pushed.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from publish_unreferenced_blobs_f15f import EVIDENCE, fingerprint, require

ROOT = Path(__file__).resolve().parents[3]
DOCS = ROOT / "docs/validation/continuation-homotopy-small-energy-f15f"
PACKET = DOCS / "accepted-s2"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/homotopy-small-energy-evidence-upload-20261210-f15f"
EXPECTED = {
    "integrate_metadata.py": "dc70fe14283d73f186a4cdf8b38f8bd21de979eaa07f175eafe88e1eb7c1b756",
    "accepted-s2/acceptance.json": "e3fc7c8bab53a1735e7970b97149afcdf87d3774342a1ad686634f4fec9942ef",
    "accepted-s2/receive_relay_f15f.py": "2c72124c86ef9b3b0220331f8025bd2fb2cc560292b2194f7e21039b17f1c5ca",
    "accepted-s2/receive_hosted_evidence_f15f.py": "d0ba5a860f9d7d7edbad996e1e8284bf9f40bbb67b0e13cbd80ca9e0b1736bff",
    "accepted-s2/relay/qualified-workflow.yml": "08de063d5b5184a1bb8271b18c165eeed87653ff51e72fd4683f7e4d0606bac1",
}


def main():
    require(sys.flags.optimize == 0, "Do not disable reviewed checks")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA"),
            "Unexpected repository or support workflow source")
    for name, digest in EXPECTED.items():
        p = DOCS / name
        require(p.is_file() and not p.is_symlink()
                and fingerprint(p.read_bytes())["sha256"] == digest,
                "Frozen accepted helper/evidence input changed: " + name)
    work = ROOT / ".homotopy-object-preparation"
    work.mkdir(exist_ok=False)
    endpoints = {
        "run.json": "actions/runs/48523475291",
        "job.json": "actions/jobs/149071990550",
        "artifact.json": "actions/artifacts/16393227722",
    }
    for name, endpoint in endpoints.items():
        with (work / name).open("xb") as output:
            subprocess.run(["gh", "api", "--method", "GET", "repos/" + REPOSITORY + "/" + endpoint],
                           stdout=output, check=True)
    artifact = json.loads((work / "artifact.json").read_bytes())
    require(artifact["id"] == 16393227722 and artifact["size_in_bytes"] == 3947584
            and artifact["digest"] == "sha256:0afdff934f1a320565acfa80560b4874d37f77238045722592c7fe30f5eab1cf",
            "The pinned relay artifact metadata changed")
    archive = work / "relay.zip"
    with archive.open("xb") as output:
        subprocess.run(["gh", "api", "--method", "GET", "--allow-escape-sequences",
                        "repos/" + REPOSITORY + "/actions/artifacts/16393227722/zip"],
                       stdout=output, check=True)
    raw = work / "raw"
    subprocess.run([sys.executable, str(PACKET / "receive_relay_f15f.py"),
                    "--zip", str(archive), "--out", str(raw),
                    "--run", str(work / "run.json"), "--job", str(work / "job.json"),
                    "--artifact", str(work / "artifact.json"),
                    "--workflow", str(PACKET / "relay/qualified-workflow.yml")], check=True)
    decoded = work / "decoded"
    subprocess.run([sys.executable, str(PACKET / "receive_hosted_evidence_f15f.py"),
                    "decode", "--log", str(raw / "original-job-149048595514.log"),
                    "--out", str(decoded)], check=True)
    for source, target in [(decoded / "packet.json.gz", PACKET / "packet.json.gz"),
                           (archive, PACKET / "relay/relay.zip")]:
        expected = EVIDENCE[target.relative_to(ROOT).as_posix()]
        require(fingerprint(source.read_bytes()) ==
                dict(zip(["bytes", "sha256", "git_blob_sha1"], expected)),
                "Recovered binary differs from independently accepted bytes")
        target.parent.mkdir(parents=True, exist_ok=True)
        if target.exists():
            require(not target.is_symlink() and target.read_bytes() == source.read_bytes(),
                    "Existing accepted binary differs")
        else:
            shutil.copyfile(source, target)
    # This is the independently reviewed deterministic metadata helper.
    # It checks all31 source/control bindings and32 reviews before changing only
    # five local metadata files. Exact approved hashes are checked again below.
    subprocess.run([sys.executable, str(DOCS / "integrate_metadata.py"), "--apply"],
                   cwd=ROOT, check=True)
    applied_review = PACKET / "metadata-review.json"
    applied_fingerprint = {"bytes": 2805,
        "sha256": "8c49a63ceb4753bae6de62a88e3124fb8b23cf1c87d6b27a2d8caef801eddf07",
        "git_blob_sha1": "bd6dc3241cc48c1491ec99bb5940a76df5864c0e"}
    require(applied_review.is_file() and not applied_review.is_symlink()
            and fingerprint(applied_review.read_bytes()) == applied_fingerprint,
            "Native metadata application receipt differs from independent reconstruction")
    print("HOMOTOPY_F15F_APPLIED_METADATA_REVIEW " +
          json.dumps(applied_fingerprint, sort_keys=True))
    output = ROOT / ".homotopy-approved-objects"
    output.mkdir(exist_ok=False)
    for name, expected in EVIDENCE.items():
        source = ROOT / name
        require(source.is_file() and not source.is_symlink(), "Missing or linked approved object")
        data = source.read_bytes()
        require(fingerprint(data) == dict(zip(["bytes", "sha256", "git_blob_sha1"], expected)),
                "Regenerated object differs from frozen review: " + name)
        target = output / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    print("HOMOTOPY_F15F_PREPARED_EXACT_OBJECTS " +
          json.dumps({name: dict(zip(["bytes", "sha256", "git_blob_sha1"], expected))
                      for name, expected in EVIDENCE.items()}, sort_keys=True))


if __name__ == "__main__":
    main()
