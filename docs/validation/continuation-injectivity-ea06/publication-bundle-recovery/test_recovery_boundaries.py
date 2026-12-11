#!/usr/bin/env python3
"""Bounded tests of recovery transport and Git failure handling; no live push."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch
import zipfile


def need(value, message):
    if not value:
        raise AssertionError(message)


def refused(call):
    try:
        call()
    except (ValueError, RuntimeError):
        return
    raise AssertionError("Expected rejection")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--helper", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    source = args.helper.read_bytes()
    archive = args.archive.read_bytes()
    spec = importlib.util.spec_from_file_location("recovery_helper", args.helper)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    need(len(archive) == m.ZIP_BYTES and m.sha(archive) == m.ZIP_SHA,
         "Actual recovery ZIP identity differs")
    checks = []
    with tempfile.TemporaryDirectory(prefix="ea06-recovery-check-") as temp:
        base = Path(temp)
        parsed = base / "parsed"
        parsed.mkdir()
        raw = m.unpack(args.archive, parsed)
        bundle = m.review_artifact(raw)
        inventory = m.parse((parsed / "artifact-member-inventory.json").read_bytes())
        need(len(inventory) == 23 and set(inventory) == m.ZIP_MEMBERS,
             "Actual closed inventory differs")
        checks.append("Actual authenticated ZIP: all 23 regular members and exact candidate/bundle/failure pins")
        gzip = m.gzip.open(raw / "ea06-evidence/publication/verification-v6-report.json.gz", "rb")
        with gzip:
            report = gzip.read(m.REPORT_BYTES + 1)
        need(len(report) == m.REPORT_BYTES and m.sha(report) == m.REPORT_SHA,
             "Actual complete original report differs")
        need(m.sha((raw / "ea06-evidence/publication/streamed-member-index.json").read_bytes()) == m.INDEX_SHA,
             "Actual original index differs")
        checks.append("Actual complete decompressed report and full index match original accepted hashes")
        original = bundle.read_bytes()
        bundle.write_bytes(original[:-1] + bytes([original[-1] ^ 1]))
        refused(lambda: m.review_artifact(raw))
        bundle.write_bytes(original)
        checks.append("Changed bundle byte rejected before import")
        bad = base / "bad.zip"
        with zipfile.ZipFile(bad, "w") as z:
            for name in sorted(m.ZIP_MEMBERS):
                z.writestr("../escape" if name == "ea06-publication-candidate.json" else name, b"")
        bad_out = base / "bad-out"
        bad_out.mkdir()
        refused(lambda: m.unpack(bad, bad_out))
        checks.append("Escaping ZIP member rejected by exact inventory before extraction")
        refused(lambda: m.parse(b'{"same":1,"same":2}'))
        refused(lambda: m.git(base, "show", "HEAD", hydrate=True))
        checks.append("Duplicate JSON keys and hydration on a read operation rejected")
        secret = ("https://user:secret@example.invalid/path?credential=secret\n"
                  "Authorization: Bearer private-value\nghp_SYNTHETICTOKEN\ngithub_pat_SYNTHETIC_TOKEN\n")
        diagnostic = m.diagnostic((secret + "x" * 70000).encode())
        need(diagnostic["truncated"] and len(diagnostic["text"]) <= 65536
             and all(s not in diagnostic["text"] for s in ["user:secret", "private-value", "SYNTHETIC", "credential="]),
             "Diagnostic is not bounded and sanitized")
        checks.append("Bounded diagnostics redact credentials, authorization, token forms and signed URL queries")

        def run(*command, cwd=None):
            return subprocess.check_output(command, cwd=cwd, stderr=subprocess.PIPE)

        original_run = subprocess.run
        src, remote, dest = base / "src", base / "remote.git", base / "dest"
        run("git", "init", "-q", str(src))
        run("git", "-C", str(src), "config", "user.name", "Offline fixture")
        run("git", "-C", str(src), "config", "user.email", "fixture@example.invalid")
        (src / "payload.txt").write_text("base\n" * 1000)
        run("git", "-C", str(src), "add", "payload.txt")
        run("git", "-C", str(src), "commit", "-qm", "parent")
        parent = run("git", "-C", str(src), "rev-parse", "HEAD").decode().strip()
        run("git", "clone", "--bare", "-q", str(src), str(remote))
        run("git", "clone", "-q", str(remote), str(dest))
        (src / "payload.txt").write_text("base\n" * 999 + "candidate\n")
        run("git", "-C", str(src), "commit", "-qam", "candidate")
        candidate = run("git", "-C", str(src), "rev-parse", "HEAD").decode().strip()
        fixture_bundle = base / "fixture.bundle"
        run("git", "-C", str(src), "bundle", "create", str(fixture_bundle), parent + "..HEAD")
        (remote / "hooks/pre-receive").write_text("#!/bin/sh\nprintf 'fixture rejection\\n' >&2\nexit 1\n")
        (remote / "hooks/pre-receive").chmod(0o755)
        environments = []

        def observed(*args, **kwargs):
            environments.append(dict(kwargs["env"]))
            return original_run(*args, **kwargs)

        events = []
        with patch.dict(os.environ, {"GIT_NO_LAZY_FETCH": "1", "GITHUB_TOKEN": "fixture-only"}), \
                patch.object(m.subprocess, "run", side_effect=observed):
            m.git(dest, "bundle", "verify", str(fixture_bundle), events=events)
            m.git(dest, "bundle", "unbundle", str(fixture_bundle), hydrate=True, events=events)
            need(m.git(dest, "show", candidate + ":payload.txt") == (src / "payload.txt").read_bytes(),
                 "Imported actual Git candidate bytes differ")
            refused(lambda: m.git(dest, "push", "--porcelain", "--recurse-submodules=no", "origin",
                                   candidate + ":refs/heads/fixture-only", hydrate=True, events=events))
        need([e.get("GIT_NO_LAZY_FETCH") for e in environments] == ["1", None, "1", None]
             and all("GITHUB_TOKEN" not in e and e["GIT_NO_REPLACE_OBJECTS"] == "1" for e in environments),
             "Hydration or credential environment differs")
        need(events[-1]["returncode"] != 0 and "fixture rejection" in events[-1]["stderr"]["text"]
             and run("git", "-C", str(dest), "rev-parse", "HEAD").decode().strip() == parent,
             "Real rejected ordinary push was not preserved as failure")
        checks.append("Real offline thin-bundle import preserves bytes/HEAD; strict reads keep no-lazy, import/push unset it")
        checks.append("Real local ordinary push rejected by fixture hook remains failure with bounded actual cause")
        run("git", "-C", str(dest), "remote", "set-url", "origin", "https://github.com/" + m.REPOSITORY)
        m.valid_origin(dest)
        run("git", "-C", str(dest), "remote", "set-url", "--push", "origin", "https://github.com/other/repository")
        refused(lambda: m.valid_origin(dest))
        checks.append("Expanded unauthorized write URL rejected independently of permitted fetch URL")
    need(args.helper.read_bytes() == source and args.archive.read_bytes() == archive,
         "Actual source or source archive changed during checks")
    value = {"schema": "ea06-bundle-recovery-focused-checks/v1", "result": "passed",
             "helper_sha256": m.sha(source), "source_zip_sha256": m.ZIP_SHA,
             "source_zip_bytes": m.ZIP_BYTES, "test_source_sha256": m.sha(Path(__file__).read_bytes()),
             "checks": checks, "check_count": len(checks),
             "external_network_calls": 0, "actual_repository_pushes": 0,
             "lean_or_builder_or_verifier_execution": False,
             "complete_actual_candidate_git_reconciliation": False,
             "scope": "Actual archived bytes plus focused offline transport/Git boundaries; no mathematical or publication acceptance."}
    with args.report.open("xb") as stream:
        stream.write(m.encoded(value))
    print(json.dumps({"result": value["result"], "checks": len(checks),
                      "report_sha256": m.sha(args.report.read_bytes())}))


if __name__ == "__main__":
    main()
