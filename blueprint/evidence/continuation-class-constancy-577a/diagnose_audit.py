#!/usr/bin/env python3
"""Diagnostics only: exact run-9 console, unchanged checker, no Lean or acceptance.

Every complete PUBLIC type is measured. Byte-identical complete rows explicitly
reuse the same isolated parser result. The full original provider ZIP is retained.
"""
from __future__ import annotations
import gc
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import resource
import stat
import subprocess
import sys
import time
import zipfile
from collections import Counter

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-class-local-constancy-20261209-577a"
WORKFLOW = ".github/workflows/continuation-class-constancy-577a.yml"
SOURCE = "e2d34d49e85ba37795b5ff025d9334c5fdcfef61"
BASE = "73f4a0321fc887a325089afa3ddfaa8488099619"
RUN, ATTEMPT, JOB = 48226490366, 1, 148042501084
ARTIFACT = 16249350786
ARTIFACT_NAME = "continuation-class-console-577a-48226490366-1"
ZIP_BYTES = 12309200
ZIP_SHA256 = "5d449732522920ae1e9b9a67d49886ffac33aae8498dac445bc4a0b331076a5c"
LOG_NAME, SUMMARY_NAME = "hosted-console-577a.log", "hosted-console-577a.json"
LOG_BYTES = 659974093
LOG_SHA256 = "b16cf06a96a531aecf4e5070fac4eba00bf7192cb727fa5bec0618b7b68ef7e7"
SUMMARY_BYTES = 1047
SUMMARY_SHA256 = "af3136d32739cda9107585b15e6b490573a5abb4f84a8c050923e447ebf14a42"
CHECKER = Path("blueprint/evidence/continuation-class-constancy-577a/review_evidence.py")
CHECKER_SHA256 = "505d8398be3224bc313e3ab52151820597aaf468e02953da233467f7f9c96e50"
OUTPUT = Path(".audit-diagnostic-577a")
REPORT = OUTPUT / "diagnostic.json"
PREFIX = b"CONTINUATION_CLASS_CONSTANCY_"
CHILD_SECONDS, CHILD_MEMORY = 120, 5 * 1024**3
COMMAND = ["python3", "tools/lean/ci.py", "build", "--plan", ".lean-ci/plan.json",
           "--fresh", "--jobs", "1", "--memory-mib", "10000"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def stream_hash(stream):
    digest, size = hashlib.sha256(), 0
    while block := stream.read(1024 * 1024):
        digest.update(block)
        size += len(block)
    return size, digest.hexdigest()


def checker_module():
    require(sha(CHECKER.read_bytes()) == CHECKER_SHA256, "Unchanged checker identity mismatch")
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("diagnostic_checker_505d", CHECKER)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def api(path):
    return json.loads(subprocess.check_output(
        ["gh", "api", "--method", "GET", "repos/" + REPOSITORY + "/" + path]))


def checked_authority():
    run = api(f"actions/runs/{RUN}/attempts/{ATTEMPT}")
    job = api(f"actions/jobs/{JOB}")
    artifact = api(f"actions/artifacts/{ARTIFACT}")
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["head_sha"] == SOURCE and run["head_branch"] == BRANCH
            and run["event"] == "push" and run["path"] == WORKFLOW
            and run["repository"]["full_name"] == REPOSITORY
            and run["head_repository"]["full_name"] == REPOSITORY,
            "Original failed run authority mismatch")
    require(job["id"] == JOB and job["run_id"] == RUN
            and job["run_attempt"] == ATTEMPT and job["head_sha"] == SOURCE
            and job["name"] == "scoped-proof-check" and job["status"] == "completed"
            and job["conclusion"] == "failure", "Original job authority mismatch")
    steps = {step["number"]: step for step in job["steps"]}
    for number, name, conclusion in (
        (10, "Incremental dependencies and fresh owned-root checks", "success"),
        (11, "Package complete bounded owned compiler evidence", "failure"),
        (13, "Preserve the complete outer build console separately", "success"),
    ):
        step = steps[number]
        require(step["name"] == name and step["status"] == "completed"
                and step["conclusion"] == conclusion, "Original step authority mismatch")
    origin = artifact["workflow_run"]
    require(artifact["id"] == ARTIFACT and artifact["name"] == ARTIFACT_NAME
            and artifact["size_in_bytes"] == ZIP_BYTES and artifact["expired"] is False
            and artifact["digest"] == "sha256:" + ZIP_SHA256
            and origin["id"] == RUN and origin["head_sha"] == SOURCE
            and origin["head_branch"] == BRANCH
            and origin["repository_id"] == run["repository"]["id"]
            and origin["head_repository_id"] == run["head_repository"]["id"],
            "Original console artifact authority mismatch")
    for name, value in (("official-run.json", run), ("official-job.json", job),
                        ("official-artifact.json", artifact)):
        write_json(OUTPUT / name, value)
    return {"run": RUN, "attempt": ATTEMPT, "job": JOB, "source": SOURCE,
            "artifact": ARTIFACT, "artifact_name": ARTIFACT_NAME,
            "artifact_bytes": ZIP_BYTES, "artifact_sha256": ZIP_SHA256}


def checked_archive(archive):
    with archive.open("wb") as target:
        subprocess.run(["gh", "api", "--method", "GET",
                        f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}/zip"],
                       stdout=target, check=True)
    with archive.open("rb") as stream:
        require(stream_hash(stream) == (ZIP_BYTES, ZIP_SHA256), "Original ZIP bytes mismatch")
    with zipfile.ZipFile(archive) as packet:
        infos = packet.infolist()
        require(len(infos) == 2 and {info.filename for info in infos} == {LOG_NAME, SUMMARY_NAME},
                "Original ZIP must contain exactly the two console members")
        for info in infos:
            mode = info.external_attr >> 16
            require(not info.is_dir() and not (info.flag_bits & 1)
                    and stat.S_IFMT(mode) in (0, stat.S_IFREG), "Nonregular/encrypted ZIP member")
        require(packet.getinfo(LOG_NAME).file_size == LOG_BYTES
                and packet.getinfo(SUMMARY_NAME).file_size == SUMMARY_BYTES,
                "Console member lengths mismatch")
        summary_bytes = packet.read(SUMMARY_NAME)
        require(sha(summary_bytes) == SUMMARY_SHA256, "Exact original console summary mismatch")
        summary = json.loads(summary_bytes)
        producer = {
            "CHECKED_BASE_SHA": BASE, "GITHUB_EVENT_NAME": "push",
            "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_REPOSITORY": REPOSITORY,
            "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_RUN_ID": str(RUN),
            "GITHUB_SHA": SOURCE, "GITHUB_WORKFLOW_SHA": SOURCE,
            "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
        }
        require(summary["schema"] == "continuation-class-constancy-console-577a/v1"
                and summary["producer"] == producer and summary["command"] == COMMAND
                and summary["exit_code"] == 0 and summary["path"] == ".lean-ci/" + LOG_NAME
                and summary["bytes"] == LOG_BYTES and summary["sha256"] == LOG_SHA256,
                "Console summary command/source mismatch")
        with packet.open(LOG_NAME) as stream:
            require(stream_hash(stream) == (LOG_BYTES, LOG_SHA256),
                    "Complete raw console bytes mismatch")
    return {"log_bytes": LOG_BYTES, "log_sha256": LOG_SHA256,
            "summary_bytes": SUMMARY_BYTES, "summary_sha256": SUMMARY_SHA256}


def child(row_path, report_path):
    resource.setrlimit(resource.RLIMIT_AS, (CHILD_MEMORY, CHILD_MEMORY))
    sys.setrecursionlimit(20000)
    checker = checker_module()
    row_bytes = row_path.read_bytes()
    row_sha, row = sha(row_bytes), checker.js(row_bytes)
    del row_bytes
    printed, raw = row.pop("type"), row.pop("raw_type")
    require(isinstance(printed, str) and isinstance(raw, str), "PUBLIC types must be strings")
    report = {"name": row["name"], "module": row["module"], "kind": row["kind"],
              "level_parameters": row["level_parameters"],
              "type_fingerprint_decimal": str(row["type_fingerprint"]),
              "row_sha256": row_sha, "printed_type_bytes": len(printed.encode()),
              "printed_type_sha256": sha(printed.encode()), "printed_type_chars": len(printed),
              "printed_type_lines": printed.count("\n") + 1,
              "raw_type_bytes": len(raw.encode()), "raw_type_sha256": sha(raw.encode()),
              "raw_type_chars": len(raw), "raw_type_lines": raw.count("\n") + 1,
              "recursion_limit": sys.getrecursionlimit(), "address_space_limit": CHILD_MEMORY,
              "parser": {"status": "not_started"}}
    del printed, row
    gc.collect()
    patterns = [value for value in checker.closed_expression.__code__.co_consts
                if isinstance(value, str) and value.startswith(r"\s+|")]
    require(len(patterns) == 1, "Cannot identify exact unchanged token expression")
    token_re = re.compile(patterns[0])
    count, end, whitespace, contiguous = 0, 0, 0, True
    for match in token_re.finditer(raw):
        contiguous = contiguous and match.start() == end
        end = match.end()
        if match.group().isspace():
            whitespace += end - match.start()
        else:
            count += 1
    report.update({"nonwhitespace_tokens": count, "whitespace_chars": whitespace,
                   "tokens_cover_complete_raw_type": contiguous and end == len(raw),
                   "unchanged_token_bound_is_strictly_below": 2000000,
                   "within_unchanged_token_bound": count < 2000000})
    write_json(report_path, report)
    started = time.monotonic()
    try:
        result = checker.closed_expression(raw)
        report["parser"] = {"status": "returned", "result": result}
    except Exception as error:
        report["parser"] = {"status": "exception", "exception": type(error).__name__,
                            "message": str(error)}
    report["parser"]["elapsed_seconds"] = time.monotonic() - started
    report["maximum_resident_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    write_json(report_path, report)


def counts(selected):
    required = [row for row in selected if row["required_public"]]
    kinds = Counter(row["kind"] for row in required)
    return {"declarations": len(selected), "private": sum(row["private"] for row in selected),
            "exported": sum(row["exported"] for row in selected), "required_public": len(required),
            "required_theorems": kinds["theorem"], "required_definitions": kinds["definition"],
            "required_inductives": kinds["inductive"],
            "distinct_axioms": sorted(set().union(*(set(row["axioms"]) for row in selected)))}


def inventory(rows, public, checker):
    errors = []
    declarations = {row["name"]: row for row in rows["AXIOMS"]}
    origins = {row["module"]: row for row in rows["ORIGIN"]}
    heads = {row["name"]: row for row in public if "name" in row}
    if (len(declarations) != len(rows["AXIOMS"]) or len(public) != 23 or len(heads) != 23
            or set(heads) != set(checker.HEADS) or len(rows["ORIGIN"]) != 9
            or set(origins) != set(checker.ORIGINS) or len(rows["TOTAL"]) != 1):
        errors.append("Incomplete/duplicate public or actual-origin inventory")
    for name, row in declarations.items():
        if (row["module"] not in checker.ORIGINS or row["kind"] not in
                {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
                or not all(type(row[k]) is bool for k in ("private", "exported", "required_public"))
                or row["required_public"] != (name in checker.HEADS)
                or len(row["axioms"]) != len(set(row["axioms"]))
                or not set(row["axioms"]) <= checker.AXIOMS):
            errors.append("Invalid declaration/Std3 row: " + name)
    for name, expected in checker.HEADS.items():
        p, d = heads.get(name), declarations.get(name)
        if (p is None or d is None
                or any(p[k] != d[k] or p[k] != expected[k] for k in ("module", "kind"))
                or d["private"] is not False or d["exported"] is not True
                or p["type_fingerprint_decimal"] != str(d["type_fingerprint"])
                or len(p["level_parameters"]) != len(set(p["level_parameters"]))):
            errors.append("Required public metadata mismatch: " + name)

    def agrees(row, computed):
        return (all(row.get(key) == value for key, value in computed.items()
                    if key != "distinct_axioms")
                and len(row.get("distinct_axioms", [])) == len(computed["distinct_axioms"])
                and set(row.get("distinct_axioms", [])) == set(computed["distinct_axioms"]))

    computed_origins = {}
    for module in checker.ORIGINS:
        value = counts([row for row in declarations.values() if row["module"] == module])
        computed_origins[module] = value
        if not value["declarations"] or not agrees(origins.get(module, {}), value):
            errors.append("Independent origin-count mismatch: " + module)
    total = counts(list(declarations.values()))
    reported = rows["TOTAL"][0] if len(rows["TOTAL"]) == 1 else {}
    if (not agrees(reported, total) or reported.get("modules") != 9
            or len(reported.get("allowed_axioms", [])) != 3
            or set(reported.get("allowed_axioms", [])) != checker.AXIOMS
            or set(total["distinct_axioms"]) != checker.AXIOMS
            or (total["required_public"], total["required_theorems"], total["required_definitions"]) != (23, 19, 4)):
        errors.append("Independent total/Std3 mismatch")
    return {"errors": errors, "origins": computed_origins, "totals": total}


def scan(archive, checker, report):
    cache, public, rows = {}, [], {kind: [] for kind in ("AXIOMS", "ORIGIN", "TOTAL")}
    mode = "unidentified"
    report["passes"], report["commands"], report["scan_errors"] = [], [], []
    with zipfile.ZipFile(archive) as packet, packet.open(LOG_NAME) as stream:
        for line_number, line in enumerate(stream, 1):
            prefix = line[:4096]
            if prefix.startswith(b"+ "):
                if prefix.startswith(b"+ lake --no-ansi --wfail build "):
                    mode = "incremental"
                elif prefix.startswith(b"+ lake env ") and b" _strict " in prefix:
                    mode = "fresh"
                report["commands"].append({"line": line_number, "mode": mode,
                                            "prefix": prefix.decode("utf-8", errors="replace").rstrip()})
            at = prefix.find(PREFIX)
            if at < 0:
                continue
            marker_end = line.find(b" ", at + len(PREFIX), at + len(PREFIX) + 16)
            kind = line[at + len(PREFIX):marker_end].decode()
            if marker_end < 0 or kind not in ("PUBLIC", "AXIOMS", "ORIGIN", "TOTAL"):
                report["scan_errors"].append({"line": line_number, "error": "Unknown audit marker"})
                continue
            payload = line[marker_end + 1:]
            if kind == "PUBLIC":
                key = sha(payload)
                if key in cache:
                    measured = dict(cache[key], reused_identical_complete_row=True)
                    del line, payload
                else:
                    number = len(cache) + 1
                    row_path, result_path = OUTPUT / f"row-{number}.json", OUTPUT / f"type-{number}.json"
                    row_path.write_bytes(payload)
                    del line, payload
                    gc.collect()
                    started = time.monotonic()
                    try:
                        process = subprocess.run([sys.executable, __file__, "--row", str(row_path),
                                                  str(result_path)], timeout=CHILD_SECONDS,
                                                 stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
                        outcome = {"returncode": process.returncode,
                                   "stderr": process.stderr.decode("utf-8", errors="replace")}
                    except subprocess.TimeoutExpired:
                        outcome = {"timeout_seconds": CHILD_SECONDS}
                    measured = json.loads(result_path.read_bytes()) if result_path.exists() else {
                        "row_sha256": key, "parser": {"status": "measurements_unavailable"}}
                    require(measured["row_sha256"] == key, "Child row identity mismatch")
                    measured["child_process"] = dict(outcome, elapsed_seconds=time.monotonic() - started)
                    if "timeout_seconds" in outcome or outcome.get("returncode") != 0:
                        measured["parser"]["status"] = "child_resource_or_process_failure"
                    cache[key] = measured
                    row_path.unlink()
                    print("TYPE_DIAGNOSTIC " + json.dumps(
                        {k: measured.get(k) for k in ("name", "raw_type_bytes", "nonwhitespace_tokens", "parser")},
                        sort_keys=True), flush=True)
                public.append(dict(measured, console_line=line_number))
            else:
                rows[kind].append(checker.js(payload))
                del line, payload
                if kind == "TOTAL":
                    report["passes"].append({"mode": mode, "ending_line": line_number,
                        "public": public, "inventory": inventory(rows, public, checker)})
                    public, rows = [], {kind: [] for kind in ("AXIOMS", "ORIGIN", "TOTAL")}
                    write_json(REPORT, report)
    if public or any(rows.values()):
        report["scan_errors"].append({"error": "Incomplete final audit pass"})
    report["distinct_complete_public_rows_parsed"] = len(cache)
    report["observed_complete_audit_passes"] = len(report["passes"])
    report["expected_console_audit_passes"] = 2
    if len(report["passes"]) != 2:
        report["scan_errors"].append({"error": "Expected incremental and fresh complete audit passes"})


def main():
    if len(sys.argv) == 4 and sys.argv[1] == "--row":
        child(Path(sys.argv[2]), Path(sys.argv[3]))
        return
    require(len(sys.argv) == 1, "This diagnostic accepts no source/run overrides")
    OUTPUT.mkdir(exist_ok=True)
    report = {"schema": "continuation-class-audit-diagnostic-577a/v1",
              "purpose": "diagnostic_only_no_acceptance",
              "checker_sha256": CHECKER_SHA256,
              "no_lean_execution": True, "no_producer_code_execution": True,
              "full_original_zip_preserved": False,
              "parser_resource_limits": {"seconds_per_distinct_row": CHILD_SECONDS,
                                          "address_space_bytes": CHILD_MEMORY}}
    try:
        checker = checker_module()
        report["authority"] = checked_authority()
        archive = OUTPUT / "original-console-artifact.zip"
        report["verified_complete_console"] = checked_archive(archive)
        report["full_original_zip_preserved"] = True
        scan(archive, checker, report)
        report["status"] = "diagnostic_completed"
        write_json(REPORT, report)
        print("AUDIT_DIAGNOSTIC_577A " + json.dumps(
            {"purpose": report["purpose"], "passes": report["observed_complete_audit_passes"],
             "distinct_rows": report["distinct_complete_public_rows_parsed"],
             "report": str(REPORT)}, sort_keys=True), flush=True)
    except Exception as error:
        report.update({"status": "diagnostic_failed", "error_type": type(error).__name__,
                       "error": str(error)})
        write_json(REPORT, report)
        raise


if __name__ == "__main__":
    main()
