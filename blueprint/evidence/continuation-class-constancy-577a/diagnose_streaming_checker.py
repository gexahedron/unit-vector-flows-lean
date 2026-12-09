#!/usr/bin/env python3
"""Runtime validation of an isolated candidate checker; no proof acceptance.

The exact original run-9 console is fully checked. Every complete PUBLIC type is
measured and parsed; byte-identical rows explicitly reuse the same isolated
result. Independent fixtures cover valid syntax, closure, malformed inputs and
scope leaks. The original checker remains unchanged in its installed path.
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
CHECKER = Path("blueprint/evidence/continuation-class-constancy-577a/review_evidence_streaming_candidate.py")
CHECKER_SHA256 = "949f549d99c05cecabbcf91a498c878f396328cd84b68172c2f8565f1a925495"
CHECKER_GIT_BLOB = "7c95ff2976eda96abda4971742a082c05333ca21"
OUTPUT = Path(".audit-streaming-diagnostic-577a")
REPORT = OUTPUT / "diagnostic.json"
PREFIX = b"CONTINUATION_CLASS_CONSTANCY_"
CHILD_SECONDS, CHILD_MEMORY = 600, 5 * 1024**3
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
    require(sha(CHECKER.read_bytes()) == CHECKER_SHA256, "Isolated candidate checker identity mismatch")
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("diagnostic_streaming_checker_577a", CHECKER)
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
    example_re = re.compile(r"Lean\.Expr\.const\s+`(?:«[^»]*»|[^\s()\[\]{},]+)\s+\[\s*Lean\.Level\.param\s+`(?:«[^»]*»|[^\s()\[\]{},]+)\s*\]")
    report["literal_spans_from_complete_raw_type"] = []
    for match in example_re.finditer(raw):
        if len(match.group()) <= 512:
            report["literal_spans_from_complete_raw_type"].append(
                {"start_character": match.start(), "end_character": match.end(), "text": match.group()})
        if len(report["literal_spans_from_complete_raw_type"]) == 2:
            break
    del printed, row
    gc.collect()
    patterns = [value for value in checker.closed_expression.__code__.co_consts
                if isinstance(value, str) and value.startswith(r"\s+|")]
    require(len(patterns) == 1, "Cannot identify exact candidate token expression")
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
                   "candidate_token_bound_is_strictly_below": 64000000,
                   "within_candidate_token_bound": count < 64000000,
                   "legacy_token_bound_is_strictly_below": 2000000})
    write_json(report_path, report)
    started = time.monotonic()
    try:
        result = checker.closed_expression(raw)
        require(result["sha256"] == report["raw_type_sha256"]
                and result["raw_bytes"] == report["raw_type_bytes"]
                and result["tokens"] == count and contiguous and end == len(raw),
                "Candidate result differs from independent complete-input measurements")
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
    declaration_bytes = json.dumps(sorted(rows["AXIOMS"], key=lambda row: row["name"]),
                                   sort_keys=True, separators=(",", ":")).encode()
    return {"errors": errors, "origins": computed_origins, "totals": total,
            "complete_declaration_inventory_sha256": sha(declaration_bytes)}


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


FIXTURES = json.loads(r'''[{"id":"closed_sort","raw":"Lean.Expr.sort Lean.Level.zero","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"single_bare_universe","raw":"Lean.Expr.const `Foo [Lean.Level.param `u]","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"several_bare_universes","raw":"Lean.Expr.const `Foo [Lean.Level.param `u, Lean.Level.succ Lean.Level.zero, Lean.Level.max Lean.Level.zero (Lean.Level.param `v)]","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"nested_universe_imax","raw":"Lean.Expr.const `Foo [Lean.Level.imax (Lean.Level.param `u) (Lean.Level.succ Lean.Level.zero)]","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"constructed_name","raw":"Lean.Expr.const (Lean.Name.mkNum (Lean.Name.mkStr Lean.Name.anonymous \"x\") 3) []","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"escaped_name","raw":"Lean.Expr.const `«name with space» []","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"closed_forall","raw":"Lean.Expr.forallE `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 0) Lean.BinderInfo.default","should_return":true,"expected":{"nodes":3,"maximum_binder_depth":1}},{"id":"nested_bound_variable","raw":"Lean.Expr.lam `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.lam `y (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 1) Lean.BinderInfo.implicit) Lean.BinderInfo.instImplicit","should_return":true,"expected":{"nodes":5,"maximum_binder_depth":2}},{"id":"closed_let","raw":"Lean.Expr.letE `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 0) false","should_return":true,"expected":{"nodes":4,"maximum_binder_depth":1}},{"id":"projection","raw":"Lean.Expr.proj `Prod 0 (Lean.Expr.const `p [])","should_return":true,"expected":{"nodes":2,"maximum_binder_depth":0}},{"id":"natural_literal","raw":"Lean.Expr.lit (Lean.Literal.natVal 17)","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"string_literal","raw":"Lean.Expr.lit (Lean.Literal.strVal \"a\\\\b\\\"c\")","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"opaque_metadata","raw":"Lean.Expr.mdata (Opaque [(\"note\", \"Lean.Expr.fvar\")]) (Lean.Expr.sort Lean.Level.zero)","should_return":true,"expected":{"nodes":2,"maximum_binder_depth":0}},{"id":"quoted_forbidden_name","raw":"Lean.Expr.const `Lean.Expr.mvar []","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"strict_implicit_binder","raw":"Lean.Expr.forallE `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 0) Lean.BinderInfo.strictImplicit","should_return":true,"expected":{"nodes":3,"maximum_binder_depth":1}},{"id":"empty","raw":"","should_return":false},{"id":"loose_top_variable","raw":"Lean.Expr.bvar 0","should_return":false},{"id":"self_reference_domain","raw":"Lean.Expr.forallE `x (Lean.Expr.bvar 0) (Lean.Expr.bvar 0) Lean.BinderInfo.default","should_return":false},{"id":"out_of_scope_body","raw":"Lean.Expr.lam `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 1) Lean.BinderInfo.default","should_return":false},{"id":"sibling_scope_leak","raw":"Lean.Expr.app (Lean.Expr.lam `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 0) Lean.BinderInfo.default) (Lean.Expr.bvar 0)","should_return":false},{"id":"let_value_scope_leak","raw":"Lean.Expr.letE `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 0) (Lean.Expr.bvar 0) false","should_return":false},{"id":"expression_metavariable","raw":"Lean.Expr.mvar `m","should_return":false},{"id":"free_variable","raw":"Lean.Expr.fvar `f","should_return":false},{"id":"universe_metavariable","raw":"Lean.Expr.sort (Lean.Level.mvar `u)","should_return":false},{"id":"metadata_hidden_metavariable","raw":"Lean.Expr.mdata (Opaque [Lean.Expr.mvar]) (Lean.Expr.sort Lean.Level.zero)","should_return":false},{"id":"metadata_hidden_free_variable","raw":"Lean.Expr.mdata (Opaque [Lean.Expr.fvar]) (Lean.Expr.sort Lean.Level.zero)","should_return":false},{"id":"metadata_hidden_level_metavariable","raw":"Lean.Expr.mdata (Opaque [Lean.Level.mvar]) (Lean.Expr.sort Lean.Level.zero)","should_return":false},{"id":"unknown_expression_constructor","raw":"Lean.Expr.unknown Lean.Level.zero","should_return":false},{"id":"unknown_level_constructor","raw":"Lean.Expr.sort Lean.Level.omega","should_return":false},{"id":"missing_application_child","raw":"Lean.Expr.app (Lean.Expr.sort Lean.Level.zero)","should_return":false},{"id":"extra_expression","raw":"Lean.Expr.sort Lean.Level.zero (Lean.Expr.sort Lean.Level.zero)","should_return":false},{"id":"truncated_parenthesis","raw":"Lean.Expr.app (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.sort Lean.Level.zero","should_return":false},{"id":"mismatched_brackets","raw":"Lean.Expr.const `Foo [Lean.Level.zero)","should_return":false},{"id":"unbalanced_metadata","raw":"Lean.Expr.mdata (Opaque [0) (Lean.Expr.sort Lean.Level.zero)","should_return":false},{"id":"wrong_binder_info","raw":"Lean.Expr.lam `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 0) Lean.BinderInfo.unknown","should_return":false},{"id":"wrong_let_flag","raw":"Lean.Expr.letE `x (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.sort Lean.Level.zero) (Lean.Expr.bvar 0) maybe","should_return":false},{"id":"negative_bvar","raw":"Lean.Expr.bvar -1","should_return":false},{"id":"negative_name_number","raw":"Lean.Expr.const (Lean.Name.mkNum Lean.Name.anonymous -1) []","should_return":false},{"id":"bad_name_component","raw":"Lean.Expr.const (Lean.Name.mkStr Lean.Name.anonymous 1) []","should_return":false},{"id":"negative_literal","raw":"Lean.Expr.lit (Lean.Literal.natVal -1)","should_return":false},{"id":"unterminated_string","raw":"Lean.Expr.lit (Lean.Literal.strVal \"unterminated)","should_return":false},{"id":"missing_universe_comma","raw":"Lean.Expr.const `Foo [Lean.Level.zero Lean.Level.zero]","should_return":false},{"id":"repeated_universe_comma","raw":"Lean.Expr.const `Foo [Lean.Level.zero,, Lean.Level.zero]","should_return":false},{"id":"trailing_universe_comma","raw":"Lean.Expr.const `Foo [Lean.Level.zero,]","should_return":false},{"id":"missing_level_argument","raw":"Lean.Expr.const `Foo [Lean.Level.succ]","should_return":false},{"id":"surplus_level_argument","raw":"Lean.Expr.const `Foo [Lean.Level.succ Lean.Level.zero Lean.Level.zero]","should_return":false},{"id":"escaped_name_containing_comma","raw":"Lean.Expr.const `«name, with comma» []","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}},{"id":"prefixed_escaped_name","raw":"Lean.Expr.const `Prefix.«name, with comma» []","should_return":true,"expected":{"nodes":1,"maximum_binder_depth":0}}]''')


def fixture_suite(checker):
    suite = list(FIXTURES)
    depth = 2500
    prefix = "Lean.Expr.lam `x (Lean.Expr.sort Lean.Level.zero) ("
    suffix = ") Lean.BinderInfo.default"
    for valid in (True, False):
        body = "Lean.Expr.bvar " + str(depth - 1 if valid else depth)
        suite.append({"id": "deep_binder_closed" if valid else "deep_binder_loose",
                      "raw": prefix * depth + body + suffix * depth,
                      "should_return": valid,
                      "expected": {"nodes": 2 * depth + 1, "maximum_binder_depth": depth}})
    level_depth = 2500
    suite.append({"id": "deep_universe", "raw":
        "Lean.Expr.sort (" + "Lean.Level.succ (" * level_depth + "Lean.Level.zero" +
        ")" * level_depth + ")", "should_return": True,
        "expected": {"nodes": 1, "maximum_binder_depth": 0}})
    reports = []
    for fixture in suite:
        started = time.monotonic()
        item = {"id": fixture["id"], "should_return": fixture["should_return"],
                "input_bytes": len(fixture["raw"].encode()),
                "input_sha256": sha(fixture["raw"].encode())}
        try:
            result = checker.closed_expression(fixture["raw"])
            item["result"] = result
            item["outcome"] = "returned"
            item["matches_expectation"] = (
                fixture["should_return"] and result["sha256"] == item["input_sha256"]
                and result["raw_bytes"] == item["input_bytes"]
                and all(result.get(key) == value for key, value in fixture.get("expected", {}).items()))
        except Exception as error:
            item["outcome"] = "exception"
            item["exception"] = type(error).__name__
            item["message"] = str(error)
            item["matches_expectation"] = not fixture["should_return"] and isinstance(error, ValueError)
        item["elapsed_seconds"] = time.monotonic() - started
        reports.append(item)
    return {"count": len(reports), "cases": reports,
            "errors": [row["id"] for row in reports if not row["matches_expectation"]]}


def validation_errors(report):
    errors = ["Fixture mismatch: " + value for value in report["fixtures"]["errors"]]
    errors.extend("Console scan: " + json.dumps(value, sort_keys=True) for value in report["scan_errors"])
    if report["distinct_complete_public_rows_parsed"] != 23:
        errors.append("Expected exactly 23 distinct complete PUBLIC rows from the frozen console")
    if [value["mode"] for value in report["passes"]] != ["incremental", "fresh"]:
        errors.append("Expected complete incremental and fresh audit passes in order")
    if len({value["inventory"]["complete_declaration_inventory_sha256"] for value in report["passes"]}) != 1:
        errors.append("Complete actual-origin declaration inventories differ across passes")
    largest = 0
    for number, value in enumerate(report["passes"], 1):
        errors.extend(f"Pass {number} inventory: " + error for error in value["inventory"]["errors"])
        for row in value["public"]:
            if (row["parser"]["status"] != "returned"
                    or row.get("child_process", {}).get("returncode") != 0):
                errors.append(f"Pass {number} parser did not validate complete row: " + row.get("name", row["row_sha256"]))
            largest = max(largest, row.get("raw_type_bytes", 0))
    if largest != 232998365:
        errors.append("Largest complete raw type does not match the independently observed 232,998,365 bytes")
    return errors


def emit_complete_report(report):
    encoded = (json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n").encode()
    REPORT.write_bytes(encoded)
    metadata = {"path": str(REPORT), "bytes": len(encoded), "sha256": sha(encoded),
                "status": report["status"], "purpose": report["purpose"],
                "complete_report_printed": len(encoded) <= 128 * 1024}
    print("AUDIT_STREAMING_DIAGNOSTIC_SUMMARY_577A " + json.dumps(metadata, sort_keys=True), flush=True)
    if metadata["complete_report_printed"]:
        print("AUDIT_STREAMING_DIAGNOSTIC_REPORT_577A " + encoded.decode().rstrip("\n"), flush=True)



def main():
    if len(sys.argv) == 4 and sys.argv[1] == "--row":
        child(Path(sys.argv[2]), Path(sys.argv[3]))
        return
    require(len(sys.argv) == 1, "This diagnostic accepts no source/run overrides")
    OUTPUT.mkdir(exist_ok=True)
    sys.setrecursionlimit(20000)
    started = time.monotonic()
    report = {"schema": "continuation-class-streaming-diagnostic-577a/v1",
              "purpose": "candidate_runtime_validation_only_no_proof_acceptance",
              "checker_sha256": CHECKER_SHA256, "checker_git_blob": CHECKER_GIT_BLOB,
              "no_lean_execution": True, "no_producer_code_execution": True,
              "full_original_zip_preserved": False,
              "parser_resource_limits": {"seconds_per_distinct_row": CHILD_SECONDS,
                                          "address_space_bytes": CHILD_MEMORY}}
    try:
        checker = checker_module()
        report["fixtures"] = fixture_suite(checker)
        report["authority"] = checked_authority()
        archive = OUTPUT / "original-console-artifact.zip"
        report["verified_complete_console"] = checked_archive(archive)
        report["full_original_zip_preserved"] = True
        scan(archive, checker, report)
        report["runtime_validation_errors"] = validation_errors(report)
        report["status"] = "candidate_runtime_validation_passed" if not report["runtime_validation_errors"] else "candidate_runtime_validation_failed"
        report["elapsed_seconds"] = time.monotonic() - started
        report["parent_peak_resident_kib"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        report["maximum_child_peak_resident_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        report["sum_of_separate_peak_rss_upper_bound_kib"] = (
            report["parent_peak_resident_kib"] + report["maximum_child_peak_resident_kib"])
        emit_complete_report(report)
        if report["runtime_validation_errors"]:
            raise SystemExit(1)
    except Exception as error:
        report.update({"status": "diagnostic_failed", "error_type": type(error).__name__,
                       "error": str(error)})
        emit_complete_report(report)
        raise


if __name__ == "__main__":
    main()
