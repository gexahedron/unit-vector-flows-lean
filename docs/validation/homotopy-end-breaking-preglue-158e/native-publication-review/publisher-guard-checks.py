#!/usr/bin/env python3
"""Exercise publication parsing/failure guards without Git or network mutation."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("--publisher", type=Path, required=True)
parser.add_argument("--report", type=Path, required=True)
parser.add_argument("--main-delta-review", type=Path)
parser.add_argument("--git-repo", type=Path)
args = parser.parse_args()
spec = importlib.util.spec_from_file_location("reviewed_publisher", args.publisher)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
checks = []

def rejects(label, function):
    try:
        function()
    except (ValueError, TypeError):
        checks.append({"check": label, "result": "pass"})
        return
    raise AssertionError("Guard accepted invalid input: " + label)

rejects("duplicate JSON keys", lambda: module.decode('{"a":1,"a":2}'))
for name in ("/absolute", "../parent", "safe/../../parent", "a\\b", "a\0b", "."):
    rejects("unsafe relative path " + repr(name), lambda name=name: module.relative(name))
rejects("unexpected file metadata key", lambda: module.valid_metadata({
    "bytes": 0, "sha256": "0" * 64, "git_blob": "0" * 40, "baseline_sha256": None}))
rejects("noninteger byte count", lambda: module.valid_metadata({
    "bytes": True, "sha256": "0" * 64, "git_blob": "0" * 40}))
accepted = "2026-12-10T19:53:59.532169+00:00"
actual = "2026-12-10T20:00:00.123456+00:00"
payload = {"unicode": "Jain’s", "meta": {"generated": actual, "other": actual},
           "nodes": [{"generated": actual, "text": "unchanged"}]}
raw = ("<script>\nconst data = " + json.dumps(payload, ensure_ascii=False) + ";\n</script>").encode()
normal, record = module.normalize_generated(
    raw, accepted, "2026-12-10T19:59:59+00:00", "2026-12-10T20:00:01+00:00")
expected = {**payload, "meta": {**payload["meta"], "generated": accepted}}
assert normal == ("<script>\nconst data = " + json.dumps(expected, ensure_ascii=False) + ";\n</script>").encode()
assert record["actual_replay_timestamp"] == actual and record["only_one_json_value_replaced"]
checks.append({"check": "only the specified JSON field changes despite repeated timestamp strings and Unicode", "result": "pass"})
rejects("timestamp outside actual command interval", lambda: module.normalize_generated(
    raw, accepted, "2026-12-10T20:00:01+00:00", "2026-12-10T20:00:02+00:00"))
rejects("future native timestamp", lambda: module.normalize_generated(
    raw, "2026-12-10T20:01:00+00:00", "2026-12-10T19:59:59+00:00", "2026-12-10T20:00:01+00:00"))
rejects("duplicate embedded payload marker", lambda: module.normalize_generated(
    raw + raw, accepted, "2026-12-10T19:59:59+00:00", "2026-12-10T20:00:01+00:00"))
assert len(module.OUTPUTS) == 14 and len(module.REQUIRED_BASELINE_PINS) == 22
assert not (module.OUTPUTS & module.REQUIRED_BASELINE_PINS)
checks.append({"check": "exact fourteen output paths and twenty-two disjoint protected inputs", "result": "pass"})
command = [sys.executable, "-B", str(args.publisher), "--publication-head", module.BASELINE]
result = subprocess.run(command, capture_output=True)
assert result.returncode != 0 and b"requires the exact owned GitHub push event" in result.stderr
checks.append({"check": "publisher refuses ordinary native execution before any Git mutation", "result": "pass"})
delta_record = None
if args.main_delta_review:
    assert args.git_repo is not None
    delta_raw = args.main_delta_review.read_bytes()
    delta = module.decode(delta_raw)
    delta_record = module.check_main_advance(args.git_repo, delta)
    assert delta_record['added_paths'] == 198 and delta_record['existing_inputs_changed'] == 0
    checks.append({"check": "actual immutable main delta has exactly198 disjoint additions and preserves native baseline", "result": "pass"})
    wrong_endpoint = copy.deepcopy(delta)
    wrong_endpoint['to_commit'] = module.MAIN
    rejects("wrong publication-main endpoint", lambda: module.check_main_advance(args.git_repo, wrong_endpoint))
    missing_entry = copy.deepcopy(delta)
    missing_entry['changes'].pop()
    rejects("omitted main-delta entry", lambda: module.check_main_advance(args.git_repo, missing_entry))
    wrong_blob = copy.deepcopy(delta)
    wrong_blob['changes'][0]['git_blob'] = '0' * 40
    rejects("changed main-delta blob binding", lambda: module.check_main_advance(args.git_repo, wrong_blob))
    wrong_tree = copy.deepcopy(delta)
    wrong_tree['to_tree'] = '0' * 40
    rejects("changed publication-main tree binding", lambda: module.check_main_advance(args.git_repo, wrong_tree))
report = {"schema": "homotopy-end-preglue-publisher-guard-checks-158e49/v1",
          "result": "pass", "publisher_sha256": hashlib.sha256(args.publisher.read_bytes()).hexdigest(),
          "checks": checks, "check_count": len(checks),
          "publication_main": module.PUBLICATION_MAIN,
          "main_delta_review_sha256": hashlib.sha256(args.main_delta_review.read_bytes()).hexdigest() if args.main_delta_review else None,
          "actual_main_delta_check": delta_record,
          "boundary": "Parsing, inactive-controller failure checks, and read-only immutable Git-delta checks only. No Git object creation, ref mutation, network operation, Lean command, blueprint build or hosted publication was executed by these tests. The already accepted native outputs retain their separate independent scope and timestamp check."}
args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"result": "pass", "check_count": len(checks), "publisher_sha256": report["publisher_sha256"]}))
