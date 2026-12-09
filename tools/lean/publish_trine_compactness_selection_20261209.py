#!/usr/bin/env python3
"""Read-only validation; --apply publishes one independently accepted action.

verification.json must have schema trine-compactness-selection-verification/v1,
decision ACCEPTED, action, source_commit, original_node_sha256, publication_base_commit, source_sha256
(exactly SOURCES), producer {repository, runId, runAttempt, conclusion: success},
evidence_manifest, run_summary, strict_results (each {path, sha256}),
publication_compatibility {path, sha256}, reports [{role: mathematics|axiom_audit|artifact, path, sha256}],
and promotion {evidence, node_sha256, source_checks}. Each independent JSON report
must have decision PASS/ACCEPTED, reviewer, action and source_sha256/sourceSha256.
The compatibility JSON must have decision PASS, reviewer, source_commit,
publication_base_commit, configuration_sha256 (exactly the three CONFIGS)
and project_source_sha256 (exactly the recursive project import closure).
Receipt paths are repository-relative; output/log paths are relative to the
strict-results.json parent, as emitted by tools/lean/ci.py. Original logs/outputs
must be preserved there. This checker never builds Lean or invents acceptance.
"""
from __future__ import annotations

import argparse
from collections import Counter
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

ACTION = "ordinary-low-dimensional-compactification--trine-compactness-selection"
KEY = "trineCompactnessSelection20261209"
EVIDENCE = "blueprint/evidence/trine-compactness-selection-20261209"
MODULE = "JainFirst.Pairwise.NativeTrineCompactnessSelection"
SOURCES = {m.replace(".", "/") + ".lean": m for m in (MODULE, MODULE + "Audit")}
HEADS = {MODULE + ".SelectedIndexTwoChainAt": "definition",
         MODULE + ".IndexTwoConcentrationAlternativeAt": "definition",
         MODULE + ".selectedWeightOrder_with_originalPacket_and_trineCompactness": "theorem"}
ORIGINAL = "6acf4e11fcc22bd0211d711e7c90bf28998555d108d64b85343e4ed7cfcb3bac"
META = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/evidence/complete-source-audit.json", "blueprint/atomic/manifest.json")
README = "blueprint/README.md"
COORDINATION = "blueprint/coordination.md"
RENDER = ("blueprint/index.html", "blueprint/dependency_graph.svg")
FROZEN = ("blueprint/frozen.json", "blueprint/frozen.lock.json", "blueprint/frozen_layout.json",
          "blueprint/layout_areas.json", "blueprint/build.py", "blueprint/organized_layout.py",
          "blueprint/template.html", "blueprint/archive_template.html", "blueprint/math-references.json",
          "blueprint/archived.json", "blueprint/archived.html", "blueprint/bundled.html")
STD3 = {"propext", "Classical.choice", "Quot.sound"}
CONFIGS = {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}
REPOSITORY = "gexahedron/unit-vector-flows-lean"
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?(JainFirst(?:\.[A-Za-z0-9_\x27]+)*)\b")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def decode(raw):
    def unique(pairs):
        d = {}
        for k, v in pairs:
            require(k not in d, "Duplicate JSON key: " + k)
            d[k] = v
        return d
    return json.loads(raw, object_pairs_hook=unique)


def digest(node):
    return sha(json.dumps({k: v for k, v in node.items() if k not in
        {"sources", "mathReferences", "mathContext", "mathReferenceNote"}},
        ensure_ascii=False, sort_keys=True).encode())


def checked(root, path, expected=None):
    p = PurePosixPath(path)
    require(isinstance(path, str) and not p.is_absolute() and ".." not in p.parts
            and "\\" not in path and p.as_posix() == path, "Unsafe path: " + str(path))
    file = root / path
    require(file.is_file() and not file.is_symlink() and file.resolve().is_relative_to(root),
            "Missing/linked/outside file: " + path)
    raw = file.read_bytes()
    if expected is not None:
        require(re.fullmatch(r"[0-9a-f]{64}", expected) and sha(raw) == expected,
                "Hash mismatch: " + path)
    return raw


def span(text, route):
    dec = json.JSONDecoder()
    def ws(i):
        while text[i].isspace():
            i += 1
        return i
    def visit(i, keys):
        i = ws(i)
        if not keys:
            return i, dec.raw_decode(text, i)[1]
        key, rest = keys[0], keys[1:]
        opening = "{" if isinstance(key, str) else "["
        require(text[i] == opening, "JSON route has wrong container")
        i, n = ws(i + 1), 0
        while text[i] not in "}]":
            if opening == "{":
                k, i = dec.raw_decode(text, i)
                i = ws(i)
                require(text[i] == ":", "Bad object separator")
                i = ws(i + 1)
            else:
                k = n
            if k == key:
                return visit(i, rest)
            i, n = ws(dec.raw_decode(text, i)[1]), n + 1
            if text[i] != ",":
                break
            i = ws(i + 1)
        raise ValueError("Missing JSON route: " + repr(route))
    return visit(0, route)


def replace(text, route, value):
    a, b = span(text, route)
    indent = re.match(r" *", text[text.rfind("\n", 0, a) + 1:a]).group()
    rendered = json.dumps(value, ensure_ascii=False, indent=2).replace("\n", "\n" + indent)
    return text[:a] + rendered + text[b:]


def append(text, route, key, value):
    a, b = span(text, route)
    require(key not in decode(text[a:b]), "Existing contribution key: " + key)
    indent = re.match(r" *", text[text.rfind("\n", 0, a) + 1:a]).group()
    child = indent + "  "
    item = child + json.dumps(key) + ": " + json.dumps(value, ensure_ascii=False, indent=2).replace("\n", "\n" + child)
    stop = b - 1
    while text[stop - 1].isspace():
        stop -= 1
    require(text[stop - 1] != "{", "Expected nonempty metadata object")
    return text[:stop] + ",\n" + item + text[stop:]


def check_committed_sources(root, commit, fingerprints):
    paths = sorted(fingerprints)
    request = "".join(commit + ":" + p + "\n" for p in paths).encode()
    raw = subprocess.check_output(["git", "cat-file", "--batch"], cwd=root, input=request,
        env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0"))
    offset = 0
    for path in paths:
        end = raw.index(b"\n", offset)
        header = raw[offset:end].split()
        require(len(header) == 3 and header[1] == b"blob", "Missing accepted Git source: " + path)
        size = int(header[2])
        blob = raw[end + 1:end + 1 + size]
        require(sha(blob) == fingerprints[path], "Accepted Git source/configuration drift: " + path)
        require(raw[end + 1 + size:end + 2 + size] == b"\n", "Invalid Git batch boundary")
        offset = end + 2 + size
    require(offset == len(raw), "Unexpected Git batch contents")


def project_closure(root):
    todo, paths = [MODULE + "Audit"], set()
    while todo:
        module = todo.pop()
        path = module.replace(".", "/") + ".lean"
        if path in paths:
            continue
        source = checked(root, path).decode()
        paths.add(path)
        todo.extend(IMPORT.findall(source))
    return paths


def validate(root, verification_path):
    raw = checked(root, verification_path)
    v = decode(raw)
    require(v["schema"] == "trine-compactness-selection-verification/v1"
            and v["decision"] == "ACCEPTED" and v["action"] == ACTION
            and v["original_node_sha256"] == ORIGINAL, "Separate accepted verification is required")
    require(re.fullmatch(r"[0-9a-f]{40}", v["source_commit"]), "Missing exact source commit")
    require(set(v["source_sha256"]) == set(SOURCES), "Expected exactly two owned source hashes")
    for path, h in v["source_sha256"].items():
        checked(root, path, h)
    check_committed_sources(root, v["source_commit"], v["source_sha256"])
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
    require(v["publication_base_commit"] == head, "Publication compatibility was reviewed on another HEAD")
    producer = v["producer"]
    require(producer["repository"] == REPOSITORY and type(producer["runId"]) is int and producer["runId"] > 0
            and type(producer["runAttempt"]) is int and producer["runAttempt"] > 0
            and producer["conclusion"] == "success", "Actual successful CI producer required")
    manifest = decode(checked(root, v["evidence_manifest"]["path"], v["evidence_manifest"]["sha256"]))
    require(manifest["source_commit"] == v["source_commit"]
            and manifest["producer"]["GITHUB_REPOSITORY"] == producer["repository"]
            and str(manifest["producer"]["GITHUB_RUN_ID"]) == str(producer["runId"])
            and str(manifest["producer"]["GITHUB_RUN_ATTEMPT"]) == str(producer["runAttempt"]),
            "Original artifact producer/source differs from accepted CI")
    require(manifest["schema"] == "trine-compactness-selection-scoped-evidence-20261209/v1"
            and manifest["action"] == ACTION and set(manifest["owned_roots"]) == set(SOURCES.values())
            and manifest["audit_roots"] == [MODULE + "Audit"]
            and manifest["build_status"] == "strict-roots-passed-review-required"
            and manifest["remaining_failing_roots"] == [], "Wrong original successful artifact scope")
    packet = PurePosixPath(v["evidence_manifest"]["path"]).parent
    for field, member in (("strict_results", "run/strict-results.json"), ("run_summary", "run/summary.json")):
        require(v[field]["path"] == (packet / member).as_posix()
                and manifest["files"][member]["sha256"] == v[field]["sha256"]
                and manifest["files"][member]["bytes"] == len(checked(root, v[field]["path"], v[field]["sha256"])),
                "Receipt/summary does not match the original artifact inventory: " + field)
    compatibility = decode(checked(root, v["publication_compatibility"]["path"], v["publication_compatibility"]["sha256"]))
    require(compatibility["decision"] == "PASS" and compatibility["reviewer"].strip()
            and compatibility["source_commit"] == v["source_commit"]
            and compatibility["publication_base_commit"] == head,
            "Independent publication compatibility is missing or stale")
    configuration = compatibility["configuration_sha256"]
    closure = compatibility["project_source_sha256"]
    require(set(configuration) == CONFIGS and set(closure) == project_closure(root),
            "Configuration or complete project import-closure inventory differs")
    for path, h in (configuration | closure).items():
        checked(root, path, h)
    check_committed_sources(root, v["source_commit"], configuration | closure)
    for path, h in (configuration | v["source_sha256"]).items():
        require(manifest["files"]["source/" + path]["sha256"] == h,
                "Original artifact source/configuration snapshot differs: " + path)
    summary = decode(checked(root, v["run_summary"]["path"], v["run_summary"]["sha256"]))
    require(summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0
            and summary["plan"]["source_commit"] == v["source_commit"]
            and set(summary["plan"]["roots"]) == set(SOURCES.values())
            and summary["plan"]["audits"] == [MODULE + "Audit"]
            and summary["plan"]["source_sha256"] == {module: v["source_sha256"][path] for path, module in SOURCES.items()}
            and summary["identity"]["configuration"] == configuration,
            "Original run summary source/configuration/fresh scope differs")
    compiler_hash = summary["identity"]["compiler_sha256"]
    require(re.fullmatch(r"[0-9a-f]{64}", compiler_hash), "Invalid actual compiler fingerprint")
    reports = v["reports"]
    require({r["role"] for r in reports} == {"mathematics", "axiom_audit", "artifact"},
            "Independent mathematics, audit and artifact reports required")
    for row in reports:
        require(row["path"].startswith(EVIDENCE + "/"), "Review outside this evidence packet")
        report = decode(checked(root, row["path"], row["sha256"]))
        require(report["decision"] in {"PASS", "ACCEPTED"} and report["action"] == ACTION
                and isinstance(report["reviewer"], str) and report["reviewer"].strip(), "Review not accepted")
        require(report.get("source_sha256", report.get("sourceSha256")) == v["source_sha256"],
                "Independent review is not bound to both owned sources")
    receipt_path = v["strict_results"]["path"]
    receipts = decode(checked(root, receipt_path, v["strict_results"]["sha256"]))
    records = receipts["records"]
    require(len(records) == 2 and {r["module"] for r in records} == set(SOURCES.values())
            and receipts["audits"] == [MODULE + "Audit"], "Wrong fresh owned roots")
    run = (root / receipt_path).parent
    logs = {}
    for record in records:
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True
                and "-DwarningAsError=true" in record["compiler_command"], "Fresh strict root did not pass")
        source = record["module"].replace(".", "/") + ".lean"
        require(record["source_sha256"] == v["source_sha256"][source]
                and record["compiler_sha256"] == compiler_hash, "Fresh source/compiler hash mismatch")
        require(record["imports_sha256"] and record["outputs_sha256"], "Missing actual input/output inventory")
        stem = "strict/" + record["module"].replace(".", "/")
        expected_outputs = {stem + suffix for suffix in
                            (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")}
        require(set(record["outputs_sha256"]) == expected_outputs, "Wrong exact six owned companion paths")
        for path, h in record["outputs_sha256"].items():
            checked(run, path, h)
        logs[record["module"]] = checked(run, "logs/" + record["module"] + ".log", record["log_sha256"]).decode()
    log = logs[MODULE + "Audit"]
    rows = [decode(m) for m in re.findall(r"TRINE_COMPACTNESS_SELECTION_AXIOMS (\{[^\n]*\})", log)]
    summaries = [decode(m) for m in re.findall(r"TRINE_COMPACTNESS_SELECTION_SUMMARY (\{[^\n]*\})", log)]
    require(len(summaries) == 1 and rows and len({r["name"] for r in rows}) == len(rows), "Incomplete exhaustive audit transcript")
    require(all(r["module"] == MODULE and set(r["axioms"]) <= STD3 for r in rows), "Wrong audit origin or recursive axioms")
    require({r["name"]: r["kind"] for r in rows if r["required_public"]} == HEADS
            and all(not r["private"] for r in rows if r["required_public"]), "Required public heads/kinds differ")
    summary = summaries[0]
    require(summary["origins"] == 1 and summary["required_public"] == 3
            and summary["declarations"] == len(rows)
            and summary["private"] == sum(r["private"] for r in rows)
            and set(summary["distinct_axioms"]) <= STD3, "Audit counts do not reconcile")
    return v, sha(raw), summary


def publish(args):
    root = Path(args.repo).resolve()
    v, verification_hash, audit_summary = validate(root, args.verification)
    original = decode(checked(root, EVIDENCE + "/original-action.json"))
    require(digest(original) == ORIGINAL and original["status"] == "open", "Original snapshot differs")
    names = META + (README, COORDINATION) + RENDER + FROZEN
    before = {p: checked(root, p) for p in names}
    documents = [decode(before[p]) for p in META]
    milestones, catalogue, audit, manifest = documents
    live = {n["id"]: n for n in milestones["nodes"]}
    require(live[ACTION] == original and next(n for n in catalogue["nodes"] if n["id"] == ACTION) == original,
            "Live action differs from preserved original")
    require(all(live[d]["status"] == "proved" for d in original["needs"]), "An original input remains open")
    counts = dict(Counter(n["status"] for n in milestones["nodes"]))
    require(audit["statusCounts"] == counts and audit["activeContracts"][ACTION]["nodeSha256"] == ORIGINAL,
            "Source-audit status or target binding differs")
    require(KEY not in audit and KEY not in manifest, "Already published")
    target = deepcopy(original)
    target.update(status="proved", evidence=v["promotion"]["evidence"],
                  files=original["files"] + [p for p in SOURCES if p not in original["files"]])
    require(target["evidence"].strip() and digest(target) == v["promotion"]["node_sha256"], "Unreviewed resulting node")
    checks = v["promotion"]["source_checks"]
    require({c["declaration"] for c in checks} == set(HEADS), "Missing complete source checks")
    for check in checks:
        require(check["path"] == MODULE.replace(".", "/") + ".lean" and check["materialHypotheses"].strip()
                and check["role"] in {"proof", "statement"}, "Invalid source check")
        line = checked(root, check["path"]).decode().splitlines()[check["line"] - 1]
        require(re.search(r"\b(?:def|theorem)\s+" + re.escape(check["declaration"].rsplit(".", 1)[1]) + r"\b", line), "Declaration line changed")
    texts = {p: before[p].decode() for p in META}
    for path, doc in zip(META[:2], documents[:2]):
        index = next(i for i, n in enumerate(doc["nodes"]) if n["id"] == ACTION)
        texts[path] = replace(texts[path], ["nodes", index], target)
        require(replace(before[path].decode(), ["nodes", index], None) == replace(texts[path], ["nodes", index], None),
                "Peer node or metadata bytes changed")
    after_counts = dict(counts)
    after_counts["open"] -= 1
    after_counts["proved"] += 1
    review = deepcopy(audit["activeContracts"][ACTION])
    review["nodeSha256"] = digest(target)
    review["reviewBasis"].append(KEY)
    review["sourceChecks"].extend(checks)
    texts[META[2]] = replace(texts[META[2]], ["activeContracts", ACTION], review)
    texts[META[2]] = replace(texts[META[2]], ["statusCounts"], after_counts)
    for path, h in v["source_sha256"].items():
        old = audit["sourceSha256"].get(path)
        require(old is None or old == h, "Conflicting existing source fingerprint")
        if old is None:
            texts[META[2]] = append(texts[META[2]], ["sourceSha256"], path, h)
    record = {"actions": [ACTION], "statusChanges": {ACTION: "open -> proved"},
              "addedActions": [], "retiredActions": [], "arrowsAdded": 0, "arrowsRemoved": 0,
              "sourceCommit": v["source_commit"], "sourceSha256": v["source_sha256"],
              "producer": v["producer"], "verification": args.verification, "verificationSha256": verification_hash,
              "reports": v["reports"], "previousRecords": EVIDENCE + "/original-action.json",
              "audit": audit_summary, "originalStatementAssumptionsAndNeedsPreserved": True,
              "manuscriptChangeRequired": False}
    texts[META[2]] = append(texts[META[2]], [], KEY, record)
    texts[META[3]] = append(texts[META[3]], [], KEY, record)
    marker = "<!-- trine-compactness-selection-20261209 -->"
    readme = before[README].decode()
    require(marker not in readme, "README contribution already exists")
    n, e = len(live), sum(len(x["needs"]) for x in live.values())
    readme = re.sub(r"The current graph contains \d+ actions and \d+ arrows: \d+ Formalized, \d+ Open and \d+ Conditional\.",
        f"The current graph contains {n} actions and {e} arrows: {after_counts['proved']} Formalized, {after_counts['open']} Open and {after_counts.get('conditional', 0)} Conditional.", readme, count=1)
    texts[README] = readme.rstrip() + "\n\n" + marker + "\n" + (
        "The [common local-S compactness selection](evidence/trine-compactness-selection-20261209/verification.json) "
        "is Formalized. One initial packet call retains the original datum, positive weight, all ordinary members and shared base products "
        "under the three datum-independent compactness caps. Full selected-chain, critical-alternative and relative-chain consumers use that same output. "
        "Two fresh strict roots, the exhaustive recursive Std3 audit and independent mathematical/artifact reviews passed. "
        "Downstream breaking and compactification retain their separate obligations; frozen graph geometry is unchanged.\n")
    coordination = before[COORDINATION].decode()
    require(marker not in coordination, "Current acceptance paragraph already exists")
    texts[COORDINATION] = coordination.rstrip() + "\n\n" + marker + "\n" + (
        "Completed current-API common local-S compactness selection: RELEASED exactly `" + ACTION + "`. "
        "The accepted additive proof source `" + v["source_commit"] + "` builds on "
        "`NativeAllStageRetainedConservation.selectedWeightOrder_with_originalPacket_retainedIndex`; "
        "two fresh strict roots and independent original-contract, exhaustive-audit and artifact reviews are bound in "
        "[verification](evidence/trine-compactness-selection-20261209/verification.json). "
        "The historical PR96 claim and proof history remain preserved above; their old proof is not credited with current executable acceptance. "
        "Downstream breaking/compactification actions keep their own statuses.\n")
    if not args.apply:
        print(json.dumps({"result": "accepted-preflight-passed-no-files-changed", "action": ACTION,
                          "status_counts_expected": after_counts, "audit": audit_summary}))
        return
    report_path = EVIDENCE + "/preservation.json"
    require(not (root / report_path).exists(), "Preservation report already exists")
    written = {}
    try:
        for path, text in texts.items():
            require(checked(root, path) == before[path], "Peer changed prepared metadata: " + path)
            written[path] = text.encode()
            (root / path).write_bytes(written[path])
        run = subprocess.run([sys.executable, "blueprint/build.py"], cwd=root,
                             capture_output=True, text=True, timeout=300)
        require(run.returncode == 0, "Normal blueprint build failed: " + run.stdout + run.stderr)
        for path in FROZEN:
            require(checked(root, path) == before[path], "Frozen structure/layout/header/archive changed: " + path)
        for path, raw in written.items():
            require(checked(root, path) == raw, "Builder/peer changed reviewed metadata: " + path)
        old_header = re.search(r"<header\b[^>]*>.*?</header>", before[RENDER[0]].decode(), re.S)
        new_header = re.search(r"<header\b[^>]*>.*?</header>", checked(root, RENDER[0]).decode(), re.S)
        require(old_header is not None and new_header is not None, "Missing main header")
        def static_header(header, nodes):
            counts_by_status = Counter(n["status"] for n in nodes.values())
            ready = sum(n["status"] == "open" and all(nodes[d]["status"] == "proved" for d in n["needs"])
                        for n in nodes.values())
            expected = {"proved": ("Formalized", counts_by_status["proved"]),
                        "open": ("Open", counts_by_status["open"]),
                        "conditional": ("Conditional", counts_by_status["conditional"]),
                        "inputs-formalized": ("Open with formalized inputs", ready)}
            for key, (label, count) in expected.items():
                pattern = r'(<i class="key ' + re.escape(key) + r'">\s*</i>' + re.escape(label) + r' \()(\d+)(\))'
                matches = list(re.finditer(pattern, header))
                require(len(matches) == 1 and int(matches[0].group(2)) == count,
                        "Status legend counter differs from the active graph: " + key)
                header = re.sub(pattern, lambda m: m.group(1) + "#" + m.group(3), header)
            return header
        updated_live = dict(live, **{ACTION: target})
        require(static_header(old_header.group(), live) == static_header(new_header.group(), updated_live),
                "Main header changed beyond its verified numeric status counters")
        _, post_verification_hash, _ = validate(root, args.verification)
        require(post_verification_hash == verification_hash, "Accepted verification changed during publication")
        require(dict(Counter(n["status"] for n in decode(checked(root, META[0]))["nodes"])) == after_counts,
                "Final status counts differ")
        report = {"schema": "trine-compactness-selection-preservation/v1",
                  "result": "target-only-formalized-update-verified", "action": ACTION,
                  "source_commit": v["source_commit"], "producer": v["producer"],
                  "verification": {"path": args.verification, "sha256": verification_hash},
                  "original_node_sha256": ORIGINAL, "updated_node_sha256": digest(target),
                  "status_counts_before": counts, "status_counts_after": after_counts,
                  "nodes": n, "edges": e, "peer_node_records_byte_identical": True,
                  "original_statement_assumptions_needs_unchanged": True, "main_header_unchanged_except_status_counters": True,
                  "frozen_sha256": {p: sha(before[p]) for p in FROZEN},
                  "before_sha256": {p: sha(raw) for p, raw in before.items()},
                  "after_sha256": {p: sha(checked(root, p)) for p in texts.keys() | set(RENDER)},
                  "publisher_sha256": sha(Path(__file__).read_bytes()),
                  "build_stdout": run.stdout, "build_stderr": run.stderr}
        (root / report_path).write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n")
        print(json.dumps({"result": report["result"], "status_counts": after_counts, "nodes": n, "edges": e}))
    except BaseException:
        # Restore only metadata still equal to this process's known writes.
        for path, raw in written.items():
            if (root / path).read_bytes() == raw:
                (root / path).write_bytes(before[path])
        # Generated pages are retained for review if a failed builder changed them.
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", default=".")
    parser.add_argument("--verification", default=EVIDENCE + "/verification.json")
    parser.add_argument("--apply", action="store_true", help="apply only after every independent acceptance gate passes")
    publish(parser.parse_args())


if __name__ == "__main__":
    main()
