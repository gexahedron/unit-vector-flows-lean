#!/usr/bin/env python3
"""Hosted recovery v1: capture a pinned Git baseline and verify publication.

Recreated after workspace loss; not asserted byte-identical to the lost local
version. Capture reads every tracked Git blob and validates the actual working
bytes and mode at a pinned clean HEAD. Verification keeps all earlier metadata,
receipt/source, frozen, SVG, archive, HTML and legend gates, and closes the
runtime diff to seven existing blueprint paths, one history and explicitly
inventoried NEW readable documents. This does not run Lean or replace proof
acceptance. All reports and the captured baseline live outside the checkout.
"""
import argparse
import collections
import copy
import datetime
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path

HERE = Path(__file__).resolve().parent
CONFIG = json.loads((HERE / "publication-draft.json").read_text())
ORIGINAL = json.loads((HERE / "original-action.json").read_text())
TARGET = "continuation-maps--breaking-limit-uniqueness"
KEY = "continuationLimitUniqueness268b"
PREFIX = "JainFirst.Unconditional.ContinuationLimitUniqueness."
SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"
HISTORY = "blueprint/atomic/history/continuation-limit-uniqueness-268b-before.json"
SOURCES = [
    "JainFirst/Unconditional/ContinuationLimitUniqueness/" + name + ".lean"
    for name in ("Convergence", "Central", "EndAccounting", "EndComparison",
                 "Density", "Native", "Paper", "Audit")
]
METADATA = {
    "milestones": "blueprint/milestones.json",
    "catalogue": "blueprint/atomic/catalogue.json",
    "manifest": "blueprint/atomic/manifest.json",
    "audit": "blueprint/evidence/complete-source-audit.json",
}
PUBLISH_PATHS = set(METADATA.values()) | {
    HISTORY, "blueprint/README.md", "blueprint/index.html", "blueprint/dependency_graph.svg",
}
COPIED = [
    "AGENTS.md", "blueprint/README.md", "blueprint/build.py", "blueprint/template.html",
    "blueprint/archive_template.html", "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json", "blueprint/atomic/manifest.json",
    "blueprint/atomic/decisions.json", "blueprint/atomic/coverage.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/math-references.json",
    "blueprint/frozen.json", "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
    "blueprint/layout_areas.json", "blueprint/index.html", "blueprint/dependency_graph.svg",
    "blueprint/archived.html", "blueprint/bundled.html",
]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(body):
    return hashlib.sha256(body).hexdigest()


def canonical(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], check=True,
                          capture_output=True).stdout


def relative_name(name):
    path = Path(name)
    require(not path.is_absolute() and ".." not in path.parts and path.parts,
            f"unsafe repository path: {name}")
    require(path.as_posix() == name, f"noncanonical repository path: {name}")
    return path


def read(root, name):
    relative_name(name)
    path = (root / name).resolve()
    require(path.is_relative_to(root) and path.is_file(), f"missing/unsafe file: {name}")
    return path.read_bytes()


def read_json(root, name):
    return json.loads(read(root, name))


def tracked_body(root, name, mode):
    path = root / relative_name(name)
    if mode == "120000":
        require(path.is_symlink(), f"tracked symlink changed type: {name}")
        return os.readlink(path).encode("utf-8", "surrogateescape")
    require(mode in {"100644", "100755"}, f"unsupported tracked Git mode: {name}: {mode}")
    require(path.is_file() and not path.is_symlink(), f"tracked file missing/changed type: {name}")
    require(path.resolve().is_relative_to(root), f"tracked file resolves outside checkout: {name}")
    actual = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
    require(actual == mode, f"tracked executable mode changed: {name}")
    return path.read_bytes()


def capture(root, expected_commit, out):
    require(not out.is_relative_to(root), "captured baseline must be outside checkout")
    require(re.fullmatch(r"[0-9a-f]{40}", expected_commit), "capture commit must be immutable")
    require(Path(git(root, "rev-parse", "--show-toplevel").decode().strip()).resolve() == root,
            "capture root must be the complete Git checkout")
    actual_commit = git(root, "rev-parse", "HEAD").decode().strip()
    require(actual_commit == expected_commit, "capture HEAD differs from pinned commit")
    require(not git(root, "status", "--porcelain", "--untracked-files=all").strip(),
            "capture must precede recovery outputs and start from a clean checkout")
    require(not out.exists() or not any(out.iterdir()), "capture output must be new or empty")
    out.mkdir(parents=True, exist_ok=True)
    files, blobs, modes = {}, {}, {}
    for entry in git(root, "ls-tree", "-r", "-z", "--full-tree", "HEAD").split(b"\0"):
        if not entry:
            continue
        metadata, path_bytes = entry.split(b"\t", 1)
        mode, kind, blob = metadata.decode().split()
        name = path_bytes.decode("utf-8")
        require(kind == "blob", f"non-blob tracked tree entry needs explicit review: {name}")
        body = tracked_body(root, name, mode)
        actual_blob = hashlib.sha1(("blob " + str(len(body)) + "\0").encode() + body).hexdigest()
        require(actual_blob == blob, f"working bytes differ from pinned Git blob: {name}")
        files[name], blobs[name], modes[name] = sha(body), blob, mode
    for name in COPIED:
        require(name in files, f"required baseline metadata is not tracked: {name}")
        path = out / name
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / name, path)
        require(sha(path.read_bytes()) == files[name], f"baseline copy changed: {name}")
    manifest = {
        "schema": 2, "revision": CONFIG["recoveryRevision"],
        "captureMethod": "all tracked Git blobs, working bytes and executable/symlink modes",
        "repositoryCommit": actual_commit,
        "repositoryTree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
        "inputRoot": str(root), "files": files, "gitBlobs": blobs, "gitModes": modes,
        "copiedMetadata": COPIED, "fileCount": len(files),
    }
    (out / "baseline-manifest.json").write_bytes(canonical(manifest))
    return {"result": "captured", "baseline": str(out), "commit": actual_commit,
            "tree": manifest["repositoryTree"], "trackedFiles": len(files),
            "copiedMetadata": len(COPIED)}


def digest(node):
    excluded = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return sha(json.dumps({k: v for k, v in node.items() if k not in excluded},
                          ensure_ascii=False, sort_keys=True).encode())


def preserve_except(before, after, allowed, label):
    for key in set(before) | set(after):
        if key not in allowed:
            require(key in before and key in after and before[key] == after[key],
                    f"unrelated {label} change: {key}")


def source_checks(after):
    records = []
    for module, name, kind, hypotheses in CONFIG["sourceChecks"]:
        path = f"JainFirst/Unconditional/ContinuationLimitUniqueness/{module}.lean"
        lines = read(after, path).decode().splitlines()
        pattern = r"^run_cmd do" if kind == "verification" else \
            rf"^{re.escape(kind)} {re.escape(name)}(?:\s|\{{|$)"
        hits = [i + 1 for i, line in enumerate(lines) if re.search(pattern, line)]
        require(len(hits) == 1, f"source head does not have one exact location: {name}")
        row = {
            "path": path, "declaration": PREFIX + name if name != "run_cmd" else
            "run_cmd: exhaustive actual-origin/public-head/contract-body/recursive-axiom audit",
            "line": hits[0], "role": "verification" if kind == "verification" else "statement",
            "materialHypotheses": hypotheses,
        }
        if kind != "verification":
            row["kind"] = {"def": "definition", "structure": "inductive"}.get(kind, kind)
        records.append(row)
    return records


def html_payload(body):
    text = body.decode()
    marker = "const data = "
    require(text.count(marker) == 1, "HTML must contain exactly one blueprint data assignment")
    start = text.index(marker) + len(marker)
    value, length = json.JSONDecoder().raw_decode(text[start:])
    require(text[start + length:].startswith(";"), "unexpected generated payload terminator")
    require(text[start:start + length] ==
            json.dumps(value, ensure_ascii=False).replace("<", "\\u003c"),
            "HTML payload is not the unchanged builder's canonical JSON")
    return value


def legend(data):
    names = [("proved", "Formalized"), ("partial", "Partial"),
             ("open", "Open"), ("conditional", "Conditional")]
    counts = collections.Counter(n["status"] for n in data["nodes"])
    result = "\n".join(f'    <span><i class="key {key}"></i>{label} ({counts[key]})</span>'
                       for key, label in names if counts[key])
    by_id = {n["id"]: n for n in data["nodes"]}
    ready = sum(n["status"] == "open" and all(by_id[p]["status"] == "proved" for p in n["needs"])
                for n in data["nodes"])
    if ready:
        result += ("\n    <span><i class=\"key inputs-formalized\"></i>"
                   f"Open with formalized inputs ({ready})</span>")
    return result


def expected_html(template, payload, svg):
    for marker in ("/*BLUEPRINT_DATA*/", "<!--BLUEPRINT_DAG-->", "<!--BLUEPRINT_LEGEND-->"):
        require(template.count(marker) == 1, f"template marker inventory changed: {marker}")
    return template.replace("/*BLUEPRINT_DATA*/",
        json.dumps(payload, ensure_ascii=False).replace("<", "\\u003c")).replace(
            "<!--BLUEPRINT_DAG-->", svg).replace("<!--BLUEPRINT_LEGEND-->", legend(payload)).encode()


def normalized_xml(element):
    return [element.tag, sorted(element.attrib.items()), element.text, element.tail,
            [normalized_xml(child) for child in element]]


def geometry_digest(svg):
    fields = {"d", "points", "cx", "cy", "rx", "ry", "x", "y", "x1", "x2", "y1", "y2",
              "width", "height", "viewBox", "transform"}
    rows = []
    def visit(element, address):
        rows.append([address, element.tag, element.get("id"), element.get("class"),
                     sorted((k, v) for k, v in element.attrib.items() if k in fields)])
        for i, child in enumerate(element):
            visit(child, address + [i])
    visit(svg, [])
    return sha(json.dumps(rows, ensure_ascii=False, sort_keys=True).encode())


def additional_docs(after, baseline, manifest):
    if manifest is None:
        return {}
    prefix = manifest["ownedPrefix"]
    relative_name(prefix.rstrip("/"))
    require(prefix.endswith("/") and
            prefix.startswith("docs/validation/continuation-limit-uniqueness-268b/"),
            "additional publication prefix must be an explicit owned continuation-limit-uniqueness docs subtree")
    entries = manifest["files"]
    paths = [entry["path"] for entry in entries]
    require(len(paths) == len(set(paths)), "duplicate additional publication path")
    result = {}
    banned = {".zip", ".gz", ".bz2", ".xz", ".7z", ".tar", ".tgz", ".zst",
              ".b64", ".base64", ".olean", ".so"}
    for entry in entries:
        name = entry["path"]
        relative_name(name)
        require(name.startswith(prefix) and name not in baseline["files"],
                f"additional publication must be a NEW owned document: {name}")
        require(Path(name).suffix.lower() not in banned, f"archive/binary publication forbidden: {name}")
        require(not (after / name).is_symlink(), f"new document may not be a symlink: {name}")
        body = read(after, name)
        text = body.decode("utf-8")
        require("\0" not in text, f"new document is not readable UTF-8 text: {name}")
        require(re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]) and sha(body) == entry["sha256"],
                f"additional readable document hash differs: {name}")
        result[name] = entry["sha256"]
    return result


def verify(before, after, acceptance, additions):
    require(CONFIG["action"] == TARGET and CONFIG["ownedFiles"] == SOURCES, "draft inventory changed")
    baseline = read_json(before, "baseline-manifest.json")
    require(baseline["schema"] == 2 and "gitModes" in baseline, "hosted full-tree baseline required")
    require(Path(git(after, "rev-parse", "--show-toplevel").decode().strip()).resolve() == after,
            "after root must be the complete pinned checkout")
    require(git(after, "rev-parse", "HEAD").decode().strip() == baseline["repositoryCommit"],
            "HEAD changed after baseline capture")
    require(not git(after, "diff", "--cached", "--name-only", "-z", "HEAD", "--"),
            "verification must precede staging")
    for name in baseline["copiedMetadata"]:
        require(sha(read(before, name)) == baseline["files"][name],
                f"captured baseline metadata changed: {name}")
    b = {key: read_json(before, path) for key, path in METADATA.items()}
    a = {key: read_json(after, path) for key, path in METADATA.items()}
    bnodes = {n["id"]: n for n in b["milestones"]["nodes"]}
    anodes = {n["id"]: n for n in a["milestones"]["nodes"]}
    require(bnodes[TARGET] == ORIGINAL, "baseline differs from the original action")
    require(len(bnodes) == len(b["milestones"]["nodes"]) and len(anodes) == len(a["milestones"]["nodes"]),
            "duplicate live action IDs")
    require(acceptance["action"] == TARGET and acceptance["result"] == "accepted",
            "final accepted receipt is required")
    require(acceptance["publicationSourceCommit"] == baseline["repositoryCommit"],
            "acceptance names a different publication source baseline")
    for field in ("strictGate", "audit", "contractReview", "integrationReview"):
        require(acceptance[field]["result"] == "accepted", f"required review is not accepted: {field}")
    require(sorted(acceptance["audit"]["standardAxioms"]) ==
            ["Classical.choice", "Quot.sound", "propext"], "recursive axiom result differs")
    for field in ("testedSourceCommit", "publicationSourceCommit"):
        require(re.fullmatch(r"[0-9a-f]{40}", acceptance[field]), f"nonimmutable commit: {field}")
    for field in ("acceptance", "verification", "strictGate", "audit", "contractReview", "integrationReview"):
        entry = acceptance[field]
        require(sha(read(after, entry["path"])) == entry["sha256"],
                f"actual receipt bytes differ: {field}")
    hashes = {path: sha(read(after, path)) for path in SOURCES}
    require(acceptance["sourceSha256"] == hashes, "accepted eight-source inventory differs")
    target = copy.deepcopy(ORIGINAL)
    target.update(status="conditional", conditionalOn=CONFIG["conditionalOn"],
                  files=list(dict.fromkeys(ORIGINAL["files"] + SOURCES)),
                  evidence=CONFIG["evidencePrefix"] + " Accepted evidence: " +
                           acceptance["verification"]["path"] + ".")
    require(anodes[TARGET] == target, "target is not precisely the reviewed accepted draft")
    require(target["needs"] == CONFIG["originalNeeds"], "original prerequisites differ")
    require(any(anodes[n]["status"] != "proved" for n in target["needs"]),
            "Conditional status has no unfinished original input")
    require([entry["node"] for entry in target["conditionalOn"]] == target["needs"],
            "conditional inputs do not exactly match the two original arrows")
    for key in ("milestones", "catalogue"):
        require([n["id"] for n in a[key]["nodes"]] == [n["id"] for n in b[key]["nodes"]],
                f"{key} action inventory/order changed")
        for old, new in zip(b[key]["nodes"], a[key]["nodes"]):
            require(new == (target if old["id"] == TARGET else old),
                    f"unrelated {key} action changed: {old['id']}")
    preserve_except(b["milestones"], a["milestones"], {"nodes"}, "milestones metadata")
    packet = {
        "action": TARGET, "status": "conditional", "current": True,
        "acceptance": acceptance["acceptance"]["path"],
        "proofSourceCommit": acceptance["testedSourceCommit"],
        "publicationSourceCommit": acceptance["publicationSourceCommit"],
        "verification": acceptance["verification"], "strictGate": acceptance["strictGate"],
        "audit": acceptance["audit"], "contractReview": acceptance["contractReview"],
        "integrationReview": acceptance["integrationReview"],
        "conditionalOn": CONFIG["conditionalOn"], "originalActionHistory": HISTORY,
        "originalActionSha256": digest(ORIGINAL), "originalPrerequisites": ORIGINAL["needs"],
        "originalStatementAssumptionsAndNeedsPreserved": True,
        "allOtherActionsPreserved": True, "frozenStructureAndGeometryPreserved": True,
        "scope": CONFIG["evidencePrefix"], "remainingBoundary": CONFIG["remainingBoundary"],
        "records": [{"path": p, "sourceSha256": h, "activeSupport": [TARGET]}
                    for p, h in hashes.items()],
    }
    require(KEY not in b["catalogue"].get("sourceEvidence", {}), "baseline contribution key exists")
    require(a["catalogue"]["sourceEvidence"] ==
            {**b["catalogue"].get("sourceEvidence", {}), KEY: packet},
            "source evidence changed beyond the one accepted packet")
    preserve_except(b["catalogue"], a["catalogue"], {"nodes", "sourceEvidence"}, "catalogue metadata")
    old_audit = b["audit"]["activeContracts"][TARGET]
    require(old_audit["nodeSha256"] == digest(ORIGINAL), "original audit binding differs")
    history = {
        "action": TARGET, "originalReadCommit": CONFIG["reviewedMainCommit"],
        "originalAction": ORIGINAL, "originalSourceAudit": old_audit,
        "preservedStatementAssumptionsAndPrerequisites": True,
    }
    require(read(after, HISTORY) == canonical(history), "preserved original history differs")
    summary = {k: packet[k] for k in (
        "action", "status", "acceptance", "proofSourceCommit", "publicationSourceCommit",
        "originalActionHistory", "originalPrerequisites", "remainingBoundary",
        "originalStatementAssumptionsAndNeedsPreserved", "allOtherActionsPreserved",
        "frozenStructureAndGeometryPreserved",
    )}
    require(KEY not in b["manifest"] and KEY not in b["audit"], "existing contribution key overwritten")
    require(a["manifest"][KEY] == summary and a["audit"][KEY] == summary,
            "contribution summary differs from its accepted source evidence")
    require(a["manifest"]["preserved"] == {**b["manifest"]["preserved"],
            HISTORY.removeprefix("blueprint/"): sha(canonical(history))},
            "preserved history inventory changed beyond the new original-target record")
    preserve_except(b["manifest"], a["manifest"], {"preserved", KEY}, "manifest")
    expected_audit = copy.deepcopy(old_audit)
    expected_audit["nodeSha256"] = digest(target)
    expected_audit["reviewBasis"] = list(dict.fromkeys(old_audit["reviewBasis"] + [KEY]))
    expected_audit["sourceChecks"] = source_checks(after)
    require(a["audit"]["activeContracts"] == {**b["audit"]["activeContracts"], TARGET: expected_audit},
            "active source-audit changes exceed the one target")
    require(a["audit"]["sourceSha256"] == {**b["audit"]["sourceSha256"], **hashes},
            "current source-audit hash inventory has unrelated changes")
    for path in set(b["audit"]["sourceSha256"]) & set(hashes):
        require(b["audit"]["sourceSha256"][path] == hashes[path], "an old source hash was overwritten")
    before_counts = collections.Counter(n["status"] for n in b["milestones"]["nodes"])
    after_counts = collections.Counter(n["status"] for n in a["milestones"]["nodes"])
    expected_counts = before_counts.copy()
    expected_counts["open"] -= 1
    expected_counts["conditional"] += 1
    require(after_counts == expected_counts, "status count change is not exactly Open to Conditional")
    require(a["audit"]["statusCounts"] == {k: after_counts[k] for k in b["audit"]["statusCounts"]},
            "source-audit aggregate status counts differ")
    preserve_except(b["audit"], a["audit"], {"activeContracts", "sourceSha256", "statusCounts", KEY},
                    "complete source-audit metadata")
    old_readme = read(before, "blueprint/README.md").decode()
    separator = "" if old_readme.endswith("\n\n") else "\n" if old_readme.endswith("\n") else "\n\n"
    link = acceptance["verification"]["path"]
    link = link.removeprefix("blueprint/") if link.startswith("blueprint/") else "../" + link
    expected_readme = (old_readme + separator + CONFIG["readmeHeading"] + "\n\n"
        "The [accepted continuation limit-uniqueness proof](" + link + ") identifies limits "
        "of the same original native continuation sequence, retaining the supplied family "
        "member, full chords and literal central component. Only the original nonstationary "
        "autonomous factor is quotiented by translation. The proof covers same-end, opposite-end "
        "and interior/broken comparisons; the central component may have zero energy. The "
        "universal actual-family theorem applies directly to the nine stored paper families; "
        "no separately compiled nine-constructor eliminator is claimed. This one action is "
        "**Conditional** on its two unchanged original convergence producers. Existence, "
        "extraction, index preservation and compactification retain their separate obligations. "
        "The original statement, assumptions, arrows and frozen geometry are preserved.\n").encode()
    require(read(after, "blueprint/README.md") == expected_readme, "README has unrelated changes")
    changed = []
    for path, old_hash in baseline["files"].items():
        current_hash = sha(tracked_body(after, path, baseline["gitModes"][path]))
        if current_hash != old_hash:
            require(path in PUBLISH_PATHS, f"unrelated tracked repository input changed: {path}")
            changed.append({"path": path, "beforeSha256": old_hash, "afterSha256": current_hash})
    for path in ("blueprint/archived.html", "blueprint/bundled.html"):
        require(read(before, path) == read(after, path), f"historical rendered output changed: {path}")
    for name in ("frozen.json", "frozen_layout.json", "frozen.lock.json", "layout_areas.json"):
        require(read(before, "blueprint/" + name) == read(after, "blueprint/" + name),
                f"frozen bytes changed: {name}")
    lock = read_json(after, "blueprint/frozen.lock.json")
    for name, value in lock["files"].items():
        require(sha(read(after, "blueprint/" + name)) == value, f"frozen-lock hash failure: {name}")
    structure = {"groups": a["milestones"]["meta"]["groups"],
                 "nodes": [{k: n[k] for k in ("id", "title", "group", "needs")}
                           for n in a["milestones"]["nodes"]]}
    require(structure == read_json(after, "blueprint/frozen.json"), "frozen mathematical structure differs")
    bsvg_body = read(before, "blueprint/dependency_graph.svg")
    asvg_body = read(after, "blueprint/dependency_graph.svg")
    bsvg, asvg = ET.fromstring(bsvg_body), ET.fromstring(asvg_body)
    expected_svg = copy.deepcopy(bsvg)
    target_groups = [g for g in expected_svg.iter(f"{{{SVG_NS}}}g") if g.get("id") == "node-" + TARGET]
    require(len(target_groups) == 1, "SVG target group is missing or duplicated")
    group = target_groups[0]
    group.set("data-inputs-formalized", "false")
    for tag in ("ellipse", "polygon", "path"):
        for shape in group.iter(f"{{{SVG_NS}}}{tag}"):
            shape.set("fill", "#e5d9f2")
            shape.set("stroke", "#8a6ba6")
            shape.set("stroke-width", "1")
            shape.attrib.pop("vector-effect", None)
    for link_element in group.iter(f"{{{SVG_NS}}}a"):
        link_element.set(f"{{{XLINK_NS}}}title",
                         f'{target["title"]} — Conditional · {target["paperLabel"]}')
    require(normalized_xml(expected_svg) == normalized_xml(asvg),
            "SVG differs beyond the exact target Conditional style/title")
    before_geometry, after_geometry = geometry_digest(bsvg), geometry_digest(asvg)
    require(before_geometry == after_geometry, "SVG node/edge/area/panel geometry changed")
    bhtml, ahtml = read(before, "blueprint/index.html"), read(after, "blueprint/index.html")
    bpayload, apayload = html_payload(bhtml), html_payload(ahtml)
    require([n["id"] for n in bpayload["nodes"]] == [n["id"] for n in apayload["nodes"]],
            "rendered action inventory/order changed")
    for old, new in zip(bpayload["nodes"], apayload["nodes"]):
        if old["id"] != TARGET:
            require(old == new, f"unrelated rendered action changed: {old['id']}")
    preserve_except(bpayload, apayload, {"nodes", "meta"}, "rendered top-level data")
    preserve_except(bpayload["meta"], apayload["meta"], {"generated", "source_digest"},
                    "rendered metadata")
    require(apayload["meta"]["source_digest"] == sha(read(after, METADATA["milestones"])),
            "HTML source digest does not bind current milestones")
    timestamp = datetime.datetime.fromisoformat(apayload["meta"]["generated"])
    require(timestamp.utcoffset() == datetime.timedelta(0), "generated timestamp is not UTC")
    refs = read_json(after, "blueprint/math-references.json")
    require(apayload["meta"]["math_reference_digest"] == sha(read(after, "blueprint/math-references.json")),
            "rendered mathematical reference digest differs")
    for rendered, original in zip(apayload["nodes"], a["milestones"]["nodes"]):
        expected = copy.deepcopy(original)
        binding = refs["nodes"][original["id"]]
        expected["sources"] = [{"path": p, "sha256": sha(read(after, p))} for p in original["files"]]
        expected["mathReferences"] = binding["references"]
        expected["mathContext"] = binding["context"]
        expected["mathReferenceNote"] = binding.get("note", "")
        require(rendered == expected, f"HTML node does not bind actual source/contract: {original['id']}")
    template = read(after, "blueprint/template.html").decode()
    require(bhtml == expected_html(template, bpayload, bsvg_body.decode()),
            "baseline HTML was not generated from the unchanged recorded template/SVG")
    require(ahtml == expected_html(template, apayload, asvg_body.decode()),
            "published HTML/header/scripts/legend are not exactly the actual template output")
    expected_existing_changes = PUBLISH_PATHS - {HISTORY}
    require({r["path"] for r in changed} == expected_existing_changes,
            "changed tracked files differ from five metadata + two rendered paths")
    actual_diff = {p.decode("utf-8") for p in
                   git(after, "diff", "--name-only", "--no-renames", "--no-ext-diff", "-z", "HEAD", "--").split(b"\0")
                   if p}
    require(actual_diff == expected_existing_changes, "actual Git tracked diff differs from the exact whitelist")
    additional = additional_docs(after, baseline, additions)
    untracked = {p.decode("utf-8") for p in git(after, "ls-files", "--others", "-z", "--").split(b"\0") if p}
    require(untracked == {HISTORY} | set(additional),
            "new files differ from original-target history plus explicit NEW readable-doc inventory: " +
            repr(sorted(untracked ^ ({HISTORY} | set(additional)))))
    require(not (after / HISTORY).is_symlink(), "new history may not be a symlink")
    return {
        "schema": 2, "revision": CONFIG["recoveryRevision"],
        "kind": "blueprint-target-only-differential", "result": "passed", "action": TARGET,
        "beforeCommit": baseline["repositoryCommit"], "beforeTree": baseline["repositoryTree"],
        "acceptedTestedSourceCommit": acceptance["testedSourceCommit"],
        "acceptedPublicationSourceCommit": acceptance["publicationSourceCommit"],
        "beforeRoot": str(before), "afterRoot": str(after),
        "repositoryBaselineFilesChecked": len(baseline["files"]),
        "activeNodes": len(anodes), "dependencyArrows": sum(len(n["needs"]) for n in anodes.values()),
        "beforeStatusCounts": dict(before_counts), "afterStatusCounts": dict(after_counts),
        "changedExistingFiles": changed,
        "addedTargetHistory": {"path": HISTORY, "sha256": sha(read(after, HISTORY))},
        "intendedBlueprintPublicationPaths": sorted(PUBLISH_PATHS),
        "additionalPublicationFiles": additional, "allNewFiles": sorted(untracked),
        "ownedSourceSha256": hashes, "sourceChecks": len(expected_audit["sourceChecks"]),
        "geometrySha256": after_geometry, "frozenBytesUnchanged": True,
        "allNonTargetActionsAndAuditEntriesPreserved": True, "originalContractAndNeedsPreserved": True,
        "archivedAndBundledByteIdentical": True, "exactTargetConditionalStyle": True,
        "fullRenderedPayloadMatchesCurrentSources": True,
        "headerAndTemplateOutsideGeneratedSlotsUnchanged": True,
        "completeTrackedGitDiffAndNewFileWhitelistChecked": True,
        "verificationBoundary": (
            "Checks the complete pinned tracked checkout, working bytes/modes, exact target-only metadata, "
            "accepted receipt/source hashes, actual rendered output and explicit NEW readable documents. "
            "Does not run Lean or replace the already recorded strict/audit/mathematical acceptance. "
            "The unchanged normal builder must also be executed and its actual success log preserved."
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--capture-root", type=Path)
    mode.add_argument("--after", type=Path)
    parser.add_argument("--capture-commit")
    parser.add_argument("--capture-out", type=Path)
    parser.add_argument("--before", type=Path)
    parser.add_argument("--accepted-receipt", type=Path)
    parser.add_argument("--additional-publication-manifest", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.capture_root:
        require(args.capture_commit and args.capture_out, "capture needs commit and output directory")
        require(not any((args.before, args.accepted_receipt, args.additional_publication_manifest, args.report)),
                "capture and verification arguments may not be mixed")
        result = capture(args.capture_root.resolve(), args.capture_commit, args.capture_out.resolve())
        print(json.dumps(result))
        return
    require(args.before and args.accepted_receipt and args.report, "verification needs before/receipt/report")
    require(not args.capture_commit and not args.capture_out, "verification cannot use capture arguments")
    before, after, report = args.before.resolve(), args.after.resolve(), args.report.resolve()
    require(not report.is_relative_to(before) and not report.is_relative_to(after),
            "report must be outside both read-only input directories")
    acceptance = json.loads(args.accepted_receipt.read_text())
    additions = json.loads(args.additional_publication_manifest.read_text()) \
        if args.additional_publication_manifest else None
    try:
        result = verify(before, after, acceptance, additions)
    except Exception as exc:
        result = {"schema": 2, "revision": CONFIG["recoveryRevision"],
                  "kind": "blueprint-target-only-differential", "result": "failed",
                  "action": TARGET, "error": str(exc)}
        report.parent.mkdir(parents=True, exist_ok=True)
        report.write_bytes(canonical(result))
        print(json.dumps(result))
        raise
    report.parent.mkdir(parents=True, exist_ok=True)
    report.write_bytes(canonical(result))
    print(json.dumps({"result": result["result"], "report": str(report),
                      "baselineFilesChecked": result["repositoryBaselineFilesChecked"],
                      "changedExistingFiles": len(result["changedExistingFiles"]),
                      "newHistoryFiles": 1, "additionalNewDocs": len(result["additionalPublicationFiles"]),
                      "geometrySha256": result["geometrySha256"]}))


if __name__ == "__main__":
    main()
