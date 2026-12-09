#!/usr/bin/env python3
"""Publish one reviewed original action, preserving peer records and layout.

This program does not accept a Lean contribution. It consumes an independently
received original artifact AND a separately reviewed original-contract acceptance.
It fails before mutation unless their exact sources, complete types, and retained
evidence still agree. No synthetic acceptance path or status override is provided.
"""
from __future__ import annotations

import argparse
import copy
from collections import Counter
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

ACTION = "face-pregluing--disc-coherent-physical-equation"
KEY = "discPhysicalEquation1da18"
ORIGINAL = "1d4e2e414869ae2f7cdf38dc8708b65ac05ae2115100ca7ec9bad6a09d1f42ae"
BUILDER = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
RECEIVER_SCHEMA = "disc-physical-equation-original-checkpoint-review-1da18/v2"
CONTRACT_SCHEMA = "disc-physical-equation-contract-acceptance-1da18/v1"
TYPE_ENCODING = "disc-physical-equation-expr-dag-1da18/v1"
PREFIX = "JainFirst.Unconditional.DiscPhysicalEquation."
CREDITED = "JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity"
ROOTS = {PREFIX + p for p in ("OrdinaryGeometry", "OrdinaryNative", "Ordinary", "Trine", "Consumer", "Audit")} | {CREDITED}
HEADS = {
    PREFIX + "ordinary_tube_coefficient_domain": PREFIX + "OrdinaryGeometry",
    PREFIX + "ordinary_tube_coordinate_smooth": PREFIX + "OrdinaryGeometry",
    PREFIX + "ordinary_tube_background_smooth": PREFIX + "OrdinaryGeometry",
    PREFIX + "ordinary_tube_pair_geometry": PREFIX + "OrdinaryGeometry",
    PREFIX + "ordinary_native_zero_equation": PREFIX + "OrdinaryNative",
    PREFIX + "ordinary_regional_zero_equation": PREFIX + "Ordinary",
    PREFIX + "localS_regional_zero_equation": PREFIX + "Trine",
    PREFIX + "Consumer.original_ordinary_correction_maps_equation": PREFIX + "Consumer",
    PREFIX + "Consumer.original_trine_correction_maps_equation": PREFIX + "Consumer",
    PREFIX + "Consumer.original_empty_stage_zero_equation": PREFIX + "Consumer",
    "JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.actual_trine_measured_zero_regular": CREDITED,
}
PREREQUISITES = ["face-pregluing--disc-coherent-corrections", "face-pregluing--disc-coherent-smooth-recovery"]
CONDITIONS = [
    {"node": PREREQUISITES[0], "hypothesis": "One fixed coherent correction family C for the original W and datum Q, with its original common positive scale bound, fixed attaching nodes and regional measured zeros on every face of the complete original carrier. Every conclusion uses those same states and literal tube maps; no zero, representative, weight or frame is reselected."},
    {"node": PREREQUISITES[1], "hypothesis": "For every member of that same C and every 0 < ε ≤ ε_C, its literal original W tube map is smooth on the closed strip, including both boundary lines, retaining the original datum, positive weight, face representative and full chord paths."},
]
META = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json", "blueprint/evidence/complete-source-audit.json")
RENDER = ("blueprint/index.html", "blueprint/dependency_graph.svg")
PRESERVE = ("blueprint/build.py", "blueprint/organized_layout.py", "blueprint/template.html", "blueprint/archive_template.html", "blueprint/frozen.json", "blueprint/frozen.lock.json", "blueprint/frozen_layout.json", "blueprint/layout_areas.json", "blueprint/archived.html", "blueprint/bundled.html")
BASE_FILES = set(META + RENDER + PRESERVE)
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")
SVG = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def unique(pairs):
    result = {}
    for k, v in pairs:
        require(k not in result, "Duplicate JSON key: " + k)
        result[k] = v
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))


def relative(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name, "Invalid path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and p.as_posix() == name and name != ".", "Unsafe relative path")
    return name


def checked_file(root, name, digest):
    path = root / relative(name)
    require(HASH.fullmatch(digest) and path.is_file() and not path.is_symlink()
            and path.resolve().is_relative_to(root.resolve()), "Missing/linked/outside evidence: " + name)
    raw = path.read_bytes()
    require(sha(raw) == digest, "Evidence/source changed: " + name)
    return raw


def action_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return sha(json.dumps({k: v for k, v in node.items() if k not in generated},
                          ensure_ascii=False, sort_keys=True).encode())


def span(text, route):
    """Find one actual JSON value; never replace a matching substring globally."""
    decoder = json.JSONDecoder()
    def ws(i):
        while i < len(text) and text[i].isspace():
            i += 1
        return i
    def visit(i, keys):
        i = ws(i)
        if not keys:
            return i, decoder.raw_decode(text, i)[1]
        key, rest = keys[0], keys[1:]
        if isinstance(key, str):
            require(text[i] == "{", "Expected object while locating " + repr(route))
            i = ws(i + 1)
            while text[i] != "}":
                name, end = decoder.raw_decode(text, i)
                i = ws(end)
                require(text[i] == ":", "Bad object separator")
                i = ws(i + 1)
                if name == key:
                    return visit(i, rest)
                i = ws(decoder.raw_decode(text, i)[1])
                if text[i] == ",":
                    i = ws(i + 1)
                else:
                    break
        else:
            require(type(key) is int and key >= 0 and text[i] == "[", "Expected array")
            i = ws(i + 1)
            for index in range(key + 1):
                require(text[i] != "]", "Missing array value")
                if index == key:
                    return visit(i, rest)
                i = ws(decoder.raw_decode(text, i)[1])
                require(text[i] == ",", "Missing array separator")
                i = ws(i + 1)
        raise ValueError("JSON route absent: " + repr(route))
    return visit(0, route)


def indent_at(text, start):
    return re.match(r" *", text[text.rfind("\n", 0, start) + 1:start]).group()


def replace_value(text, route, value):
    start, end = span(text, route)
    indent = indent_at(text, start)
    rendered = json.dumps(value, ensure_ascii=False, indent=2).replace("\n", "\n" + indent)
    return text[:start] + rendered + text[end:]


def append_member(text, route, key, value):
    start, end = span(text, route)
    obj = decode(text[start:end])
    require(isinstance(obj, dict) and key not in obj, "Existing/non-object insertion: " + key)
    indent = indent_at(text, start)
    child = indent + "  "
    encoded = json.dumps(value, ensure_ascii=False, indent=2).replace("\n", "\n" + child)
    line = child + json.dumps(key, ensure_ascii=False) + ": " + encoded
    stop = end - 1
    while stop > start and text[stop - 1].isspace():
        stop -= 1
    if obj:
        return text[:stop] + ",\n" + line + text[stop:]
    return text[:start + 1] + "\n" + line + "\n" + indent + text[end - 1:]


def raw_value(text, route):
    a, b = span(text, route)
    return text[a:b]


def child_values(text, route):
    """Index raw immediate values in one pass, without expanding shared work."""
    start, end = span(text, route)
    decoder = json.JSONDecoder()
    opening = text[start]
    require(opening in "{[", "Expected object/array child inventory")
    result = {}
    i, index = start + 1, 0
    while True:
        while i < end and text[i].isspace():
            i += 1
        if text[i] in "}]":
            break
        if opening == "{":
            key, i = decoder.raw_decode(text, i)
            while text[i].isspace():
                i += 1
            require(text[i] == ":", "Bad child object separator")
            i += 1
            while text[i].isspace():
                i += 1
        else:
            key = index
        stop = decoder.raw_decode(text, i)[1]
        require(key not in result, "Duplicate child key")
        result[key] = text[i:stop]
        i, index = stop, index + 1
        while text[i].isspace():
            i += 1
        if text[i] == ",":
            i += 1
        else:
            require(text[i] in "}]", "Bad child separator")
            break
    return result


def check_peer_records(before, after, field="nodes"):
    old, new = decode(before), decode(after)
    require(len(old[field]) == len(new[field]), "Node count changed")
    old_raw, new_raw = child_values(before, [field]), child_values(after, [field])
    for i, (x, y) in enumerate(zip(old[field], new[field])):
        require(x["id"] == y["id"], "Node order or identity changed")
        if x["id"] != ACTION:
            require(old_raw[i] == new_raw[i], "Peer node bytes changed: " + x["id"])


def svg_inventory(raw):
    root = ET.fromstring(raw)
    nodes, edges = {}, {}
    for group in root.iter("{" + SVG + "}g"):
        kind = group.get("class")
        if kind == "node":
            key = group.get("id")
            require(key not in nodes, "Duplicate SVG node")
            nodes[key] = group
        elif kind == "edge":
            key = group.find("{" + SVG + "}title").text
            require(key not in edges, "Duplicate SVG edge")
            edges[key] = group
    return root, nodes, edges


def check_svg(before, after):
    old_root, old, old_edges = svg_inventory(before)
    new_root, new, new_edges = svg_inventory(after)
    require(old.keys() == new.keys() and old_edges.keys() == new_edges.keys(), "SVG topology changed")
    for name in old_edges:
        require(ET.tostring(old_edges[name]) == ET.tostring(new_edges[name]), "Peer arrow changed: " + name)
    for name in old:
        if name != "node-" + ACTION:
            require(ET.tostring(old[name]) == ET.tostring(new[name]), "Peer SVG node changed: " + name)
    for root in (old_root, new_root):
        group = next(g for g in root.iter("{" + SVG + "}g") if g.get("id") == "node-" + ACTION)
        for element in group.iter():
            if element.tag in {"{" + SVG + "}" + t for t in ("ellipse", "polygon", "path")}:
                for key in ("fill", "stroke", "stroke-width"):
                    element.attrib.pop(key, None)
            if element.tag == "{" + SVG + "}a":
                element.attrib.pop("{" + XLINK + "}title", None)
    require(ET.tostring(old_root) == ET.tostring(new_root), "Target geometry or unrelated SVG changed")


def html_data(raw):
    text = raw.decode()
    marker = "const data = "
    require(text.count(marker) == 1, "Unexpected blueprint payload")
    start = text.index(marker) + len(marker)
    end = json.JSONDecoder().raw_decode(text, start)[1]
    return decode(text[start:end])


def validate_acceptance(repo, verification_name, contract_name, contract_hash):
    contract_raw = checked_file(repo, contract_name, contract_hash)
    contract = decode(contract_raw)
    require(contract["schema"] == CONTRACT_SCHEMA and contract["result"] == "accepted"
            and contract["action"] == ACTION and contract["status"] == "conditional"
            and contract["type_encoding"] == TYPE_ENCODING and COMMIT.fullmatch(contract["reviewed_commit"])
            and contract["original_action_sha256"] == ORIGINAL and contract["blueprint_builder_sha256"] == BUILDER
            and contract["remaining_prerequisites"] == PREREQUISITES
            and contract["original_contract_unchanged"] is True
            and isinstance(contract["reviewer"], str) and contract["reviewer"].strip()
            and isinstance(contract["rationale"], str) and contract["rationale"].strip(), "Incomplete independent original-contract acceptance")
    require(contract["verification"]["path"] == verification_name, "Wrong accepted verification")
    verification_raw = checked_file(repo, verification_name, contract["verification"]["sha256"])
    v = decode(verification_raw)
    review = contract["source_review"]
    checked_file(repo, review["path"], review["sha256"])
    require(v["schema"] == RECEIVER_SCHEMA and v["result"] == "original-bytes-and-reviewed-audit-consistent"
            and v["acceptance"] == "no-mathematical-status-change; independent-original-contract-review-required"
            and v["source_commit"] == v["reviewed_commit"] == contract["reviewed_commit"]
            and v["type_encoding"] == TYPE_ENCODING
            and v["fresh_roots"] == sorted(ROOTS) and v["fresh_output_companions"] == 42
            and v["strict_input_stability_attested"] is True
            and v["inherited_namespace_stability_attested"] is True, "Unaccepted original artifact profile")
    source_paths = {m.replace(".", "/") + ".lean" for m in ROOTS}
    require(set(v["source_sha256"]) == source_paths and v["source_sha256"] == contract["source_sha256"]
            and set(v["public_type_sha256"]) == set(HEADS)
            and v["public_type_sha256"] == contract["public_type_sha256"], "Accepted source/type inventories differ")
    for name, digest in v["source_sha256"].items():
        checked_file(repo, name, digest)
    packet = (repo / verification_name).parent
    retained = v["retained_files_sha256"]
    require(isinstance(retained, dict) and len(retained) >= 60 and "verification.json" not in retained, "Missing original retained-file binding")
    for name, digest in retained.items():
        checked_file(packet, name, digest)
    expected = decode(checked_file(packet, "independent-provenance/expected.json", v["expected_sha256"]))
    require(expected["schema"] == "disc-physical-equation-independent-expectations-1da18/v2"
            and expected["reviewed_commit"] == v["reviewed_commit"]
            and expected["type_encoding"] == TYPE_ENCODING, "Wrong immutable source expectations")
    for name, row in expected["files"].items():
        checked_file(repo, name, row["sha256"])
    closure = decode(checked_file(packet, "project-source-closure.json", v["project_source_closure_sha256"]))
    require(isinstance(closure, dict) and len(closure) >= len(ROOTS) and set(ROOTS) <= closure.keys(), "Missing actual project source closure")
    for module, row in closure.items():
        require(row["path"] == module.replace(".", "/") + ".lean", "Project module/path mismatch")
        checked_file(repo, row["path"], row["sha256"])
    public = decode(checked_file(packet, "complete-public-types.json", v["complete_public_types_sha256"]))
    require(set(public) == set(HEADS), "Complete public-type inventory differs")
    for name, row in public.items():
        require(row["type_encoding"] == TYPE_ENCODING and row["type_roundtrip"] is True
                and sha(row["type"].encode()) == v["public_type_sha256"][name], "Complete type changed: " + name)
        require(decode(row["type"])["schema"] == TYPE_ENCODING, "Missing exact DAG type")
    require(sha((repo / "blueprint/build.py").read_bytes()) == BUILDER, "Blueprint builder changed")
    return contract, v


def source_checks(repo):
    checks = []
    for name, module in HEADS.items():
        path = module.replace(".", "/") + ".lean"
        short = name.rsplit(".", 1)[1]
        lines = (repo / path).read_text().splitlines()
        matches = [i + 1 for i, line in enumerate(lines) if re.search(r"\btheorem\s+" + re.escape(short) + r"\b", line)]
        require(len(matches) == 1, "Declaration source location is not unique: " + name)
        checks.append({"path": path, "declaration": name, "line": matches[0], "role": "proof",
                       "materialHypotheses": "The original retained W, datum and literal measured-zero map are kept. Ordinary smoothness is the original closed-strip physical-map hypothesis; no native Strip membership, replacement frame/map, zero preglue residual, finite energy or uniform inverse is assumed. The family consumer retains all faces, all admissible scales and the empty stage. See the independently accepted complete type and original-contract review."})
    return checks


def publish(args):
    repo = Path(args.repo).resolve()
    base = decode(Path(args.base_manifest).read_bytes())
    require(base["schema"] == "disc-physical-equation-metadata-base-1da18/v1" and COMMIT.fullmatch(base["commit"])
            and set(base["files_sha256"]) == BASE_FILES, "Missing exact latest-main metadata binding")
    for name, digest in base["files_sha256"].items():
        checked_file(repo, name, digest)
    contract, verification = validate_acceptance(repo, args.verification, args.contract, args.contract_sha256)
    before = {name: (repo / name).read_bytes() for name in BASE_FILES}
    require({name: sha(raw) for name, raw in before.items()} == base["files_sha256"], "Metadata base drifted during evidence review")
    milestone, catalogue, audit = [decode(before[name]) for name in META]
    original = next(n for n in milestone["nodes"] if n["id"] == ACTION)
    require(original["status"] == "open" and action_digest(original) == ORIGINAL, "Original action changed or already promoted")
    require(next(n for n in catalogue["nodes"] if n["id"] == ACTION) == original, "Catalogue target drift")
    require(audit["activeContracts"][ACTION]["nodeSha256"] == ORIGINAL, "Original source-review binding differs")
    peers = {n["id"]: n for n in milestone["nodes"]}
    require(original["needs"] == PREREQUISITES + ["nonlinear-estimates--disc-physical-coefficients"]
            and peers["nonlinear-estimates--disc-physical-coefficients"]["status"] == "proved"
            and any(peers[n]["status"] != "proved" for n in PREREQUISITES), "Original prerequisite application changed")
    counts = dict(Counter(n["status"] for n in milestone["nodes"]))
    require(audit["statusCounts"] == counts and audit["activeNodeCount"] == len(peers)
            and audit["activeEdgeCount"] == sum(len(n["needs"]) for n in peers.values()), "Current source-audit aggregate differs")
    target = copy.deepcopy(original)
    target["status"] = "conditional"
    target["conditionalOn"] = CONDITIONS
    target["files"] = original["files"] + [p for p in sorted(verification["source_sha256"]) if p not in original["files"]]
    target["evidence"] = ("Conditional on the unchanged coherent correction-family and closed-strip smooth-recovery inputs. "
        "Freshly checked original ordinary and local-S consumers prove the original pointwise Hamiltonian-perturbed Cauchy–Riemann equation "
        "for every face, every 0 < ε ≤ ε_C, and every stage including the empty stage, using the same supplied measured zeros and literal tube maps. "
        "The ordinary proof recovers coordinate smoothness from the actual physical map and uses the full coefficient residual including the preglue centre term. "
        "The local-S case reuses the credited existing regularity theorem. Seven fresh roots, six actual origins, eleven complete exported theorem types "
        "and the exhaustive recursive standard-three axiom audit were independently checked against the original artifact and original action. "
        "Original evidence: " + args.verification + "; independent original-contract acceptance: " + args.contract + ".")
    allowed = {"status", "conditionalOn", "files", "evidence"}
    require({k: v for k, v in target.items() if k not in allowed} == {k: v for k, v in original.items() if k not in allowed}, "Mathematical contract changed")
    texts = {name: before[name].decode() for name in META}
    for name in META[:2]:
        document = decode(texts[name]); idx = next(i for i, n in enumerate(document["nodes"]) if n["id"] == ACTION)
        texts[name] = replace_value(texts[name], ["nodes", idx], target)
        check_peer_records(before[name].decode(), texts[name])
    updated_review = copy.deepcopy(audit["activeContracts"][ACTION])
    require(KEY not in updated_review["reviewBasis"] and KEY not in audit, "Contribution already recorded")
    updated_review["nodeSha256"] = action_digest(target)
    updated_review["reviewBasis"].append(KEY)
    updated_review["sourceChecks"].extend(source_checks(repo))
    texts[META[2]] = replace_value(texts[META[2]], ["activeContracts", ACTION], updated_review)
    for name, digest in sorted(verification["source_sha256"].items()):
        old = audit["sourceSha256"].get(name)
        require(old is None or old == digest, "Conflicting reviewed source fingerprint: " + name)
        if old is None:
            texts[META[2]] = append_member(texts[META[2]], ["sourceSha256"], name, digest)
    after_counts = dict(counts)
    after_counts["open"] -= 1
    after_counts["conditional"] = after_counts.get("conditional", 0) + 1
    texts[META[2]] = replace_value(texts[META[2]], ["statusCounts"], after_counts)
    record = {"actions": [ACTION], "statusChanges": {ACTION: "open -> conditional"},
        "proofSourceCommit": verification["source_commit"], "metadataBaseCommit": base["commit"],
        "verification": args.verification, "verificationSha256": contract["verification"]["sha256"],
        "originalContractAcceptance": args.contract, "originalContractAcceptanceSha256": args.contract_sha256,
        "sourceReview": contract["source_review"], "sourceSha256": verification["source_sha256"],
        "completePublicTypeSha256": verification["public_type_sha256"], "typeEncoding": TYPE_ENCODING,
        "conditionalOn": CONDITIONS, "addedActions": [], "retiredActions": [], "arrowsAdded": 0, "arrowsRemoved": 0,
        "scope": "The original same-family physical equation only. Correction-family existence and smooth recovery remain independent prerequisites. Original statement, assumptions, needs, title, peer records, frozen structure and layout are unchanged. Cache reuse supplies dependency progress; the separately reviewed original strict evidence and contract supply the acceptance boundary."}
    texts[META[2]] = append_member(texts[META[2]], [], KEY, record)
    old_audit, new_audit = audit, decode(texts[META[2]])
    require(set(new_audit) == set(old_audit) | {KEY}, "Unexpected source-audit fields")
    old_fields, new_fields = child_values(before[META[2]].decode(), []), child_values(texts[META[2]], [])
    for key in old_audit:
        if key not in {"activeContracts", "sourceSha256", "statusCounts"}:
            require(old_fields[key] == new_fields[key], "Peer audit field bytes changed: " + key)
    require(set(new_audit["activeContracts"]) == set(old_audit["activeContracts"]), "Audit action inventory changed")
    old_contracts = child_values(before[META[2]].decode(), ["activeContracts"])
    new_contracts = child_values(texts[META[2]], ["activeContracts"])
    for key in old_audit["activeContracts"]:
        if key != ACTION:
            require(old_contracts[key] == new_contracts[key], "Peer review bytes changed: " + key)
    old_fingerprints = child_values(before[META[2]].decode(), ["sourceSha256"])
    new_fingerprints = child_values(texts[META[2]], ["sourceSha256"])
    for key in old_audit["sourceSha256"]:
        require(old_fingerprints[key] == new_fingerprints[key], "Existing source fingerprint bytes changed")
    require(raw_value(before[META[0]].decode(), ["meta"]) == raw_value(texts[META[0]], ["meta"]), "Blueprint header/meta changed")
    require(raw_value(before[META[1]].decode(), ["sourceEvidence"]) == raw_value(texts[META[1]], ["sourceEvidence"]), "Peer catalogue evidence changed")
    if args.check_only:
        print("Evidence and metadata preflight passed; no files changed. Builder, SVG and rendered-payload checks run only during publication.")
        return
    destination = repo / relative(args.report)
    require(destination.resolve().is_relative_to(repo) and not destination.exists(), "Report destination exists or escapes repository")
    for name, digest in base["files_sha256"].items():
        checked_file(repo, name, digest)
    try:
        for name, text in texts.items():
            (repo / name).write_text(text)
        run = subprocess.run([sys.executable, "blueprint/build.py"], cwd=repo, capture_output=True, text=True, timeout=300)
        require(run.returncode == 0, "Unchanged blueprint builder failed:\n" + run.stdout + run.stderr)
        for name in PRESERVE:
            require((repo / name).read_bytes() == before[name], "Preserved builder/layout/archive bytes changed: " + name)
        check_svg(before[RENDER[1]], (repo / RENDER[1]).read_bytes())
        old_html, new_html = html_data(before[RENDER[0]]), html_data((repo / RENDER[0]).read_bytes())
        for data in (old_html, new_html):
            data["nodes"] = [n for n in data["nodes"] if n["id"] != ACTION]
            for key in ("generated", "source_digest"):
                data["meta"].pop(key, None)
        require(old_html == new_html, "Peer rendered payload or page metadata changed")
        report = {"schema": "disc-physical-equation-publication-1da18/v1", "result": "target-only-conditional-update-verified",
            "action": ACTION, "original_action_sha256": ORIGINAL, "updated_action_sha256": action_digest(target),
            "source_commit": verification["source_commit"], "metadata_base_commit": base["commit"],
            "verification": contract["verification"], "contract_acceptance": {"path": args.contract, "sha256": args.contract_sha256},
            "publisher_sha256": sha(Path(__file__).read_bytes()), "blueprint_builder_sha256": BUILDER,
            "status_counts_before": counts, "status_counts_after": after_counts,
            "nodes": len(peers), "edges": audit["activeEdgeCount"], "remaining_prerequisites": PREREQUISITES,
            "files_before_sha256": {n: sha(before[n]) for n in sorted(before)},
            "changed_files_sha256": {n: sha((repo / n).read_bytes()) for n in META + RENDER},
            "preserved_sha256": {n: sha(before[n]) for n in PRESERVE},
            "peer_records_byte_identical": True, "peer_svg_nodes_and_arrows_identical": True,
            "target_geometry_identical": True, "original_contract_unchanged": True,
            "build_stdout": run.stdout, "build_stderr": run.stderr}
        require(destination.resolve().is_relative_to(repo) and not destination.exists(), "Publication report destination changed")
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_text(json.dumps(report, indent=2, ensure_ascii=False, sort_keys=True) + "\n")
        print(json.dumps({"result": report["result"], "counts": after_counts, "nodes": len(peers), "edges": audit["activeEdgeCount"]}))
    except BaseException:
        for name, raw in before.items():
            (repo / name).write_bytes(raw)
        raise


def self_test():
    raw = '{\n  "meta": {"same": "☃"},\n  "nodes": [\n    {"id": "peer", "status": "open", "text": "\\\"same\\\""},\n    {"id": "' + ACTION + '", "status": "open"}\n  ],\n  "extra": {}\n}\n'
    new = replace_value(raw, ["nodes", 1], {"id": ACTION, "status": "conditional", "new": ["a", "b"]})
    check_peer_records(raw, new)
    require(raw_value(raw, ["meta"]) == raw_value(new, ["meta"]), "Fixture peer changed")
    new = append_member(new, ["extra"], "hash", "0" * 64)
    new = append_member(new, ["extra"], "second", {"x": "\n"})
    require(decode(new)["extra"] == {"hash": "0" * 64, "second": {"x": "\n"}}, "Insertion fixture failed")
    for invalid in [lambda: append_member(new, ["extra"], "hash", 0), lambda: span(new, ["missing"]), lambda: check_peer_records(raw, replace_value(new, ["nodes", 0, "status"], "proved"))]:
        try:
            invalid()
        except ValueError:
            pass
        else:
            raise ValueError("Failed to reject metadata mutation fixture")
    print("JSON-span preservation and fail-closed mutation fixtures passed; no acceptance fixtures used.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--repo", default=".")
    parser.add_argument("--base-manifest")
    parser.add_argument("--verification")
    parser.add_argument("--contract")
    parser.add_argument("--contract-sha256")
    parser.add_argument("--report", default="blueprint/evidence/disc-physical-equation-1da18/publication.json")
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    require(all((args.base_manifest, args.verification, args.contract, args.contract_sha256)), "Independent acceptance inputs are required")
    publish(args)


if __name__ == "__main__":
    main()
