#!/usr/bin/env python3
"""Prepare the reviewed target-only continuation-energy publication.

This owned publisher never invokes Lean, downloads evidence, commits, pushes,
moves refs, changes common controls, or runs --freeze/--relayout.  It requires an
already durable, independently accepted exact successful evidence packet.  The
default is a read-only preflight; --apply writes only the bounded blueprint
update and a new owned evidence directory, then runs the unchanged builder.

The raw JSON editing/invariance checks follow the accepted 1da18 publisher.
The bounded frozen-graph update follows the accepted 6c82 and ba51 revisions.
No current compiler acceptance is asserted by this source candidate.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import xml.etree.ElementTree as ET

ACTION = "continuation-maps--breaking-energy-convergence"
KEY = "continuationEnergyConvergence5b52"
ORIGINAL = "2005a4707e96693fc2f293dfa4d7a6bcbc46ea46f89f0eff28ece45410d1e10e"
PREFIX = "JainFirst.Unconditional.ContinuationEnergyConvergence."
OLD_NEEDS = [
    "continuation-maps--breaking-finite-energy",
    "continuation-maps--breaking-physical-jets",
    "capped-weights--continuation-coherent-class-addition",
    "continuation-energy-identity",
    "continuation-energy-identity--end-limits",
]
NEEDS = [
    "continuation-maps--breaking-coherent-corrections",
    "continuation-maps--breaking-physical-equation",
]
CONDITIONS = [
    {
        "node": "continuation-maps--breaking-coherent-corrections",
        "hypothesis": "One fixed original coherent continuation correction family C, with its common neck threshold N, positive decay rate and original exponential correction bound, and the same regional zeros x_{b,R} for every allowed breaking b and every R >= N. Retain C's selected problems, original positive weight delta, literal preglues, retained frames, complete coordinate regions, one-phase slice, boundary tracks and full chord paths. No family, inverse, state or threshold is reselected."
    },
    {
        "node": "continuation-maps--breaking-physical-equation",
        "hypothesis": "For every original state x_{b,R} of that same C and every R >= N, its literal restored tube map satisfies the pointwise physical Floer equation of the original continuation datum K on the open strip, with the same Hamiltonian, almost-complex structure, weight, phase, frames, full endpoints and boundary tracks. Smooth recovery and finite energy of that same map are derived internally by the accepted original universal recovery theorems."
    }
]
ORIGINS = [
    "JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Family",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Paper",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Readout",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2"
]
ROOTS = [
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Audit",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Consumer",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Curvature",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Family",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.FamilyContract",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.FramedEnergyComparison",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Paper",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueBound",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.PreglueEnergy",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.Readout",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.RetainedFamilies",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.SpliceIntegral",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2",
    "JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2"
]

CONTRIBUTION = "ci/lean/contributions/continuation-energy-convergence-20261209-5b52.json"
PRODUCER = "tools/lean/continuation_energy_convergence_evidence_5b52.py"
WORKFLOW = ".github/workflows/continuation-energy-convergence-check-5b52.yml"
SELF = "tools/lean/continuation_energy_convergence_publish_5b52.py"
COMMON = (
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "tools/lean/ci.py", "tools/lean/lean_gate.py", ".github/workflows/lean-ci.yml",
)
META = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/evidence/complete-source-audit.json")
FROZEN = ("blueprint/frozen.json", "blueprint/frozen_layout.json",
          "blueprint/frozen.lock.json")
RENDER = ("blueprint/index.html", "blueprint/dependency_graph.svg")
CONTROL = ("AGENTS.md", "blueprint/build.py", "blueprint/organized_layout.py",
           "blueprint/template.html", "blueprint/layout_areas.json")
CHANGED = set(META + FROZEN + RENDER)
EVIDENCE_PREFIX = "blueprint/evidence/continuation-energy-convergence-5b52/"
SCHEMA = "continuation-energy-convergence-publication-5b52/v1"
ACCEPTANCE_SCHEMA = "continuation-energy-convergence-original-contract-acceptance-5b52/v1"
VERIFICATION_SCHEMA = "continuation-energy-convergence-evidence-verification-5b52/v1"
DURABLE_SCHEMA = "continuation-energy-convergence-durable-evidence-5b52/v1"
HASH = re.compile(r"[0-9a-f]{64}\Z")
COMMIT = re.compile(r"[0-9a-f]{40}\Z")
SVG = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MAX_EVIDENCE = 512 * 1024**2
ET.register_namespace("", SVG)
ET.register_namespace("xlink", XLINK)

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




def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()


def git(repo, *arguments):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0")
    result = subprocess.run(["git", "-C", str(repo), *arguments], env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    require(result.returncode == 0, "Read-only Git command failed: " +
            " ".join(arguments[:3]) + "\n" + result.stderr.decode(errors="replace"))
    return result.stdout


def tree(repo, commit):
    require(COMMIT.fullmatch(commit), "An exact commit SHA is required")
    records = {}
    for entry in git(repo, "ls-tree", "-r", "-z", "--full-tree", commit).split(b"\0"):
        if not entry:
            continue
        header, raw_path = entry.split(b"\t", 1)
        mode, kind, oid = header.decode("ascii").split()
        path = raw_path.decode("utf-8")
        relative(path)
        require(path not in records, "Duplicate Git tree path")
        records[path] = {"mode": mode, "kind": kind, "oid": oid}
    return records


def tracked_bytes(repo, base, entries, path, digest=None):
    relative(path)
    require(path in entries and entries[path]["kind"] == "blob"
            and entries[path]["mode"] in {"100644", "100755"}, "Not a regular tracked file: " + path)
    file = repo / path
    require(file.is_file() and not file.is_symlink()
            and file.resolve().is_relative_to(repo), "Missing, linked or outside tracked file: " + path)
    raw = file.read_bytes()
    require(raw == git(repo, "show", base + ":" + path), "Tracked file differs from exact HEAD: " + path)
    if digest is not None:
        require(isinstance(digest, str) and HASH.fullmatch(digest) and sha(raw) == digest,
                "Tracked identity differs: " + path)
    return raw


def validate_durable(repo, base, entries, contract, verification, report_name, report_hash):
    binding = contract["durable_evidence"]
    require(relative(binding["path"]).startswith(EVIDENCE_PREFIX)
            and relative(report_name).startswith(EVIDENCE_PREFIX),
            "Accepted report/manifest must be durable in the owned evidence directory")
    raw = tracked_bytes(repo, base, entries, binding["path"], binding["sha256"])
    manifest = decode(raw)
    require(manifest["schema"] == DURABLE_SCHEMA
            and manifest["verification_report"] == {"path": report_name, "sha256": report_hash},
            "Durable manifest is not bound to the accepted original evidence report")
    receipt_ref = manifest["blob_receipt"]
    require(relative(receipt_ref["path"]).startswith(EVIDENCE_PREFIX), "Receipt path is outside owned evidence")
    receipt = decode(tracked_bytes(repo, base, entries, receipt_ref["path"], receipt_ref["sha256"]))
    require(receipt["schema"] == "continuation-energy-convergence-blob-receipt-5b52/v1"
            and receipt["status"] == "evidence-verified-review-required-and-unreferenced-blobs-created"
            and receipt["mathematical_acceptance"] is False
            and all(receipt[k] == verification[k] for k in
                    ("proof_head", "source_commit", "integration_base", "receiver_source_commit"))
            and receipt["proof_run_id"] == verification["official_run"]["id"]
            and receipt["proof_run_attempt"] == verification["official_run"]["attempt"]
            and receipt["artifact_id"] == verification["artifact"]["id"]
            and receipt["verification_report"]["sha256"] == report_hash,
            "Durable receiver receipt differs from the exact accepted report/run/artifact")
    expected = receipt["files"]
    fixed_names = {
        "original-artifact.zip", "evidence.tar.gz", "evidence.sha256", "manifest.json",
        "evidence-review.json", "request.json", "official-run.json", "official-artifacts.json",
        "official-artifact.json", "baseline-official-run.json", "baseline-official-artifact.json",
    }
    require(set(expected) == fixed_names | {"readable/" + name for name in verification["readable_files"]}
            and set(manifest["files"]) == set(expected),
            "Durable packet omits original archives, receipt sources or complete readable evidence")
    require(expected["original-artifact.zip"]["sha256"] == verification["artifact"]["zip_sha256"]
            and expected["original-artifact.zip"]["bytes"] == verification["artifact"]["zip_bytes"]
            and expected["evidence.tar.gz"]["sha256"] == verification["artifact"]["inner_tar_sha256"]
            and expected["evidence-review.json"]["sha256"] == report_hash
            and expected["evidence-review.json"]["bytes"] == receipt["verification_report"]["bytes"]
            and expected["official-run.json"]["sha256"] == verification["official_run"]["metadata_sha256"]
            and expected["official-artifact.json"]["sha256"] == verification["artifact"]["metadata_sha256"],
            "Durable original ZIP/tar/report/provider metadata identities differ")
    for name, row in verification["readable_files"].items():
        require(relative(name) == name and "/" not in name, "Readable basename is not flat")
        require(all(expected["readable/" + name][k] == row[k] for k in ("bytes", "sha256")),
                "Readable projection differs from the accepted receiver report")
    total, all_paths, files = 0, set(), {}
    keep = {"readable/audit-public-types.json", "readable/audit-contract-bodies.json",
            "readable/source-snapshot.json", "evidence.sha256", "manifest.json"}
    for name, original in expected.items():
        relative(name)
        row = manifest["files"][name]
        require(row["bytes"] == original["bytes"] and row["sha256"] == original["sha256"]
                and type(row["bytes"]) is int and 0 < row["bytes"] <= MAX_EVIDENCE
                and original["encoding"] == "ordered-binary-parts"
                and isinstance(row["parts"], list)
                and len(row["parts"]) == len(original["parts"]) > 0,
                "Durable whole-file identity differs: " + name)
        total += row["bytes"]
        require(total <= MAX_EVIDENCE, "Complete durable packet exceeds the reviewed total bound")
        digest, offset, chunks = hashlib.sha256(), 0, []
        for index, (part, sealed) in enumerate(zip(row["parts"], original["parts"])):
            path = relative(part["path"])
            require(path.startswith(EVIDENCE_PREFIX) and path not in all_paths
                    and part["index"] == index and part["offset"] == offset
                    and type(part["bytes"]) is int and 0 < part["bytes"] <= 8 * 1024**2
                    and all(part[k] == sealed[k] for k in ("index", "offset", "bytes", "sha256")),
                    "Overlapping, unordered, duplicate or unsealed durable part: " + path)
            all_paths.add(path)
            data = tracked_bytes(repo, base, entries, path, part["sha256"])
            require(len(data) == part["bytes"]
                    and entries[path]["oid"] == sealed["git_blob_sha1"] == sealed["returned_git_blob_sha1"],
                    "Durable part is not the exact receiver-created Git blob: " + path)
            digest.update(data)
            offset += len(data)
            if name in keep:
                chunks.append(data)
        require(offset == row["bytes"] and digest.hexdigest() == row["sha256"],
                "Ordered durable parts do not reconstruct the complete original file: " + name)
        if chunks:
            files[name] = b"".join(chunks)
    require(total == receipt["total_blob_bytes"] and len(all_paths) == receipt["blob_parts"],
            "Durable aggregate differs from the exact receiver publication receipt")
    require(decode(files["readable/source-snapshot.json"]) == verification["source_binding"],
            "Durable source snapshot differs from the accepted report")
    require(files["evidence.sha256"] == (verification["artifact"]["inner_tar_sha256"] +
            "  evidence.tar.gz\n").encode("ascii")
            and sha(files["manifest.json"]) == verification["artifact"]["manifest_sha256"],
            "Original inner checksum or manifest differs from the accepted artifact")
    return {"manifest": binding, "blob_receipt": receipt_ref, "files": len(expected),
            "parts": len(all_paths), "bytes": total,
            "all_original_and_readable_parts_tracked_at_metadata_base": True}, {
                "audit-public-types.json": decode(files["readable/audit-public-types.json"]),
                "audit-contract-bodies.json": decode(files["readable/audit-contract-bodies.json"]),
            }


def import_header(raw):
    """Conservative header reader for the pinned Lean 4.36.0 grammar.

    The authoritative grammar is Lean/Parser/Module/Syntax.lean at v4.36.0:
    optional module/prelude, then [public] [meta] import [all] identifier.
    Nested comments and escaped identifier components are accepted.  We accept
    extra whitespace around dots conservatively; this can reject an addition
    unnecessarily but cannot hide an ordinary valid header import.
    """
    text, position, size = raw.decode("utf-8-sig"), 0, 0
    size = len(text)

    def whitespace():
        nonlocal position
        while position < size:
            if text[position].isspace():
                position += 1
            elif text.startswith("--", position):
                end = text.find("\n", position + 2)
                position = size if end < 0 else end + 1
            elif text.startswith("/-", position):
                position += 2
                depth = 1
                while depth:
                    require(position < size, "Unclosed block comment in checked source header")
                    if text.startswith("/-", position):
                        depth += 1
                        position += 2
                    elif text.startswith("-/", position):
                        depth -= 1
                        position += 2
                    else:
                        position += 1
            else:
                break

    def keyword(word):
        nonlocal position
        whitespace()
        end = position + len(word)
        if text.startswith(word, position) and (end == size or text[end].isspace()
                or text.startswith("--", end) or text.startswith("/-", end)):
            position = end
            return True
        return False

    def component():
        nonlocal position
        whitespace()
        require(position < size, "Missing module identifier in checked source header")
        if text[position] == "«":
            end = text.find("»", position + 1)
            require(end >= 0, "Unclosed escaped module identifier")
            value, position = text[position + 1:end], end + 1
            require(value, "Empty escaped module identifier")
            return value
        start = position
        while position < size and (text[position].isalnum() or text[position] in "_'"
                                   or (ord(text[position]) > 127 and not text[position].isspace()
                                       and text[position] not in "«»")):
            position += 1
        require(position > start, "Unsupported checked source module identifier")
        return text[start:position]

    keyword("module")
    keyword("prelude")
    imports = set()
    while True:
        keyword("public")
        keyword("meta")
        if not keyword("import"):
            break
        keyword("all")
        parts = [component()]
        while True:
            whitespace()
            if position >= size or text[position] != ".":
                break
            position += 1
            parts.append(component())
        name = ".".join(parts)
        imports.add(name)
        imports.add(name.removeprefix("_root_."))
    return imports


def old_header_imports(repo, sources):
    """Read immutable old blobs in one read-only Git batch, without executing Lean."""
    paths = sorted(p for p in sources if p.endswith(".lean"))
    requested = [sources[p]["oid"] for p in paths]
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0")
    run = subprocess.run(["git", "-C", str(repo), "cat-file", "--batch"], env=env,
                         input=("".join(oid + "\n" for oid in requested)).encode("ascii"),
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    require(run.returncode == 0 and len(run.stdout) <= 512 * 1024**2,
            "Checked source-header batch is unavailable or exceeds its conservative bound")
    offset, imports = 0, set()
    for path, oid in zip(paths, requested):
        end = run.stdout.find(b"\n", offset)
        require(end >= 0, "Truncated Git source-header batch")
        header = run.stdout[offset:end].decode("ascii").split()
        require(len(header) == 3 and header[:2] == [oid, "blob"], "Wrong immutable source blob")
        length = int(header[2])
        require(0 <= length <= 16 * 1024**2, "Oversized checked Lean source")
        start, stop = end + 1, end + 1 + length
        require(stop < len(run.stdout) and run.stdout[stop:stop + 1] == b"\n", "Truncated checked source")
        imports.update(import_header(run.stdout[start:stop]))
        offset = stop + 1
    require(offset == len(run.stdout), "Unexpected extra Git source-header records")
    return imports

def validate_acceptance(args, repo, base, entries):
    report_raw = tracked_bytes(repo, base, entries, args.verification, args.verification_sha256)
    contract_raw = tracked_bytes(repo, base, entries, args.acceptance, args.acceptance_sha256)
    v, c = decode(report_raw), decode(contract_raw)
    require(v["schema"] == VERIFICATION_SCHEMA and v["status"] == "evidence-verified-review-required"
            and v["mathematical_acceptance"] is False and v["action"] == ACTION,
            "Receiver report is absent or outside this action")
    require(c["schema"] == ACCEPTANCE_SCHEMA and c["result"] == "accepted"
            and c["mathematical_acceptance"] is True and c["status"] == "conditional"
            and c["action"] == ACTION and c["original_action_sha256"] == ORIGINAL
            and c["remaining_prerequisites"] == NEEDS and c["conditionalOn"] == CONDITIONS
            and c["independent_review"] is True and isinstance(c["reviewer"], str)
            and c["reviewer"].strip() and isinstance(c["rationale"], str) and c["rationale"].strip(),
            "Independent full original-contract acceptance is missing or differs")
    require(c["verification"] == {"path": args.verification, "sha256": args.verification_sha256},
            "Acceptance does not bind the exact durable verification report")
    for key in ("proof_head", "source_commit", "integration_base"):
        require(COMMIT.fullmatch(v[key]) and c[key] == v[key], "Accepted source identity differs: " + key)
    require(c["official_run"] == v["official_run"] and c["artifact"] == v["artifact"],
            "Accepted original run/artifact identity differs")
    require(type(v["official_run"]["id"]) is int and v["official_run"]["id"] > 0
            and type(v["official_run"]["attempt"]) is int and v["official_run"]["attempt"] > 0
            and type(v["artifact"]["id"]) is int and v["artifact"]["id"] > 0,
            "Original hosted run/artifact identity is incomplete")
    for key in ("zip_sha256", "metadata_sha256", "inner_tar_sha256", "manifest_sha256"):
        require(HASH.fullmatch(v["artifact"][key]), "Incomplete original artifact hash: " + key)
    obligations = {
        "original_statement_and_assumptions_preserved": True,
        "same_supplied_family_and_original_weight": True,
        "all_nine_paper_constructors_and_both_signs": True,
        "all_real_necks_and_original_states": True,
        "same_phase_full_endpoints_and_boundary_tracks": True,
        "recovery_and_finite_energy_constructed_internally": True,
        "existentials_are_proofs_about_the_fixed_map": True,
        "physical_equation_is_an_explicit_supplier": True,
        "obsolete_class_area_route_is_not_used": True,
        "no_energy_limit_assumed": True,
        "no_manuscript_error_established": True,
    }
    require(c["original_contract_checks"] == obligations,
            "Independent review does not cover the complete original same-state application")
    review = c["review_document"]
    tracked_bytes(repo, base, entries, review["path"], review["sha256"])
    require(c["publisher_sha256"] == sha(tracked_bytes(repo, base, entries, SELF))
            and set(c["publication_controls_sha256"]) == set(CONTROL),
            "Publication helper or control review is incomplete")
    for name, digest in c["publication_controls_sha256"].items():
        tracked_bytes(repo, base, entries, name, digest)
    binding = v["source_binding"]
    require(all(binding[key] == v[key] for key in ("proof_head", "source_commit", "integration_base")),
            "Inner source binding differs from the hosted evidence identity")
    for field in ("original_action", "compiled_action"):
        require(binding[field]["id"] == ACTION and binding[field]["needs"] == OLD_NEEDS
                and action_digest(binding[field]) == ORIGINAL,
                "Original/compiled action differs from the reviewed unchanged five-input statement")
    source = v["source_commit"]
    parents = git(repo, "rev-list", "--parents", "-n", "1", source).decode().split()
    require(parents == [source, v["integration_base"], v["proof_head"]],
            "Checked source is not the exact accepted two-parent PR integration")
    source_tree = tree(repo, source)
    pins = binding["source_control_sha256"]
    expected_paths = {m.replace(".", "/") + ".lean" for m in ROOTS} | {
        CONTRIBUTION, PRODUCER, WORKFLOW, *COMMON,
    }
    require(set(pins) == expected_paths and c["source_control_sha256"] == pins,
            "Accepted owned-source/control inventory differs")
    for name, digest in pins.items():
        raw = tracked_bytes(repo, base, entries, name, digest)
        require(source_tree.get(name) == entries.get(name)
                and sha(git(repo, "show", source + ":" + name)) == digest,
                "Current owned source/control is not the exact checked merge source: " + name)
    audit = v["exhaustive_audit"]
    types, bodies = audit["public_types"], audit["contract_bodies"]
    heads = binding["required_public_heads"]
    require(len(heads) == 91 and len({row["name"] for row in heads}) == 91
            and {row["module"] for row in heads} == set(ORIGINS)
            and Counter(row["kind"] for row in heads) == Counter({"theorem": 73, "definition": 18})
            and set(types) == {row["name"] for row in heads}
            and set(bodies) == set(binding["expanded_definition_bodies"])
            and len(bodies) == audit["expanded_definition_bodies"] == 18
            and set(audit["origins"]) == set(ORIGINS),
            "Exhaustive audit lost an actual origin, required public type or definition body")
    for row in heads:
        require(types[row["name"]]["module"] == row["module"]
                and types[row["name"]]["kind"] == row["kind"], "Public type ownership/kind differs")
    for name, row in bodies.items():
        require(types[name]["kind"] == row["kind"] == "definition"
                and types[name]["module"] == row["module"], "Expanded body ownership differs")
    totals = audit["totals"]
    require(totals["required_public"] == 91 and totals["required_theorems"] == 73
            and totals["required_definitions"] == 18 and totals["required_inductives"] == 0
            and totals["declarations"] > 91 and set(totals["distinct_axioms"]) <= AXIOMS
            and all(set(row["distinct_axioms"]) <= AXIOMS and row["declarations"] > 0
                    for row in audit["origins"].values()),
            "Exhaustive declaration/axiom census is incomplete")
    require(c["public_type_sha256"] == {name: row["type_sha256"] for name, row in types.items()}
            and c["contract_body_sha256"] == {name: row["body_sha256"] for name, row in bodies.items()},
            "Independent review did not bind every emitted actual type and expanded contract body")
    compiler = v["compiler_evidence"]
    require(compiler["fresh_roots"] == 21 and compiler["fresh_output_companions"] == 126
            and compiler["incremental_command"] ==
                ["lake", "--no-ansi", "--wfail", "build"] + ["+" + m + ":olean" for m in ROOTS],
            "Evidence is not the complete successful fresh 21-root candidate")
    durable, readable = validate_durable(repo, base, entries, c, v,
                                         args.verification, args.verification_sha256)
    require(isinstance(readable["audit-public-types.json"], list)
            and isinstance(readable["audit-contract-bodies.json"], list),
            "Complete actual expression rows are not durable")
    # PINS binds owned files and controls, not the transitive Lean source closure.
    # Every EXISTING project Lean/config source must match the checked merge.
    # Added project modules may be unrelated; prove header noninterference before
    # permitting them. No changed/deleted source can pass this conservative route.
    def selected(path):
        return path.endswith(".lean") or path in COMMON
    old_sources = {p: r for p, r in source_tree.items() if selected(p)}
    new_sources = {p: r for p, r in entries.items() if selected(p)}
    changed = sorted(p for p in old_sources if old_sources[p] != new_sources.get(p))
    require(not changed, "An existing checked-merge project Lean/configuration input changed or "
            "was deleted. Obtain fresh accepted evidence or a separately reviewed complete actual-import "
            "closure comparison; this publisher has no changed-source bypass. Paths: " + ", ".join(changed[:40]))
    additions = sorted(set(new_sources) - set(old_sources))
    allowed_added = re.compile(r"JainFirst/(?:[A-Za-z_][A-Za-z_0-9]*/)*[A-Za-z_][A-Za-z_0-9]*\.lean\Z")
    require(all(allowed_added.fullmatch(p) and new_sources[p]["kind"] == "blob"
                and new_sources[p]["mode"] in {"100644", "100755"} for p in additions),
            "An added source could shadow an external namespace or change locked configuration")
    imports = old_header_imports(repo, old_sources) if additions else set()
    named = {p: p[:-5].replace("/", ".") for p in additions}
    require(not (set(named.values()) & imports),
            "A new source module is named by a checked source import; it is not proved unrelated")
    return c, v, {"mode": "all-existing-project-Lean-and-locked-controls-identical",
                  "checked_merge": source, "metadata_base": base, "existing_entries": len(old_sources),
                  "existing_tree_inventory_sha256": sha(encoded(old_sources)), "changed_or_deleted": [],
                  "added_project_sources": {p: new_sources[p] for p in additions},
                  "added_modules_absent_from_every_checked_project_source_header": True,
                  "checked_header_import_inventory_sha256": sha(encoded(sorted(imports))) if additions else None,
                  "added_external_namespace_or_configuration_files_allowed": False,
                  "not_a_complete_transitive_source_closure_or_fresh_compilation_claim": True}, durable


def walk_layout(node):
    yield node
    for child in node["children"]:
        yield from walk_layout(child)


def layout_inventory(layout):
    nodes, edges, ids = {}, {}, set()
    for element in walk_layout(layout):
        attributes = element["attributes"]
        if "id" in attributes:
            require(attributes["id"] not in ids, "Duplicate frozen SVG identity")
            ids.add(attributes["id"])
        if attributes.get("class") == "node":
            name = attributes["id"]
            require(name.startswith("node-") and name[5:] not in nodes, "Duplicate/unnamed frozen node")
            nodes[name[5:]] = element
        elif attributes.get("class") == "edge":
            titles = [n["text"] for n in element["children"] if n["tag"] == "{" + SVG + "}title"]
            require(len(titles) == 1 and titles[0] not in edges, "Duplicate/unnamed frozen arrow")
            edges[titles[0]] = element
    return nodes, edges, ids


def node_box(node):
    require(not any("transform" in n["attributes"] for n in walk_layout(node)),
            "A transformed node needs separately reviewed routing")
    shapes = [n for n in walk_layout(node) if n["tag"] in
              {"{" + SVG + "}ellipse", "{" + SVG + "}polygon"}]
    require(len(shapes) == 1, "Expected one frozen node boundary")
    shape, a = shapes[0], shapes[0]["attributes"]
    if shape["tag"].endswith("}ellipse"):
        x, y, rx, ry = (float(a[k]) for k in ("cx", "cy", "rx", "ry"))
        result = (x - rx, y - ry, x + rx, y + ry)
    else:
        points = [tuple(map(float, p.split(","))) for p in a["points"].split()]
        require(points and all(len(p) == 2 for p in points), "Invalid frozen polygon")
        result = (min(p[0] for p in points), min(p[1] for p in points),
                  max(p[0] for p in points), max(p[1] for p in points))
    require(all(math.isfinite(v) for v in result) and result[0] < result[2]
            and result[1] < result[3], "Degenerate frozen node boundary")
    return result


def segment_clear(a, b, box, margin=4.0):
    left, top, right, bottom = box
    left, top, right, bottom = left - margin, top - margin, right + margin, bottom + margin
    if a[0] == b[0]:
        return not (left <= a[0] <= right and max(min(a[1], b[1]), top) <= min(max(a[1], b[1]), bottom))
    require(a[1] == b[1], "New route must be axis aligned")
    return not (top <= a[1] <= bottom and max(min(a[0], b[0]), left) <= min(max(a[0], b[0]), right))


def new_edge(source, index, nodes, panels, viewport, existing_ids):
    target = ACTION
    require(panels[source] == panels[target], "New prerequisite left the reviewed common visual panel")
    boxes = {name: node_box(node) for name, node in nodes.items()}
    sl, st, sr, sb = boxes[source]
    tl, tt, tr, tb = boxes[target]
    require((st + sb) / 2 < (tt + tb) / 2 and sb + 20 < tt,
            "New prerequisite is not above the target at the frozen positions")
    sx, tx = (sl + sr) / 2, (tl + tr) / 2
    members = [box for name, box in boxes.items() if panels[name] == panels[target]]
    left, right = min(b[0] for b in members), max(b[2] for b in members)
    route = None
    for margin in (16.0, 32.0, 48.0, 64.0):
        for rail in (left - margin - 8 * index, right + margin + 8 * index):
            for exit_offset in (12.0, 20.0, 28.0):
                target_offset = exit_offset + 8 * index
                points = [(sx, sb + .5), (sx, sb + exit_offset), (rail, sb + exit_offset),
                          (rail, tt - target_offset), (tx, tt - target_offset), (tx, tt - .5)]
                points = [(round(x, 4), round(y, 4)) for x, y in points]
                within = all(viewport[0] + 4 < x < viewport[2] - 4
                             and viewport[1] + 4 < y < viewport[3] - 4 for x, y in points)
                clear = all(segment_clear(a, b, box) for a, b in zip(points, points[1:])
                            for name, box in boxes.items() if name not in {source, target})
                if within and clear:
                    route = points
                    break
            if route is not None:
                break
        if route is not None:
            break
    require(route is not None, "No reviewed-width collision-free route fits the frozen positions; stop for review")
    identifier = "edge-continuation-energy-convergence-5b52-" + ("coherent" if index == 0 else "equation")
    require(identifier not in existing_ids, "Owned arrow identity already exists")
    def number(value):
        return format(value, ".4f").rstrip("0").rstrip(".") or "0"
    def element(tag, attributes=None, text=None):
        return {"tag": "{" + SVG + "}" + tag, "attributes": attributes or {},
                "text": text, "tail": "\n", "children": []}
    path = "M" + " L".join(number(x) + "," + number(y) for x, y in route)
    x, y = route[-1]
    arrow = [(x - 2.1, y - 5.2), (x, y), (x + 2.1, y - 5.2), (x - 2.1, y - 5.2)]
    result = element("g", {"id": identifier, "class": "edge", "opacity": ".72"})
    result["text"], result["tail"] = "\n", "\n\n"
    result["children"] = [
        element("title", text=source + "->" + target),
        element("path", {"fill": "none", "stroke": "#8c98a2", "stroke-width": "0.7", "d": path}),
        element("polygon", {"fill": "#8c98a2", "stroke": "#8c98a2", "stroke-width": "0.7",
                            "points": " ".join(number(x) + "," + number(y) for x, y in arrow)}),
    ]
    return result, route


def replace_array_raw(text, route, children):
    start, end = span(text, route)
    require(text[start] == "[", "Raw subtree replacement expected an array")
    indent = indent_at(text, start)
    value = "[\n" + ",\n".join(indent + "  " + raw for raw in children) + "\n" + indent + "]"
    return text[:start] + value + text[end:]


def bounded_structure(before, nodes, acceptance_path):
    frozen = decode(before[FROZEN[0]])
    live_structure = {"groups": nodes["meta"]["groups"],
                      "nodes": [{k: n[k] for k in ("id", "title", "group", "needs")} for n in nodes["nodes"]]}
    require(frozen == live_structure, "Metadata base disagrees with its frozen mathematical structure")
    index = next(i for i, n in enumerate(frozen["nodes"]) if n["id"] == ACTION)
    require(frozen["nodes"][index]["needs"] == OLD_NEEDS, "Frozen original target inputs differ")
    frozen_text = replace_value(before[FROZEN[0]].decode(), ["nodes", index, "needs"], NEEDS)
    check_peer_records(before[FROZEN[0]].decode(), frozen_text)
    layout_text = before[FROZEN[1]].decode()
    layout = decode(layout_text)
    old_nodes, old_edges, old_ids = layout_inventory(layout)
    require(set(old_nodes) == {n["id"] for n in nodes["nodes"]}, "Frozen node inventory differs")
    expected = {need + "->" + n["id"] for n in nodes["nodes"] for need in n["needs"]}
    require(set(old_edges) == expected, "Frozen arrow inventory differs")
    graph_indices = [i for i, child in enumerate(layout["children"])
                     if child["attributes"].get("class") == "graph"]
    require(len(graph_indices) == 1, "Expected one immutable graph group")
    graph_index = graph_indices[0]
    graph = layout["children"][graph_index]
    direct_nodes = [n for n in graph["children"] if n["attributes"].get("class") == "node"]
    direct_edges = [n for n in graph["children"] if n["attributes"].get("class") == "edge"]
    require(len(direct_nodes) == len(old_nodes) and len(direct_edges) == len(old_edges),
            "Nested node/arrow layout requires a separately reviewed bounded adapter")
    view = list(map(float, layout["attributes"]["viewBox"].split()))
    transform = re.fullmatch(r"translate\(([-+.\d]+)[ ,]+([-+.\d]+)\)", graph["attributes"].get("transform", ""))
    require(len(view) == 4 and transform is not None and all(math.isfinite(v) for v in view),
            "Unknown root viewport transform")
    dx, dy = map(float, transform.groups())
    viewport = (view[0] - dx, view[1] - dy, view[0] + view[2] - dx, view[1] + view[3] - dy)
    areas = decode(before["blueprint/layout_areas.json"])
    panels = {name: panel["id"] for area in areas["areas"] for panel in area["panels"] for name in panel["nodeIds"]}
    require(set(panels) == set(old_nodes), "Visual area/panel inventory differs")
    removed = {need + "->" + ACTION for need in OLD_NEEDS}
    added, routes = [], {}
    for i, source in enumerate(NEEDS):
        edge, route = new_edge(source, i, old_nodes, panels, viewport, old_ids)
        added.append(edge)
        routes[source + "->" + ACTION] = route
    route = ["children", graph_index, "children"]
    raw_children = child_values(layout_text, route)
    survivors = []
    removed_raw = {}
    for i, child in enumerate(graph["children"]):
        title = next((n["text"] for n in child["children"] if n["tag"] == "{" + SVG + "}title"), None)
        if child["attributes"].get("class") == "edge" and title in removed:
            removed_raw[title] = raw_children[i]
        else:
            survivors.append(raw_children[i])
    require(set(removed_raw) == removed, "Original five incoming arrows are absent or duplicated")
    start, _ = span(layout_text, route)
    child_indent = indent_at(layout_text, start) + "  "
    additions_raw = [json.dumps(edge, ensure_ascii=False, indent=2).replace("\n", "\n" + child_indent)
                     for edge in added]
    new_layout_text = replace_array_raw(layout_text, route, survivors + additions_raw)
    new_layout = decode(new_layout_text)
    new_nodes, new_edges, _ = layout_inventory(new_layout)
    add_names = {need + "->" + ACTION for need in NEEDS}
    require(new_nodes == old_nodes and set(new_edges) == ((set(old_edges) - removed) | add_names),
            "Bounded update changed frozen node positions or unrelated topology")
    for name in set(old_edges) - removed:
        require(new_edges[name] == old_edges[name], "Surviving frozen arrow subtree changed: " + name)
    new_raw_children = child_values(new_layout_text, route)
    require(list(new_raw_children.values())[:len(survivors)] == survivors,
            "A surviving raw node, arrow, panel or viewport-child subtree changed")
    normalized = copy.deepcopy(new_layout)
    normalized["children"][graph_index]["children"] = graph["children"]
    require(normalized == layout, "Outer frozen SVG viewport/graph metadata changed")
    lock = decode(before[FROZEN[2]])
    old_count = sum(len(n["needs"]) for n in nodes["nodes"])
    require(lock["nodes"] == len(old_nodes) and lock["edges"] == old_count,
            "Current frozen counts disagree")
    for name, digest in lock["files"].items():
        require("blueprint/" + name in before and sha(before["blueprint/" + name]) == digest,
                "Frozen lock does not bind the exact current structure/layout/areas")
    new_lock = copy.deepcopy(lock)
    new_lock["edges"] = old_count - len(OLD_NEEDS) + len(NEEDS)
    new_lock["files"]["frozen.json"] = sha(frozen_text.encode())
    new_lock["files"]["frozen_layout.json"] = sha(new_layout_text.encode())
    new_lock["reason"] += (
        " Bounded continuation energy-convergence prerequisite correction under the same authorized "
        "formalization/publication task, after independent acceptance of the complete original action: "
        "replace only its five incoming route arrows with the same coherent correction-family and "
        "physical-equation inputs. The direct analytic proof constructs smooth recovery and finite energy "
        "on the fixed original states and avoids the old class-area route. Preserve the original statement, "
        "assumptions, title, every peer record, all node positions, every surviving arrow subtree, areas "
        "and viewport; no freeze/relayout command. Acceptance: " + acceptance_path + ".")
    lock_text = before[FROZEN[2]].decode()
    for field in ("edges", "reason"):
        lock_text = replace_value(lock_text, [field], new_lock[field])
    for name in ("frozen.json", "frozen_layout.json"):
        lock_text = replace_value(lock_text, ["files", name], new_lock["files"][name])
    require(decode(lock_text) == new_lock, "Frozen lock changed outside the reviewed fields")
    return {FROZEN[0]: frozen_text.encode(), FROZEN[1]: new_layout_text.encode(),
            FROZEN[2]: lock_text.encode()}, {
                "nodes": len(old_nodes), "edges_before": old_count, "edges_after": new_lock["edges"],
                "removed": sorted(removed), "added": sorted(add_names), "new_routes": routes,
                "removed_subtrees": {k: decode(v) for k, v in removed_raw.items()},
                "removed_raw_subtree_sha256": {k: sha(v.encode()) for k, v in removed_raw.items()},
                "every_frozen_node_and_surviving_edge_subtree_preserved": True,
                "every_surviving_raw_graph_child_preserved": True,
                "areas_and_viewport_preserved": True,
            }


def source_checks(repo, verification):
    selected = {
        PREFIX + "paperEnergyConvergence_from_equation": "Consumer",
        PREFIX + "PaperEnergyConvergenceFromEquation": "Consumer",
        PREFIX + "negativeFamilyEnergyConvergence_from_equation": "Consumer",
        PREFIX + "positiveFamilyEnergyConvergence_from_equation": "Consumer",
        PREFIX + "NegativeFamilyEnergyConvergence": "FamilyContract",
        PREFIX + "PositiveFamilyEnergyConvergence": "FamilyContract",
        PREFIX + "negative_preglue_tame_energy_tendsto": "PreglueEnergy",
        PREFIX + "positive_preglue_tame_energy_tendsto": "PreglueEnergy",
        PREFIX + "framed_continuationEnergy_sub_tameEnergy_tendsto": "FramedEnergyComparison",
    }
    rows = verification["exhaustive_audit"]["public_types"]
    checks = []
    for name, suffix in selected.items():
        module = PREFIX + suffix
        require(name in rows and rows[name]["module"] == module, "Required actual consumer type is absent")
        path = module.replace(".", "/") + ".lean"
        short = name.rsplit(".", 1)[1]
        declaration = "theorem" if rows[name]["kind"] == "theorem" else "def"
        lines = (repo / path).read_text(encoding="utf-8").splitlines()
        matches = [i + 1 for i, line in enumerate(lines)
                   if re.search(r"\b" + declaration + r"\s+" + re.escape(short) + r"\b", line)]
        require(len(matches) == 1, "Declaration source location is absent or ambiguous: " + name)
        checks.append({
            "path": path, "declaration": name, "line": matches[0],
            "role": "proof" if declaration == "theorem" else "definition",
            "materialHypotheses":
                "The complete actual type/body and its original-contract application were independently accepted. "
                "Keep the same arbitrary supplied coherent family, original positive weight, real neck, regional zero, "
                "literal preglue and restored map, retained frames, one-phase slice, full chord endpoints and boundary tracks. "
                "The physical equation is explicit. Recovery and finite-energy witnesses are constructed on that fixed map; "
                "the off-shell preglue comparison uses the tame quadratic density. No energy limit, class-area identity, "
                "jet-convergence conclusion or replacement family is assumed.",
        })
    return checks


def updated_metadata(args, repo, before, acceptance, verification, compatibility, durable, structural):
    milestone, catalogue, audit = (decode(before[name]) for name in META)
    peers = {n["id"]: n for n in milestone["nodes"]}
    require(len(peers) == len(milestone["nodes"]), "Duplicate active action")
    original = peers[ACTION]
    require(original["status"] == "open" and original["needs"] == OLD_NEEDS
            and action_digest(original) == ORIGINAL, "Original action changed or has already been published")
    candidates = [n for n in catalogue["nodes"] if n["id"] == ACTION]
    require(candidates == [original], "Catalogue target differs from the original active action")
    require(audit["activeContracts"][ACTION]["nodeSha256"] == ORIGINAL
            and KEY not in audit and any(peers[name]["status"] != "proved" for name in NEEDS),
            "Original review changed, contribution already published, or Conditional status needs new review")
    counts = dict(Counter(n["status"] for n in milestone["nodes"]))
    edges = sum(len(n["needs"]) for n in milestone["nodes"])
    require(audit["statusCounts"] == counts and audit["activeNodeCount"] == len(peers)
            and audit["activeEdgeCount"] == edges, "Existing source-audit aggregate differs from the latest graph")
    target = copy.deepcopy(original)
    target["status"], target["needs"], target["conditionalOn"] = "conditional", NEEDS, CONDITIONS
    files = sorted(m.replace(".", "/") + ".lean" for m in ROOTS)
    files += [
        "JainFirst/Unconditional/ContinuationSmoothRecovery/Consumer.lean",
        "JainFirst/Unconditional/ContinuationSmoothRecovery/Paper.lean",
        "JainFirst/Unconditional/ContinuationFiniteEnergy/Paper.lean",
        "JainFirst/Floer/ContinuationEnergy.lean",
    ]
    target["files"] = files
    total = verification["exhaustive_audit"]["totals"]
    target["evidence"] = (
        "Conditional on the same original coherent correction family and its physical-equation supplier. "
        "The complete universal original-state application is proved for all nine paper constructors, both breaking signs "
        "and all real neck lengths tending to infinity. Literal translated exterior tails and exponential splice estimates "
        "give preglue tame-energy convergence; the original positive weighted correction bound yields the ambient L2 "
        "derivative error, and compact quadratic-density comparison transfers energy to the same restored map. "
        "Smooth recovery and finite energy are constructed internally for that map, without reselecting states, frames, "
        "phase, boundary tracks or endpoints. The old class-area/jet-limit route is unnecessary. "
        "The accepted original packet checks 21 fresh roots, 20 implementation origins, "
        + str(total["declarations"]) + " actual-origin declarations, 91 actual public types and 18 expanded definition bodies "
        "with recursive axioms restricted to propext, Classical.choice and Quot.sound. "
        "Original evidence: " + args.verification + "; independent full original-contract acceptance: " +
        args.acceptance + ". No manuscript error is asserted.")
    mutable = {"status", "needs", "conditionalOn", "files", "evidence"}
    require({k: v for k, v in target.items() if k not in mutable} ==
            {k: v for k, v in original.items() if k not in mutable},
            "Original title, statement, assumptions, selected witness or paper assignment changed")
    texts = {name: before[name].decode() for name in META}
    for name in META[:2]:
        document = decode(texts[name])
        index = next(i for i, n in enumerate(document["nodes"]) if n["id"] == ACTION)
        texts[name] = replace_value(texts[name], ["nodes", index], target)
        check_peer_records(before[name].decode(), texts[name])
        old_top, new_top = child_values(before[name].decode(), []), child_values(texts[name], [])
        require(old_top.keys() == new_top.keys(), "Catalogue/metadata top-level inventory changed")
        for key in old_top:
            if key != "nodes":
                require(old_top[key] == new_top[key], "Peer catalogue/metadata field bytes changed: " + key)
    updated_review = copy.deepcopy(audit["activeContracts"][ACTION])
    updated_review["nodeSha256"] = action_digest(target)
    updated_review["reviewBasis"].append(KEY)
    # Preserve the obsolete route's complete old row in the owned publication evidence.
    updated_review["sourceChecks"] = source_checks(repo, verification)
    texts[META[2]] = replace_value(texts[META[2]], ["activeContracts", ACTION], updated_review)
    fingerprints = {name: sha((repo / name).read_bytes()) for name in files}
    accepted_paths = [args.verification, args.acceptance, acceptance["review_document"]["path"],
                      acceptance["durable_evidence"]["path"], durable["blob_receipt"]["path"]]
    fingerprints.update({name: sha((repo / relative(name)).read_bytes()) for name in accepted_paths})
    for name, digest in sorted(fingerprints.items()):
        previous = audit["sourceSha256"].get(name)
        require(previous is None or previous == digest, "A peer-reviewed source fingerprint would be replaced: " + name)
        if previous is None:
            texts[META[2]] = append_member(texts[META[2]], ["sourceSha256"], name, digest)
    after_counts = dict(counts)
    after_counts["open"] -= 1
    after_counts["conditional"] = after_counts.get("conditional", 0) + 1
    texts[META[2]] = replace_value(texts[META[2]], ["statusCounts"], after_counts)
    texts[META[2]] = replace_value(texts[META[2]], ["activeEdgeCount"], edges - 3)
    record = {
        "schema": SCHEMA, "action": ACTION, "status": "conditional",
        "originalNodeSha256": ORIGINAL, "nodeSha256": action_digest(target),
        "proof_head": verification["proof_head"], "source_commit": verification["source_commit"],
        "integration_base": verification["integration_base"], "metadata_base": args.metadata_base,
        "official_run": verification["official_run"], "artifact": verification["artifact"],
        "verification": acceptance["verification"],
        "independentAcceptance": {"path": args.acceptance, "sha256": args.acceptance_sha256},
        "independentReview": acceptance["review_document"], "durableEvidence": durable,
        "sourceControlSha256": verification["source_binding"]["source_control_sha256"],
        "currentSourceCompatibility": compatibility,
        "completePublicTypeSha256": acceptance["public_type_sha256"],
        "expandedContractBodySha256": acceptance["contract_body_sha256"],
        "actualOriginAudit": {"origins": verification["exhaustive_audit"]["origins"], "totals": total},
        "conditionalOn": CONDITIONS, "oldNeeds": OLD_NEEDS, "needs": NEEDS,
        "addedActions": [], "retiredActions": [], "arrowsRemoved": 5, "arrowsAdded": 2,
        "ownedPublicationEvidence": args.output,
        "scope": "Complete original same-state conditional application. The original action statement, "
                 "assumptions and selection quantifiers, all peer records, node positions, surviving arrow "
                 "subtrees, areas and viewport are preserved. No global conjecture or unfinished supplier "
                 "is promoted. The original class-area source row is preserved outside the active route.",
    }
    texts[META[2]] = append_member(texts[META[2]], [], KEY, record)
    old_audit, new_audit = audit, decode(texts[META[2]])
    require(set(new_audit) == set(old_audit) | {KEY}, "Unexpected source-audit fields")
    old_fields, new_fields = child_values(before[META[2]].decode(), []), child_values(texts[META[2]], [])
    for key in old_audit:
        if key not in {"activeContracts", "sourceSha256", "statusCounts", "activeEdgeCount"}:
            require(old_fields[key] == new_fields[key], "Peer source-audit field bytes changed: " + key)
    old_reviews = child_values(before[META[2]].decode(), ["activeContracts"])
    new_reviews = child_values(texts[META[2]], ["activeContracts"])
    require(old_reviews.keys() == new_reviews.keys(), "Peer audit action inventory changed")
    for key in old_reviews:
        if key != ACTION:
            require(old_reviews[key] == new_reviews[key], "Peer source-review row bytes changed: " + key)
    old_hashes = child_values(before[META[2]].decode(), ["sourceSha256"])
    new_hashes = child_values(texts[META[2]], ["sourceSha256"])
    for key in old_hashes:
        require(old_hashes[key] == new_hashes[key], "Existing source fingerprint bytes changed: " + key)
    require(new_audit["activeEdgeCount"] == structural["edges_after"], "Bounded edge counts disagree")
    return {name: text.encode() for name, text in texts.items()}, target, {
        "original_action": original,
        "original_action_sha256": ORIGINAL,
        "original_source_review": audit["activeContracts"][ACTION],
        "original_source_sha256": {p: audit["sourceSha256"][p] for p in original["files"]},
        "status_counts_before": counts, "status_counts_after": after_counts,
    }


def svg_inventory(raw):
    root = ET.fromstring(raw)
    nodes, edges = {}, {}
    for group in root.iter("{" + SVG + "}g"):
        if group.get("class") == "node":
            key = group.get("id")
            require(key not in nodes, "Duplicate rendered node")
            nodes[key] = group
        elif group.get("class") == "edge":
            title = group.find("{" + SVG + "}title")
            require(title is not None and title.text not in edges, "Duplicate/unnamed rendered arrow")
            edges[title.text] = group
    return root, nodes, edges


def check_rendered(before, after):
    old_root, old_nodes, old_edges = svg_inventory(before[RENDER[1]])
    new_root, new_nodes, new_edges = svg_inventory(after[RENDER[1]])
    removed, added = ({p + "->" + ACTION for p in group} for group in (OLD_NEEDS, NEEDS))
    require(old_nodes.keys() == new_nodes.keys()
            and set(new_edges) == ((set(old_edges) - removed) | added), "Rendered topology differs")
    for key in old_nodes:
        if key != "node-" + ACTION:
            require(ET.tostring(old_nodes[key]) == ET.tostring(new_nodes[key]), "Peer rendered node changed: " + key)
    for key in set(old_edges) - removed:
        require(ET.tostring(old_edges[key]) == ET.tostring(new_edges[key]), "Surviving rendered arrow changed: " + key)
    for root, edges, remove in ((old_root, old_edges, removed), (new_root, new_edges, added)):
        parents = {child: parent for parent in root.iter() for child in parent}
        for key in remove:
            parents[edges[key]].remove(edges[key])
        target = next(n for n in root.iter("{" + SVG + "}g") if n.get("id") == "node-" + ACTION)
        for element in target.iter():
            if element.tag in {"{" + SVG + "}" + t for t in ("ellipse", "polygon", "path")}:
                for key in ("fill", "stroke", "stroke-width"):
                    element.attrib.pop(key, None)
            if element.tag == "{" + SVG + "}a":
                element.attrib.pop("{" + XLINK + "}title", None)
        target.attrib.pop("data-inputs-formalized", None)
    require(ET.tostring(old_root) == ET.tostring(new_root),
            "A rendered target position, panel, viewport or unrelated SVG subtree changed")

    def payload(raw):
        text = raw.decode()
        marker = "const data = "
        require(text.count(marker) == 1, "Unexpected blueprint payload")
        start = text.index(marker) + len(marker)
        end = json.JSONDecoder().raw_decode(text, start)[1]
        data = decode(text[start:end])
        data["nodes"] = [n for n in data["nodes"] if n["id"] != ACTION]
        for key in ("generated", "source_digest"):
            data["meta"].pop(key, None)
        return data
    require(payload(before[RENDER[0]]) == payload(after[RENDER[0]]),
            "Peer rendered payload or page metadata changed")


def acceptance_template():
    """Incomplete review form, never an enabled or mathematical acceptance."""
    return {
        "schema": ACCEPTANCE_SCHEMA, "result": "pending-independent-review",
        "mathematical_acceptance": False, "status": "conditional", "action": ACTION,
        "original_action_sha256": ORIGINAL, "remaining_prerequisites": NEEDS,
        "conditionalOn": CONDITIONS, "independent_review": False, "reviewer": "", "rationale": "",
        "proof_head": "", "source_commit": "", "integration_base": "",
        "official_run": {}, "artifact": {},
        "verification": {"path": "", "sha256": ""},
        "review_document": {"path": "", "sha256": ""},
        "durable_evidence": {"path": "", "sha256": ""},
        "publisher_sha256": "", "publication_controls_sha256": {name: "" for name in CONTROL},
        "source_control_sha256": {}, "public_type_sha256": {}, "contract_body_sha256": {},
        "original_contract_checks": {
            "original_statement_and_assumptions_preserved": False,
            "same_supplied_family_and_original_weight": False,
            "all_nine_paper_constructors_and_both_signs": False,
            "all_real_necks_and_original_states": False,
            "same_phase_full_endpoints_and_boundary_tracks": False,
            "recovery_and_finite_energy_constructed_internally": False,
            "existentials_are_proofs_about_the_fixed_map": False,
            "physical_equation_is_an_explicit_supplier": False,
            "obsolete_class_area_route_is_not_used": False,
            "no_energy_limit_assumed": False,
            "no_manuscript_error_established": False,
        },
    }


def dirty_paths(repo):
    tracked = {p.decode() for p in git(repo, "diff", "--name-only", "-z", "HEAD", "--").split(b"\0") if p}
    staged = {p.decode() for p in git(repo, "diff", "--cached", "--name-only", "-z", "--").split(b"\0") if p}
    untracked = {p.decode() for p in git(repo, "ls-files", "--others", "--exclude-standard", "-z").split(b"\0") if p}
    return tracked | staged | untracked


def publish(args):
    repo = Path(args.repo).resolve()
    require(repo.is_dir() and COMMIT.fullmatch(args.metadata_base), "An isolated checkout and exact metadata base are required")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == args.metadata_base,
            "HEAD is not the explicitly reviewed fresh metadata base")
    require(not dirty_paths(repo), "Publication requires a clean isolated checkout")
    base = args.metadata_base
    entries = tree(repo, base)
    require((repo / SELF).resolve() == Path(__file__).resolve(), "Run this exact tracked owned publisher")
    output_name = relative(args.output)
    require(output_name.startswith(EVIDENCE_PREFIX) and output_name != EVIDENCE_PREFIX.rstrip("/"),
            "Publication output must be a new owned evidence subdirectory")
    destination = repo / output_name
    require(not destination.exists() and destination.resolve().is_relative_to(repo),
            "Owned publication evidence directory already exists or escapes the checkout")
    acceptance, verification, compatibility, durable = validate_acceptance(args, repo, base, entries)
    preserve = set(CONTROL + COMMON + (SELF, "blueprint/archive_template.html",
                                      "blueprint/archived.html", "blueprint/bundled.html"))
    base_files = CHANGED | preserve
    before = {name: tracked_bytes(repo, base, entries, name) for name in sorted(base_files)}
    data = decode(before[META[0]])
    frozen_outputs, structural = bounded_structure(before, data, args.acceptance)
    metadata_outputs, target, old = updated_metadata(args, repo, before, acceptance,
                                                    verification, compatibility, durable, structural)
    planned = {**frozen_outputs, **metadata_outputs}
    require(set(planned) == set(META + FROZEN), "Unexpected planned metadata mutation")
    require(sha(Path(__file__).read_bytes()) == acceptance["publisher_sha256"], "Publisher changed during preflight")
    structural["before_sha256"] = {p: sha(before[p]) for p in FROZEN + ("blueprint/layout_areas.json",)}
    structural["after_sha256"] = {p: sha(planned.get(p, before[p])) for p in FROZEN + ("blueprint/layout_areas.json",)}
    report = {
        "schema": SCHEMA, "action": ACTION, "result": "preflight-passed-no-files-written",
        "original_action_sha256": ORIGINAL, "updated_action_sha256": action_digest(target),
        "proof_head": verification["proof_head"], "checked_source_commit": verification["source_commit"],
        "integration_base": verification["integration_base"], "metadata_base": base,
        "official_run": verification["official_run"], "artifact": verification["artifact"],
        "verification": acceptance["verification"],
        "independent_acceptance": {"path": args.acceptance, "sha256": args.acceptance_sha256},
        "independent_review": acceptance["review_document"],
        "publisher_sha256": acceptance["publisher_sha256"],
        "publication_controls_sha256": acceptance["publication_controls_sha256"],
        "source_compatibility": compatibility, "durable_evidence": durable,
        "status_counts_before": old["status_counts_before"], "status_counts_after": old["status_counts_after"],
        "needs_before": OLD_NEEDS, "needs_after": NEEDS, "conditionalOn": CONDITIONS,
        "structural_revision": structural,
        "files_before_sha256": {p: sha(raw) for p, raw in before.items()},
        "planned_metadata_sha256": {p: sha(raw) for p, raw in planned.items()},
        "peer_catalogue_and_source_audit_records_byte_identical": True,
        "frozen_node_positions_surviving_arrow_subtrees_and_viewport_preserved": True,
        "original_statement_assumptions_and_selection_quantifiers_preserved": True,
        "global_conjecture_or_unfinished_supplier_promoted": False,
        "remote_operations": {"commits": 0, "refs": 0, "pushes": 0, "workflow_runs": 0},
    }
    if not args.apply:
        print(json.dumps({"result": report["result"], "action": ACTION, "metadata_base": base,
                          "updated_action_sha256": report["updated_action_sha256"],
                          "planned_metadata_sha256": report["planned_metadata_sha256"],
                          "structural_counts": {k: structural[k] for k in ("nodes", "edges_before", "edges_after")},
                          "remaining_prerequisites": NEEDS}, ensure_ascii=False, sort_keys=True))
        return
    # Recheck every input immediately before reversible writes; never reset a peer checkout.
    require(git(repo, "rev-parse", "HEAD").decode().strip() == base and not dirty_paths(repo),
            "Checkout changed during preflight")
    for name, raw in before.items():
        require((repo / name).read_bytes() == raw, "Metadata/control changed during preflight: " + name)
    owned_names = {"original-action.json", "structural-revision.json", "publication.json", "build.log"}
    expected_new = {output_name + "/" + name for name in owned_names}
    created = False
    try:
        for name, raw in planned.items():
            (repo / name).write_bytes(raw)
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        run = subprocess.run([sys.executable, "-B", "blueprint/build.py"], cwd=repo, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
        require(run.returncode == 0, "Unchanged normal blueprint builder failed:\n" +
                run.stdout.decode(errors="replace") + run.stderr.decode(errors="replace"))
        require(git(repo, "rev-parse", "HEAD").decode().strip() == base, "HEAD changed during publication")
        for name in preserve:
            require((repo / name).read_bytes() == before[name], "Preserved control/archive/area changed: " + name)
        for name, raw in planned.items():
            require((repo / name).read_bytes() == raw, "Builder changed a planned metadata file: " + name)
        after = {name: (repo / name).read_bytes() for name in RENDER}
        check_rendered(before, after)
        require(dirty_paths(repo) == CHANGED, "Complete working-tree diff is not exactly the eight owned metadata/render files")
        report["result"] = "target-only-conditional-publication-verified"
        report["normal_builder"] = {
            "command": [sys.executable, "-B", "blueprint/build.py"], "exit_code": run.returncode,
            "stdout_sha256": sha(run.stdout), "stderr_sha256": sha(run.stderr),
            "freeze_or_relayout_invoked": False,
        }
        report["rendered_peer_records_nodes_and_surviving_arrows_identical"] = True
        report["changed_files_sha256"] = {name: sha((repo / name).read_bytes()) for name in sorted(CHANGED)}
        report["preserved_sha256"] = {name: sha(before[name]) for name in sorted(preserve)}
        destination.mkdir(parents=True, exist_ok=False)
        created = True
        (destination / "original-action.json").write_bytes(encoded(old))
        (destination / "structural-revision.json").write_bytes(encoded(structural))
        (destination / "build.log").write_bytes(run.stdout + b"\n--- stderr ---\n" + run.stderr)
        report["new_evidence_sha256"] = {
            name: sha((destination / name).read_bytes())
            for name in ("original-action.json", "structural-revision.json", "build.log")}
        (destination / "publication.json").write_bytes(encoded(report))
        require(dirty_paths(repo) == CHANGED | expected_new,
                "Complete allowed diff includes an unreviewed addition or mutation")
        require(git(repo, "rev-parse", "HEAD").decode().strip() == base, "HEAD changed before final diff acceptance")
        print(json.dumps({"result": report["result"], "action": ACTION, "metadata_base": base,
                          "report": output_name + "/publication.json",
                          "report_sha256": sha((destination / "publication.json").read_bytes()),
                          "changed_paths": sorted(CHANGED | expected_new)}, ensure_ascii=False, sort_keys=True))
    except BaseException:
        # Restore only this helper's declared outputs. Unexpected peer mutations are
        # reported, never reset, deleted, staged or committed.
        for name in CHANGED:
            (repo / name).write_bytes(before[name])
        for name in ("blueprint/archived.html", "blueprint/bundled.html"):
            (repo / name).write_bytes(before[name])
        if created:
            shutil.rmtree(destination)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--acceptance-template", action="store_true")
    parser.add_argument("--repo", default=".")
    parser.add_argument("--metadata-base")
    parser.add_argument("--verification")
    parser.add_argument("--verification-sha256")
    parser.add_argument("--acceptance")
    parser.add_argument("--acceptance-sha256")
    parser.add_argument("--output")
    parser.add_argument("--apply", action="store_true", help="Write the bounded reviewed update and normal-builder outputs")
    args = parser.parse_args()
    if args.acceptance_template:
        require(not args.apply, "A pending review template cannot authorize mutation")
        print(encoded(acceptance_template()).decode(), end="")
        return
    require(all(getattr(args, name) for name in
                ("metadata_base", "verification", "verification_sha256", "acceptance",
                 "acceptance_sha256", "output")), "Exact accepted identities and a new owned output directory are required")
    publish(args)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError,
            json.JSONDecodeError, ET.ParseError, UnicodeError) as error:
        print(json.dumps({"schema": SCHEMA, "result": "rejected-no-acceptance",
                          "reason": str(error)}, ensure_ascii=False), file=sys.stderr)
        sys.exit(1)
