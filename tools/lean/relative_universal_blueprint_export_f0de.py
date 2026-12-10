#!/usr/bin/env python3
"""INACTIVE candidate: accepted-source blueprint build and immutable-blob export.

The disabled request has no seven-origin acceptance. No preparation or network
write is allowed without complete committed independent acceptance and exact
source bindings. Runs the unchanged ordinary blueprint/build.py without token
environment variables, then exports only eight blueprint files and four owned
receipts. Never runs Lean or creates trees, commits, refs or acceptance statuses.
"""
from __future__ import annotations
import argparse
import base64
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import xml.etree.ElementTree as ET

# Owned, bounded adapter logic. The assembled source also contains the explicitly
# identified peer sealing/transport functions and reviewed geometry helpers.
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/relative-universal-blueprint-publication-f0de"
SELF = "tools/lean/relative_universal_blueprint_export_f0de.py"
WORKFLOW = ".github/workflows/relative-universal-blueprint-publication-f0de.yml"
REQUEST = "ci/lean/relative-universal-blueprint-publication-f0de.json"
ACTION = "continuation-analysis--parameter-universal-onto"
TARGET = ACTION
FREDHOLM = "continuation-analysis--parameter-fredholm"
SECTIONS = "continuation-analysis--parameter-sections"
DATA = "continuation-analysis--parameter-data"
EDGE = FREDHOLM + "->" + ACTION
EVIDENCE_PREFIX = "blueprint/evidence/relative-universal-f0de/"
DIRECTORY = "relative-universal-blueprint-publication-f0de"
REQUEST_SCHEMA = "relative-universal-blueprint-publication-request-f0de/v1"
INVENTORY_SCHEMA = "relative-universal-blueprint-export-plan-f0de/v1"
RECEIPT_SCHEMA = "relative-universal-blueprint-export-receipt-f0de/v1"
ACCEPTANCE_SCHEMA = "relative-universal-seven-origin-publication-acceptance-f0de/v1"
REPORT_SCHEMA = "relative-universal-blueprint-publication-f0de/v1"
CHECKPOINT = "3278820b8d22a12daf991cc7aef7303696b3ac4b"
CHECKPOINT_DIR = "docs/validation/relative-universal-f0de/checkpoint-20261210/"
REFERENCE_FILES = {
    "reference": (CHECKPOINT_DIR + "integration-candidate-f37fedbb/reference-d855-local-objects.json",
                  "f82bbda253fbc1d7300924fe99d84ca24cd51eb5d62993b8c95e0068b42cd865"),
    "proposal": (CHECKPOINT_DIR + "integration-candidate-f37fedbb/metadata-proposal.json",
                 "4e43089fb4e73d4bf0197f3aef8525fb566db4d0d260db19717a7c75add16c46"),
    "mapping": (CHECKPOINT_DIR + "integration-candidate-f37fedbb/source-audit-target-pending-0ef.json",
                "5feb827f95eb29c3832f832a8945b5a86c9e21fd7e22ac76cc3aab703ba2bb33"),
    "reconstruction": (CHECKPOINT_DIR + "integration-f37/reconstruction-manifest.json",
                       "1c3244fdcdba5a72e8e14dc8e185eebf426ba3f0e4fca654c96ef22b87b30342"),
}
BUILDER_SHA256 = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
META = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/evidence/complete-source-audit.json")
FROZEN = ("blueprint/frozen.json", "blueprint/frozen_layout.json", "blueprint/frozen.lock.json")
RENDER = ("blueprint/index.html", "blueprint/dependency_graph.svg")
CHANGED = META + FROZEN + RENDER
OWNED = ("original-action.json", "structural-revision.json", "publication.json", "build.txt")
PRESERVE = ("blueprint/build.py", "blueprint/organized_layout.py", "blueprint/layout_areas.json",
            "blueprint/template.html", "blueprint/archive_template.html",
            "blueprint/archived.html", "blueprint/bundled.html", "AGENTS.md")
COMMON = ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
          "tools/lean/ci.py", "tools/lean/lean_gate.py")
MAX_REQUEST = 1024**2
MAX_JSON = 8 * 1024**2
MAX_FILE = 64 * 1024**2
MAX_TOTAL = 128 * 1024**2
SVG = "http://www.w3.org/2000/svg"



def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()

def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def decode(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))

def hex_hash(value, length=64):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(length) + "}", value) is not None \
        and value != "0" * length

def relative(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Invalid repository-relative path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
            and name != ".", "Unsafe repository-relative path")
    return name

def plain_file(root, name, limit):
    path = root / relative(name)
    require(path.resolve().is_relative_to(root.resolve()), "File escapes its declared directory")
    for entry in (path, *path.parents):
        require(not entry.is_symlink(), "Symbolic links are not accepted")
        if entry == root:
            break
    require(path.is_file() and stat.S_ISREG(path.stat().st_mode)
            and path.stat().st_size <= limit, "Missing, nonregular or oversized file: " + name)
    return path

def record(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob_sha1": hashlib.sha1(
                b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo, stderr=subprocess.PIPE)

def tree_record(repo, commit, name):
    raw = git(repo, "ls-tree", "-z", commit, "--", relative(name))
    rows = [entry for entry in raw.split(b"\0") if entry]
    require(len(rows) == 1, "Tracked file is absent or ambiguous: " + name)
    header, actual = rows[0].split(b"\t", 1)
    mode, kind, oid = header.decode().split()
    require(actual.decode() == name and mode == "100644" and kind == "blob"
            and hex_hash(oid, 40), "Tracked file has an unexpected kind or mode: " + name)
    return {"mode": mode, "kind": kind, "git_blob_sha1": oid}

def tracked(repo, commit, name, digest=None, limit=MAX_JSON):
    entry = tree_record(repo, commit, name)
    path = plain_file(repo, name, limit)
    raw = path.read_bytes()
    require(raw == git(repo, "show", commit + ":" + name)
            and record(raw)["git_blob_sha1"] == entry["git_blob_sha1"],
            "Working file differs from the exact committed object: " + name)
    require(digest is None or sha(raw) == digest, "Reviewed file hash differs: " + name)
    return raw

def changed_paths(repo):
    require(not git(repo, "diff", "--cached", "--name-only", "-z"),
            "The controller may not stage files")
    changed = {p.decode() for p in git(repo, "diff", "--name-only", "--no-renames", "-z",
                                      "HEAD", "--").split(b"\0") if p}
    untracked = {p.decode() for p in git(repo, "ls-files", "--others", "--exclude-standard",
                                        "-z").split(b"\0") if p}
    ignored = {p.decode() for p in git(repo, "ls-files", "--others", "--ignored",
                                      "--exclude-standard", "-z").split(b"\0") if p}
    require(not ignored, "Ignored working files are outside the clean publication scope")
    return changed | untracked

def refs_digest(repo):
    return sha(git(repo, "for-each-ref", "--format=%(refname)%00%(objectname)"))

def workspace(repo, create=False):
    raw = os.environ.get("RUNNER_TEMP", "")
    require(raw and Path(raw).is_absolute(), "Hosted temporary directory is absent")
    root = Path(raw)
    require(root.is_dir() and not root.is_symlink()
            and not root.resolve().is_relative_to(repo), "Temporary evidence must remain outside the checkout")
    name = DIRECTORY + "-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"]
    result = root / name
    if create:
        result.mkdir(mode=0o700, exist_ok=False)
    require(result.is_dir() and not result.is_symlink(), "Controller evidence directory is absent or linked")
    return result

def write_new(directory, name, value):
    raw = value if isinstance(value, bytes) else encoded(value)
    require(len(raw) <= MAX_JSON, "Controller receipt/log exceeds its fixed bound")
    with (directory / name).open("xb") as stream:
        stream.write(raw)

def file_record(path):
    size = path.stat().st_size
    require(size <= MAX_FILE, "Publication file exceeds the 64 MiB whole-blob bound")
    h, g = hashlib.sha256(), hashlib.sha1()
    g.update(b"blob " + str(size).encode() + b"\0")
    total = 0
    with path.open("rb") as stream:
        while raw := stream.read(1024**2):
            total += len(raw)
            require(total <= size, "Publication file grew while sealing")
            h.update(raw)
            g.update(raw)
    require(total == size and path.stat().st_size == size, "Publication file changed while sealing")
    return {"mode": "100644", "bytes": size, "sha256": h.hexdigest(),
            "git_blob_sha1": g.hexdigest(), "encoding": "one-complete-git-blob"}

def groups(layout):
    nodes, edges = {}, {}

    def walk(element):
        kind = element.get("attributes", {}).get("class")
        if kind in {"node", "edge"}:
            title = next(c.get("text") for c in element.get("children", [])
                         if c["tag"].split("}")[-1] == "title")
            destination = nodes if kind == "node" else edges
            assert title not in destination
            destination[title] = element
        for child in element.get("children", []):
            walk(child)

    walk(layout)
    return nodes, edges

def strip_groups(layout):
    result = copy.deepcopy(layout)

    def walk(element):
        element["children"] = [c for c in element.get("children", [])
                               if c.get("attributes", {}).get("class") not in {"node", "edge"}]
        for child in element["children"]:
            walk(child)

    walk(result)
    return result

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

EXPECTED_OWNERS = ['JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
 'JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
 'JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity',
 'JainFirst.Unconditional.RelativeContinuationUniversal.Section',
 'JainFirst.Unconditional.RelativeContinuationUniversal.Actual',
 'JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm',
 'JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients']

EXPECTED_REQUIRED = {'JainFirst.Pairwise.NativeRelativeContinuationUniversal.translatedDirectionSupport': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                       'definition'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.isCompact_translatedDirectionSupport': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                 'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.translatedDirectionSupport_subset_strip': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                    'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.mem_translatedDirectionSupport_of_core': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                   'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.effectiveDirection_eq_zero_off_support': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                   'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_effectiveHamiltonianDirection_mem_closure_range': ('JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections',
                                                                                                                   'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.fderiv_apply_of_affine_line': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                       'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.translatedData_parameter_line': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                         'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.translatedData_residual_parameter_line': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                                  'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.fderiv_neckGauge_relativeDirection': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                              'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.differentiableAt_neckGaugeResidual_of_coefficients': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                                              'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.parameterBlock_relative_readout': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                           'theorem'),
 'JainFirst.Unconditional.RelativeContinuationUniversal.parameterBlock_relative_readout_of_spatialCoefficients': ('JainFirst.Unconditional.RelativeContinuationUniversal.ParameterDerivative',
                                                                                                                  'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_relativeContinuation_derivative': ('JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity',
                                                                                                       'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_joint_of_relative': ('JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity',
                                                                                         'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.surjective_joint_fderiv_of_relative': ('JainFirst.Unconditional.RelativeContinuationUniversal.Surjectivity',
                                                                                                'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.moving_section_surjective_of_fredholm': ('JainFirst.Unconditional.RelativeContinuationUniversal.Section',
                                                                                                  'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_fredholm': ('JainFirst.Unconditional.RelativeContinuationUniversal.Actual',
                                                                                                           'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.isFredholm_of_coprod_finiteDimensional': ('JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm',
                                                                                                   'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.retained_moving_section_surjective_of_geometricFredholm': ('JainFirst.Unconditional.RelativeContinuationUniversal.GeometricFredholm',
                                                                                                                    'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                            'inductive'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                                       'definition'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.section_onto_of_geometricFredholm': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                                                              'theorem'),
 'JainFirst.Pairwise.NativeRelativeContinuationUniversal.exists_retained_coefficientPacket_native_and_conditionalOnto': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                                                         'theorem')}

EXPECTED_SUPPLEMENTAL = {'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.mk': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                               'constructor')}

EXPECTED_DEFINITION_BODIES = {'JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket.sectionMap': ('JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients',
                                                                                                       'definition')}


def request_template():
    return {
        "schema": REQUEST_SCHEMA, "enabled": False, "repository": REPOSITORY,
        "branch": BRANCH, "action": ACTION, "checkpoint": CHECKPOINT,
        "controller_parent": None, "helper_sha256": None, "workflow_sha256": None,
        "baseline": {"commit": None, "tree": None,
                     "predecessor_contract_sha256": {DATA: None, SECTIONS: None, FREDHOLM: None}},
        "proof": {"commit": "d2755c0c92e57565419fd87610e7736228d4597c",
                  "tree": "24709530f94bfb27567c09c48598bea166ccfa30"},
        "acceptance": None, "verification": None, "source_mapping": None, "geometry": None,
        "output": EVIDENCE_PREFIX + "publication-seven-origin",
    }


def exact_keys(value, names, message):
    require(type(value) is dict and set(value) == set(names), message)


def binding(value):
    exact_keys(value, ("path", "sha256"), "Exact committed evidence binding is required")
    name = relative(value["path"])
    require(hex_hash(value["sha256"]) and
            (name.startswith("docs/validation/relative-universal-f0de/") or
             name.startswith(EVIDENCE_PREFIX)), "Evidence binding is outside the owned lane")
    return name


def request_guard(repo):
    request = decode(plain_file(repo, REQUEST, MAX_REQUEST).read_bytes())
    exact_keys(request, request_template(), "Unexpected publication request fields")
    require(request["enabled"] is True,
            "Disabled: actual complete seven-origin acceptance and final review are unavailable")
    for key, value in {"schema": REQUEST_SCHEMA, "repository": REPOSITORY,
                       "branch": BRANCH, "action": ACTION, "checkpoint": CHECKPOINT}.items():
        require(type(request[key]) is type(value) and request[key] == value,
                "Publication request scope differs: " + key)
    require(hex_hash(request["controller_parent"], 40), "Exact controller parent is required")
    for key in ("helper_sha256", "workflow_sha256"):
        require(hex_hash(request[key]), "Exact reviewed control hash is required: " + key)
    for key in ("baseline", "proof"):
        fields = ("commit", "tree", "predecessor_contract_sha256") if key == "baseline" else ("commit", "tree")
        exact_keys(request[key], fields, "Exact source commit, tree and baseline contracts are required")
        require(all(hex_hash(request[key][x], 40) for x in ("commit", "tree")),
                "Invalid immutable source identity: " + key)
    predecessors = request["baseline"]["predecessor_contract_sha256"]
    exact_keys(predecessors, (DATA, SECTIONS, FREDHOLM), "All three complete predecessor contracts are required")
    require(all(hex_hash(value) for value in predecessors.values()),
            "Each complete predecessor record requires its independently reviewed SHA256")
    binding(request["acceptance"])
    binding(request["verification"])
    binding(request["source_mapping"])
    binding(request["geometry"])
    output = relative(request["output"])
    require(re.fullmatch(re.escape(EVIDENCE_PREFIX) + r"[A-Za-z0-9][A-Za-z0-9._-]*", output)
            is not None, "Output must be one new owned evidence subdirectory")
    require(all(not request[key]["path"].startswith(output + "/")
                for key in ("acceptance", "verification", "source_mapping", "geometry")),
            "Reviewed inputs cannot be generated publication outputs")
    return request


def entries(repo, commit):
    result = {}
    for row in git(repo, "ls-tree", "-r", "-z", commit).split(b"\0"):
        if not row:
            continue
        header, name = row.split(b"\t", 1)
        mode, kind, oid = header.decode().split()
        path = relative(name.decode())
        require(path not in result and hex_hash(oid, 40), "Malformed recursive Git tree")
        result[path] = (mode, kind, oid)
    return result


def owned_source_path(name, reconstruction):
    return name in reconstruction["allowed_owned_paths"] or any(
        name.startswith(prefix) for prefix in reconstruction["allowed_owned_prefixes"])


def evidence_input(repo, head, parent, row, limit=MAX_JSON):
    name = binding(row)
    require(tree_record(repo, head, name) == tree_record(repo, parent, name),
            "Accepted evidence must predate controller activation: " + name)
    return tracked(repo, head, name, row["sha256"], limit)


def bind_current_mapping(repo, request, head, references):
    original = references["mapping"]
    current = decode(evidence_input(repo, head, request["controller_parent"], request["source_mapping"]))
    require(current.get("schema") == original["schema"] and current.get("target") == ACTION
            and current.get("proof_acceptance") is False and
            current.get("sourceCommit") == request["proof"]["commit"] and
            current.get("sourceTree") == request["proof"]["tree"] and
            current.get("originalTargetEntry") == original["originalTargetEntry"] and
            set(current.get("sourceSha256Additions", {})) == set(original["sourceSha256Additions"]),
            "Final reviewed source mapping must bind the exact current proof and original action")
    # Refresh source identities/line locators after a reviewed compiler repair;
    # do not authorize any different mathematical hypothesis or section witness.
    def contract(value):
        if isinstance(value, dict):
            return {k: contract(v) for k, v in value.items()
                    if k not in {"line", "sourceGitBlob", "sourceSha256", "visibilityCheck"}}
        if isinstance(value, list):
            return [contract(x) for x in value]
        return value
    old = original["targetEntry"]["sourceChecks"]
    new = current.get("targetEntry", {}).get("sourceChecks")
    require(type(new) is list and len(new) == 10 and contract(new) == contract(old),
            "Current source mapping changes the original mathematical deductions or witness boundary")
    require([(x["path"], x["declaration"], x["line"]) for x in new[:3]] ==
            [(x["path"], x["declaration"], x["line"]) for x in old[:3]],
            "Original input/background source checks changed")
    references["mapping"] = current


def bind_current_geometry(repo, request, head, references):
    geometry = decode(evidence_input(repo, head, request["controller_parent"], request["geometry"]))
    historical = references["reference"]
    require(geometry.get("schema") == "relative-universal-reviewed-local-geometry-f0de/v1"
            and geometry.get("action") == ACTION and geometry.get("fredholm") == FREDHOLM
            and geometry.get("baseline") == {k: request["baseline"][k] for k in ("commit", "tree")}
            and geometry.get("proof_acceptance") is False,
            "Reviewed local geometry must bind the exact current baseline and original action")
    require(geometry.get("node_groups") == historical["node_groups"],
            "Current target/Fredholm geometry needs a new bounded source review")
    capsule = geometry.get("replay_capsule", {})
    old_capsule = historical["replay_capsule"]
    require(capsule.get("node_replacements") == old_capsule["node_replacements"]
            and set(capsule.get("new_edges", {})) == {EDGE},
            "Only the original reviewed target offset and Fredholm edge are authorized")
    added = capsule["new_edges"][EDGE]
    edge_id = added.get("attributes", {}).get("id")
    require(type(edge_id) is str and re.fullmatch(
            r"edge-relative-universal-geometric-fredholm-f0de(?:-[A-Za-z0-9]+)*", edge_id) is not None,
            "The reviewed new edge needs its own exact scoped SVG identity")
    expected = copy.deepcopy(old_capsule["new_edges"][EDGE])
    expected["attributes"]["id"] = edge_id
    require(added == expected, "The reviewed Fredholm edge geometry changed")
    incident = geometry.get("incident_edge_groups", {})
    require(type(incident) is dict and incident and all(ACTION in key.split("->") for key in incident)
            and set(capsule.get("edge_replacements", {})) == set(incident),
            "The reviewed current incident routes need complete exact replacements")
    # Incoming prerequisite routes are unchanged; current outgoing routes may
    # replace a pruned historical parent, but only the separately reviewed file
    # can authorize their precise prefix repairs and preserved composed suffixes.
    incoming = {key for key in historical["incident_edge_groups"] if key.endswith("->" + ACTION)}
    require({key for key in incident if key.endswith("->" + ACTION)} == incoming and
            all(incident[key] == historical["incident_edge_groups"][key] and
                capsule["edge_replacements"][key] == old_capsule["edge_replacements"][key]
                for key in incoming), "Original incoming prerequisite routes changed")
    references["geometry"] = geometry


def acceptance_guard(repo, request, head, references):
    parent = request["controller_parent"]
    raw = evidence_input(repo, head, parent, request["acceptance"])
    accepted = decode(raw)
    expected = ("schema", "result", "proof_acceptance", "independent_review_completed",
                "action", "original_action_sha256", "baseline", "proof", "source_mapping", "geometry", "run", "artifact",
                "source_sha256", "dag_readback", "build_readback", "independent_review",
                "original_zip", "evidence_text")
    exact_keys(accepted, expected, "Complete accepted seven-origin publication binding is required")
    require(accepted["schema"] == ACCEPTANCE_SCHEMA and
            accepted["result"] == "accepted-conditional" and accepted["proof_acceptance"] is True and
            accepted["independent_review_completed"] is True and accepted["action"] == ACTION,
            "Actual independent seven-origin acceptance is required; source review is insufficient")
    mapping, reference = references["mapping"], references["reference"]
    require(accepted["baseline"] == request["baseline"] and
            accepted["source_mapping"] == request["source_mapping"] and
            accepted["geometry"] == request["geometry"],
            "Final independent review must bind the exact baseline contracts, source mapping and local geometry")
    require(accepted["build_readback"] == request["verification"],
            "Successful build readback differs from the exact publication request")
    require(accepted["proof"] == request["proof"] and
            request["proof"]["commit"] == mapping["sourceCommit"] and
            request["proof"]["tree"] == mapping["sourceTree"],
            "The accepted proof differs from the exact pending source mapping")
    require(accepted["original_action_sha256"] == action_digest(reference["target"]) ==
            mapping["originalTargetEntry"]["nodeSha256"], "The original action contract differs")
    require(accepted["source_sha256"] == mapping["sourceSha256Additions"] and
            len(accepted["source_sha256"]) == 8, "Complete owned source binding differs")
    for name, digest in accepted["source_sha256"].items():
        require(hex_hash(digest) and sha(tracked(repo, head, name)) == digest,
                "Actual accepted source bytes changed: " + name)
    exact_keys(accepted["run"], ("id", "attempt", "head_sha", "conclusion"), "Run identity is incomplete")
    require(all(type(accepted["run"][k]) is int and accepted["run"][k] > 0 for k in ("id", "attempt"))
            and accepted["run"]["head_sha"] == request["proof"]["commit"]
            and accepted["run"]["conclusion"] == "success", "An actual successful exact-source run is required")
    exact_keys(accepted["artifact"], ("id", "bytes", "zip_sha256", "tar_sha256"),
               "Original artifact identity is incomplete")
    require(all(type(accepted["artifact"][k]) is int and accepted["artifact"][k] > 0
                for k in ("id", "bytes")) and
            all(hex_hash(accepted["artifact"][k]) for k in ("zip_sha256", "tar_sha256")),
            "Invalid original artifact identity")
    require(accepted["original_zip"]["sha256"] == accepted["artifact"]["zip_sha256"],
            "Durable original ZIP is not the accepted artifact")
    original_zip = evidence_input(repo, head, parent, accepted["original_zip"], MAX_FILE)
    require(len(original_zip) == accepted["artifact"]["bytes"], "Durable original ZIP size differs")
    dag = decode(evidence_input(repo, head, parent, accepted["dag_readback"]))
    evidence_input(repo, head, parent, accepted["build_readback"])
    require(evidence_input(repo, head, parent, accepted["independent_review"]),
            "Independent original-contract/evidence review is empty")
    require(dag.get("schema") == "independent-relative-universal-dag-readback-v2" and
            dag.get("representation_and_accounting_verified") is True and
            dag.get("proof_acceptance") is False,
            "The actual strict V2 representation readback is missing")
    audit_path = "JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean"
    require(dag.get("audit_source_sha256") == accepted["source_sha256"][audit_path]
            and hex_hash(dag.get("complete_log_sha256")), "Actual Audit source/log binding differs")
    roles = dag.get("payload_role_counts", {})
    require(roles == {"required_type": 24, "supplemental_type": 1, "definition_body": 1}
            and all(type(x) is int for x in roles.values()), "Actual 24+1+1 coverage is missing")
    origins = dag.get("origins", [])
    require([x.get("module") for x in origins] == EXPECTED_OWNERS,
            "Actual seven-origin inventory differs")
    payloads = dag.get("payloads", [])
    require(len(payloads) == 26 and all(type(x.get("payload")) is int for x in payloads)
            and [x.get("payload") for x in payloads] == list(range(26)),
            "Actual complete unique payload inventory is missing")
    for role, wanted in (("required_type", EXPECTED_REQUIRED),
                         ("supplemental_type", EXPECTED_SUPPLEMENTAL),
                         ("definition_body", EXPECTED_DEFINITION_BODIES)):
        rows = [x for x in payloads if x.get("role") == role]
        require(len(rows) == len(wanted) and {x.get("name"): x.get("module") for x in rows} ==
                {name: owner for name, (owner, _) in wanted.items()}, "Actual payload names/owners differ")
    summary = dag.get("summary", {})
    expected_counts = {"serialized_required_types": 24, "serialized_supplemental_types": 1,
                       "serialized_definition_bodies": 1, "serialized_payloads": 26,
                       "origins": 7, "required_public": 24, "supplemental_types": 1,
                       "definition_bodies": 1}
    require(all(type(summary.get(k)) is int and summary[k] == n for k, n in expected_counts.items())
            and summary.get("expression_schema") == "relative-universal-kernel-expr-dag-metadata-free-v2"
            and set(summary.get("distinct_axioms", [])) <= {"propext", "Classical.choice", "Quot.sound"},
            "Complete actual Audit summary is absent or has disallowed axioms")
    text = accepted["evidence_text"]
    require(type(text) is str and len(text.strip()) >= 64 and not text.startswith("DRAFT ONLY"),
            "Final independently reviewed evidence text is required")
    for key in ("original_zip", "dag_readback", "build_readback", "independent_review"):
        require(not accepted[key]["path"].startswith(request["output"] + "/"),
                "Accepted inputs cannot be publication outputs")
    return accepted


def context_guard(repo, request):
    require(__debug__, "Python -O is forbidden")
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    expected = {"GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": REPOSITORY,
                "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH,
                "GITHUB_SHA": head, "GITHUB_WORKFLOW_SHA": head,
                "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH}
    require(all(os.environ.get(k) == v for k, v in expected.items()),
            "Controller is outside its exact isolated hosted context")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(re.fullmatch(r"[1-9][0-9]*", os.environ.get(key, "")) is not None,
                "Hosted controller run identity is absent")
    require(Path(__file__).resolve() == repo / SELF, "Run the exact tracked adapter")
    parent = request["controller_parent"]
    require(git(repo, "rev-list", "--parents", "-n", "1", head).decode().split() == [head, parent],
            "Activation must have the exact single reviewed parent")
    changed = git(repo, "diff-tree", "--no-commit-id", "--name-status", "--no-renames",
                  "-r", "-z", parent, head).split(b"\0")
    require(changed[-1] == b"" and len(changed) % 2 == 1, "Malformed activation diff")
    statuses, names = changed[:-1:2], [x.decode() for x in changed[1:-1:2]]
    require(all(x in (b"A", b"M") for x in statuses) and len(names) == len(set(names))
            and REQUEST in names and set(names) <= {SELF, WORKFLOW, REQUEST},
            "Activation changed more than the three isolated controller files")
    controls = {name: record(tracked(repo, head, name, digest)) for name, digest in
                ((SELF, request["helper_sha256"]), (WORKFLOW, request["workflow_sha256"]), (REQUEST, None))}
    references = {}
    for key, (name, digest) in REFERENCE_FILES.items():
        require(tree_record(repo, CHECKPOINT, name) == tree_record(repo, head, name) ==
                tree_record(repo, parent, name), "Branch-backed reference changed: " + name)
        references[key] = decode(tracked(repo, head, name, digest))
    bind_current_mapping(repo, request, head, references)
    bind_current_geometry(repo, request, head, references)
    reconstruction = references["reconstruction"]
    require(reconstruction["builder_sha256"] == BUILDER_SHA256 and
            sha(tracked(repo, head, "blueprint/build.py")) == BUILDER_SHA256,
            "The unchanged ordinary blueprint builder differs")
    head_tree = entries(repo, head)
    main, proof = request["baseline"]["commit"], request["proof"]["commit"]
    for key in ("baseline", "proof"):
        require(git(repo, "rev-parse", request[key]["commit"] + "^{tree}").decode().strip() ==
                request[key]["tree"], "Source tree identity differs: " + key)
    main_tree, proof_tree = entries(repo, main), entries(repo, proof)
    for name, entry in main_tree.items():
        if not owned_source_path(name, reconstruction):
            require(head_tree.get(name) == entry, "Current main path changed before preparation: " + name)
    require(all(owned_source_path(name, reconstruction) or name in {SELF, WORKFLOW, REQUEST}
                or name.startswith(EVIDENCE_PREFIX) for name in set(head_tree) - set(main_tree)),
            "Controller parent introduces an unrelated path")
    for name, entry in proof_tree.items():
        if name == "JainFirst.lean" or (name.startswith("JainFirst/") and name.endswith(".lean")) or name in COMMON:
            require(head_tree.get(name) == entry, "Accepted source/configuration changed: " + name)
    git(repo, "merge-base", "--is-ancestor", proof, parent)
    for name in META[:2]:
        # The immutable baseline remains readable after the permitted output edits.
        raw = git(repo, "show", main + ":" + name)
        require(len(raw) <= MAX_JSON, "Baseline predecessor inventory exceeds its bound")
        predecessor_contracts(decode(raw), request)
    accepted = acceptance_guard(repo, request, head, references)
    return {"head": head, "tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
            "controller_parent": parent, "baseline": request["baseline"], "proof": request["proof"],
            "control_files": controls, "activation_paths": sorted(names),
            "refs_sha256": refs_digest(repo), "acceptance": request["acceptance"],
            "source_mapping": request["source_mapping"], "geometry": request["geometry"],
            "acceptance_sha256": sha(encoded(accepted)),
            "run": {key: os.environ[key] for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                     "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_WORKFLOW_REF", "GITHUB_REF",
                     "GITHUB_EVENT_NAME", "GITHUB_REPOSITORY")}}


def action_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    value = {k: v for k, v in node.items() if k not in generated}
    return sha(json.dumps(value, ensure_ascii=False, sort_keys=True).encode())


def blueprint_encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def predecessor_contracts(data, request):
    """Hash every field of each whole record; no generated/contract fields are omitted."""
    nodes = data.get("nodes")
    require(type(nodes) is list, "Predecessor node inventory is absent")
    for name, expected in request["baseline"]["predecessor_contract_sha256"].items():
        found = [node for node in nodes if node.get("id") == name]
        require(len(found) == 1 and sha(encoded(found[0])) == expected,
                "Complete independently reviewed predecessor contract differs: " + name)


def payload_paths(request):
    paths = set(CHANGED) | {request["output"] + "/" + name for name in OWNED}
    require(len(paths) == 12, "Exactly eight blueprint files and four owned receipts are required")
    return paths


def prepare_metadata(before, references, accepted, request):
    reference, proposal, mapping = (references[k] for k in ("reference", "proposal", "mapping"))
    data = {name: decode(before[name]) for name in META + FROZEN}
    require(all(blueprint_encode(data[name]) == before[name] for name in META + FROZEN),
            "Baseline JSON formatting differs; unrelated byte normalization is forbidden")
    original = reference["target"]
    for name in META[:2]:
        predecessor_contracts(data[name], request)
        matches = [n for n in data[name]["nodes"] if n["id"] == ACTION]
        require(matches == [original], "Original target changed since independent source review")
    nodes = {n["id"]: n for n in data[META[0]]["nodes"]}
    require(len(nodes) == len(data[META[0]]["nodes"]) and nodes[DATA]["status"] == "proved" and
            nodes[SECTIONS]["status"] == nodes[FREDHOLM]["status"] == "open",
            "The retained predecessor boundary changed")
    require(data[META[2]]["activeContracts"][ACTION] == mapping["originalTargetEntry"],
            "Original source-audit target changed")
    target = copy.deepcopy(proposal["action"])
    require(target["status"] == "conditional" and target["needs"] == original["needs"] + [FREDHOLM]
            and all(target[k] == original[k] for k in ("id", "title", "statement", "assumptions"))
            and [x["node"] for x in target["conditionalOn"]] == [SECTIONS, FREDHOLM]
            and target["files"][:len(original["files"])] == original["files"]
            and set(target["files"][len(original["files"]):]) == set(mapping["sourceSha256Additions"]),
            "The reviewed same-section contract or eight-source scope differs")
    target["evidence"] = accepted["evidence_text"]
    require({k for k in set(target) | set(original) if target.get(k) != original.get(k)} ==
            {"status", "needs", "files", "evidence", "conditionalOn"},
            "An original target field outside the bounded proposal changed")
    for name in META[:2]:
        data[name]["nodes"] = [copy.deepcopy(target) if n["id"] == ACTION else n for n in data[name]["nodes"]]
    entry = copy.deepcopy(mapping["targetEntry"])
    entry["nodeSha256"] = action_digest(target)
    entry["reviewBasis"] = ["relative-universal-f0de accepted seven-origin conditional deduction; " +
                            request["acceptance"]["path"] + " sha256=" + request["acceptance"]["sha256"],
                            accepted["independent_review"]["path"] + " sha256=" +
                            accepted["independent_review"]["sha256"]]
    def qualify_visibility(value):
        if isinstance(value, dict):
            for key, child in value.items():
                if key == "visibilityCheck":
                    value[key] = "Actual owner, public kind and full type checked by the accepted seven-origin Audit; " + accepted["dag_readback"]["sha256"]
                else:
                    qualify_visibility(child)
        elif isinstance(value, list):
            for child in value:
                qualify_visibility(child)
    qualify_visibility(entry)
    data[META[2]]["activeContracts"][ACTION] = entry
    for name, digest in mapping["sourceSha256Additions"].items():
        previous = data[META[2]]["sourceSha256"].get(name)
        require(previous is None or previous == digest, "An existing source fingerprint conflicts: " + name)
        data[META[2]]["sourceSha256"][name] = digest
    layout = data[FROZEN[1]]
    old_nodes, old_edges = groups(layout)
    incident = {key for key in old_edges if ACTION in key.split("->")}
    geometry = references["geometry"]
    capsule = geometry["replay_capsule"]
    require(incident == set(geometry["incident_edge_groups"])
            and old_nodes[ACTION] == geometry["node_groups"][ACTION]
            and old_nodes[FREDHOLM] == geometry["node_groups"][FREDHOLM]
            and all(old_edges[k] == geometry["incident_edge_groups"][k] for k in incident)
            and EDGE not in old_edges, "The reviewed local geometry is no longer applicable")
    replacement_nodes = capsule["node_replacements"]
    replacement_edges = capsule["edge_replacements"]
    added = copy.deepcopy(capsule["new_edges"][EDGE])
    edge_id = added["attributes"]["id"]
    counters = {"node": 0, "edge": 0, "inserted": 0}
    def replace(element):
        for i, child in enumerate(element.get("children", [])):
            kind = child.get("attributes", {}).get("class")
            title = next((x.get("text") for x in child.get("children", [])
                          if x["tag"].split("}")[-1] == "title"), None)
            if kind == "node" and title == ACTION:
                element["children"][i] = copy.deepcopy(replacement_nodes[ACTION])
                counters["node"] += 1
            elif kind == "edge" and title in incident:
                element["children"][i] = copy.deepcopy(replacement_edges[title])
                counters["edge"] += 1
            else:
                replace(child)
    def insert(element):
        if counters["inserted"]:
            return
        for i, child in enumerate(element.get("children", [])):
            if child.get("attributes", {}).get("class") == "node":
                element["children"].insert(i, copy.deepcopy(added))
                counters["inserted"] = 1
                return
        for child in element.get("children", []):
            insert(child)
    replace(layout)
    insert(layout)
    require(counters == {"node": 1, "edge": len(incident), "inserted": 1}, "Local geometry replacement count differs")
    new_nodes, new_edges = groups(layout)
    require(set(new_nodes) == set(old_nodes) and set(new_edges) == set(old_edges) | {EDGE}
            and {k for k in old_nodes if old_nodes[k] != new_nodes[k]} == {ACTION}
            and {k for k in old_edges if old_edges[k] != new_edges[k]} == incident
            and strip_groups(decode(before[FROZEN[1]])) == strip_groups(layout),
            "An unrelated node, route, panel or viewport changed")
    identifiers = []
    def identifiers_in(element):
        if "id" in element.get("attributes", {}):
            identifiers.append(element["attributes"]["id"])
        for child in element.get("children", []):
            identifiers_in(child)
    identifiers_in(layout)
    require(len(identifiers) == len(set(identifiers)), "Duplicate SVG ID in final frozen layout")
    topology = data[FROZEN[0]]["nodes"]
    matching = [n for n in topology if n["id"] == ACTION]
    require(len(matching) == 1 and matching[0]["needs"] == original["needs"], "Frozen target topology changed")
    matching[0]["needs"].append(FREDHOLM)
    require({p + "->" + n["id"] for n in topology for p in n["needs"]} == set(new_edges),
            "Frozen graph and complete rendered edge inventory differ")
    planned = {name: blueprint_encode(data[name]) for name in META + FROZEN[:-1]}
    lock = data[FROZEN[2]]
    lock["reason"] += (" Reviewed f0de target-only revision: retain the original cylindrical action; "
                       "add its existing geometric-Fredholm prerequisite, move only that target by the "
                       "reviewed +12 vertical offset and repair only its current incident routes. " + request["acceptance"]["path"])
    lock["nodes"], lock["edges"] = len(new_nodes), len(new_edges)
    lock["files"] = {"frozen.json": sha(planned[FROZEN[0]]),
                     "frozen_layout.json": sha(planned[FROZEN[1]]),
                     "layout_areas.json": sha(before["blueprint/layout_areas.json"])}
    planned[FROZEN[2]] = blueprint_encode(lock)
    return planned, {"original": original, "target": target, "incident": sorted(incident),
                     "nodes_before": len(old_nodes), "nodes_after": len(new_nodes),
                     "edges_before": len(old_edges), "edges_after": len(new_edges),
                     "preserved_other_nodes": len(old_nodes) - 1,
                     "preserved_other_edges": len(old_edges) - len(incident),
                     "only_added_edge": EDGE, "edge_id": edge_id,
                     "original_statement_assumptions_and_selected_witnesses_preserved": True,
                     "all_peer_nodes_routes_panels_and_viewport_preserved": True}


def check_rendered(before, after, incident):
    old_root, old_nodes, old_edges = svg_inventory(before[RENDER[1]])
    new_root, new_nodes, new_edges = svg_inventory(after[RENDER[1]])
    require(old_nodes.keys() == new_nodes.keys() and set(new_edges) == set(old_edges) | {EDGE},
            "Rendered node/edge inventory differs")
    for name in old_nodes:
        if name != "node-" + ACTION:
            require(ET.tostring(old_nodes[name]) == ET.tostring(new_nodes[name]), "Peer rendered node changed")
    for name in set(old_edges) - set(incident):
        require(ET.tostring(old_edges[name]) == ET.tostring(new_edges[name]), "Peer rendered route changed")
    for root, nodes, edges, remove in ((old_root, old_nodes, old_edges, set(incident)),
                                       (new_root, new_nodes, new_edges, set(incident) | {EDGE})):
        parents = {child: parent for parent in root.iter() for child in parent}
        for name in remove:
            parents[edges[name]].remove(edges[name])
        parents[nodes["node-" + ACTION]].remove(nodes["node-" + ACTION])
    require(ET.tostring(old_root) == ET.tostring(new_root), "Unrelated rendered SVG structure changed")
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
            "Peer rendered payload or unrelated page metadata changed")


def inspect_outputs(repo, request, context, directory):
    expected = payload_paths(request)
    require(git(repo, "rev-parse", "HEAD").decode().strip() == context["head"]
            and refs_digest(repo) == context["refs_sha256"], "Git identity or a ref changed")
    require(changed_paths(repo) == expected, "Working-tree diff is not exactly the twelve owned outputs")
    files = {}
    for name in sorted(expected):
        path = plain_file(repo, name, MAX_FILE)
        require(path.stat().st_mode & 0o111 == 0, "Publication output became executable")
        files[name] = file_record(path)
    total = sum(row["bytes"] for row in files.values())
    require(total <= MAX_TOTAL, "Complete publication exceeds the 128 MiB export bound")
    report_name = request["output"] + "/publication.json"
    report = decode(plain_file(repo, report_name, MAX_JSON).read_bytes())
    summary_raw = plain_file(directory, "publisher.stdout", MAX_JSON).read_bytes()
    summary = decode(summary_raw)
    require(summary == {"result": "target-only-conditional-publication-verified", "action": ACTION,
                        "metadata_base": context["head"], "report": report_name,
                        "report_sha256": files[report_name]["sha256"], "changed_paths": sorted(expected)},
            "Publisher summary differs from the exact sealed outputs")
    require(report.get("schema") == REPORT_SCHEMA and report.get("result") == summary["result"]
            and report.get("action") == ACTION and report.get("context") == context
            and report.get("acceptance") == request["acceptance"]
            and report.get("normal_builder", {}).get("command") == [sys.executable, "-B", "blueprint/build.py"]
            and report["normal_builder"].get("exit_code") == 0
            and report["normal_builder"].get("freeze_or_relayout_invoked") is False
            and report.get("peer_metadata_and_source_audit_preserved") is True
            and report.get("peer_rendered_nodes_routes_and_page_payload_preserved") is True
            and report.get("remote_operations") == {"commits": 0, "refs": 0, "pushes": 0, "workflow_runs": 0},
            "Actual unchanged build or bounded preservation report is missing")
    require(report.get("changed_files_sha256") == {name: files[name]["sha256"] for name in CHANGED}
            and report.get("new_evidence_sha256") == {name: files[request["output"] + "/" + name]["sha256"]
                                                       for name in OWNED if name != "publication.json"},
            "Publication hashes differ from the complete build report")
    return {"schema": INVENTORY_SCHEMA, "status": "publisher-verified-twelve-files-sealed",
            "mathematical_acceptance_asserted_by_exporter": False, "publication_candidate_only": True,
            "repository": REPOSITORY, "action": ACTION, "request": request, "controller": context,
            "publisher_summary": summary, "publication_report": record(plain_file(repo, report_name, MAX_JSON).read_bytes()),
            "publisher_stdout": record(summary_raw),
            "publisher_stderr": record(plain_file(directory, "publisher.stderr", MAX_JSON).read_bytes()),
            "files": files, "file_count": 12, "total_bytes": total,
            "limits": {"whole_blob_bytes": MAX_FILE, "total_bytes": MAX_TOTAL, "files": 12},
            "remote_operations": {"git_blobs_created": 0, "trees_created": 0, "commits_created": 0,
                                  "refs_changed": 0, "pull_requests_created": 0, "status_updates": 0}}


def prepare(repo, request, context):
    require(not any(os.environ.get(k) for k in ("GH_TOKEN", "GITHUB_TOKEN",
                    "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN")),
            "Preparation must run without token environment variables")
    require(not changed_paths(repo), "Preparation requires an exact clean checkout")
    destination = repo / request["output"]
    require(not destination.exists(), "Owned output directory must be new")
    directory = workspace(repo, create=True)
    refs = {key: decode(tracked(repo, context["head"], path, digest))
            for key, (path, digest) in REFERENCE_FILES.items()}
    bind_current_mapping(repo, request, context["head"], refs)
    bind_current_geometry(repo, request, context["head"], refs)
    accepted = acceptance_guard(repo, request, context["head"], refs)
    before = {name: tracked(repo, context["head"], name, limit=MAX_FILE)
              for name in set(CHANGED) | set(PRESERVE) | set(COMMON)}
    planned, structural = prepare_metadata(before, refs, accepted, request)
    require(set(planned) == set(META + FROZEN), "Unexpected metadata output scope")
    # Every unrelated metadata object and raw peer record must remain exact.
    for name in META[:2]:
        check_peer_records(before[name].decode(), planned[name].decode())
        a, b = decode(before[name]), decode(planned[name])
        a["nodes"] = [x for x in a["nodes"] if x["id"] != ACTION]
        b["nodes"] = [x for x in b["nodes"] if x["id"] != ACTION]
        require(a == b, "Unrelated live/catalogue metadata changed")
    a, b = decode(before[META[2]]), decode(planned[META[2]])
    a["activeContracts"].pop(ACTION); b["activeContracts"].pop(ACTION)
    for name in refs["mapping"]["sourceSha256Additions"]:
        a["sourceSha256"].pop(name, None); b["sourceSha256"].pop(name, None)
    require(a == b, "Unrelated active source-audit contracts or metadata changed")
    for field, omitted in (("activeContracts", {ACTION}),
                           ("sourceSha256", set(refs["mapping"]["sourceSha256Additions"]))):
        old = child_values(before[META[2]].decode(), [field])
        new = child_values(planned[META[2]].decode(), [field])
        require({k: v for k, v in old.items() if k not in omitted} ==
                {k: v for k, v in new.items() if k not in omitted},
                "Unrelated raw source-audit bytes changed: " + field)
    for name, raw in planned.items():
        require((repo / name).read_bytes() == before[name], "Input changed before bounded write")
        (repo / name).write_bytes(raw)
    result = subprocess.run([sys.executable, "-B", "blueprint/build.py"], cwd=repo,
                            env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", GIT_TERMINAL_PROMPT="0"),
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300, check=False)
    write_new(directory, "build.stdout", result.stdout)
    write_new(directory, "build.stderr", result.stderr)
    require(result.returncode == 0, "The unchanged normal blueprint builder failed; no blobs exported")
    for name in PRESERVE + COMMON:
        require((repo / name).read_bytes() == before[name], "Preserved source/control/archive changed: " + name)
    for name, raw in planned.items():
        require((repo / name).read_bytes() == raw, "Builder altered reviewed metadata: " + name)
    require(changed_paths(repo) == set(CHANGED), "Build changed paths outside the eight blueprint outputs")
    check_rendered(before, {name: (repo / name).read_bytes() for name in RENDER}, structural["incident"])
    require(context_guard(repo, request) == context, "Control or accepted source inputs changed during preparation")
    destination.mkdir(parents=True, exist_ok=False)
    (destination / "original-action.json").write_bytes(encoded(structural["original"]))
    (destination / "structural-revision.json").write_bytes(encoded(structural))
    (destination / "build.txt").write_bytes(result.stdout + b"\n--- stderr ---\n" + result.stderr)
    report = {"schema": REPORT_SCHEMA, "result": "target-only-conditional-publication-verified",
              "action": ACTION, "context": context, "acceptance": request["acceptance"],
              "normal_builder": {"command": [sys.executable, "-B", "blueprint/build.py"],
                                 "exit_code": result.returncode, "stdout_sha256": sha(result.stdout),
                                 "stderr_sha256": sha(result.stderr), "freeze_or_relayout_invoked": False},
              "peer_metadata_and_source_audit_preserved": True,
              "peer_rendered_nodes_routes_and_page_payload_preserved": True,
              "changed_files_sha256": {name: sha((repo / name).read_bytes()) for name in CHANGED},
              "preserved_sha256": {name: sha(before[name]) for name in PRESERVE + COMMON},
              "new_evidence_sha256": {name: sha((destination / name).read_bytes())
                                      for name in OWNED if name != "publication.json"},
              "remote_operations": {"commits": 0, "refs": 0, "pushes": 0, "workflow_runs": 0}}
    (destination / "publication.json").write_bytes(encoded(report))
    summary = {"result": report["result"], "action": ACTION, "metadata_base": context["head"],
               "report": request["output"] + "/publication.json",
               "report_sha256": sha((destination / "publication.json").read_bytes()),
               "changed_paths": sorted(payload_paths(request))}
    write_new(directory, "publisher.stdout", encoded(summary))
    write_new(directory, "publisher.stderr", b"")
    inventory = inspect_outputs(repo, request, context, directory)
    write_new(directory, "sealed-inventory.json", inventory)
    write_new(directory, "publisher-report.json", encoded(report))
    print(json.dumps({"schema": INVENTORY_SCHEMA, "status": inventory["status"],
                      "head": context["head"], "files": 12, "total_bytes": inventory["total_bytes"],
                      "inventory_sha256": sha(encoded(inventory)), "git_blobs_created": 0}, sort_keys=True))



def export(repo, request, context):
    directory = workspace(repo)
    sealed_raw = plain_file(directory, "sealed-inventory.json", MAX_JSON).read_bytes()
    sealed = decode(sealed_raw)
    current = inspect_outputs(repo, request, context, directory)
    require(current == sealed and encoded(sealed) == sealed_raw,
            "Complete presealed publication inventory changed")
    require(os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"),
            "Only the final export step may receive its explicit scoped GH_TOKEN")
    receipt = {
        "schema": RECEIPT_SCHEMA, "status": "incomplete-immutable-blob-export",
        "mathematical_acceptance_asserted_by_exporter": False, "publication_candidate_only": True,
        "repository": REPOSITORY, "action": ACTION, "controller": context,
        "request": request, "sealed_inventory_sha256": sha(sealed_raw),
        "publication_report": sealed["publication_report"],
        "independent_acceptance": request["acceptance"], "verification": request["verification"],
        "file_count": 12, "total_bytes": sealed["total_bytes"], "files": {},
        "limits": sealed["limits"],
        "remote_operations": {"git_blobs_created": 0, "trees_created": 0, "commits_created": 0,
                              "refs_changed": 0, "pull_requests_created": 0, "status_updates": 0},
        "attachment_requirement": "Root must independently review this complete receipt and attach exactly these bytes at these paths to the exact metadata-base parent; this worker creates no durable commit or publication status.",
    }
    progress = directory / "export-progress.json"
    progress.write_bytes(encoded(receipt))
    for name, expected in sealed["files"].items():
        require(context_guard(repo, request) == context
                and changed_paths(repo) == payload_paths(request),
                "Controller or working-tree scope changed before blob creation")
        raw = plain_file(repo, name, MAX_FILE).read_bytes()
        require(record(raw) == {key: expected[key] for key in ("bytes", "sha256", "git_blob_sha1")},
                "Sealed publication file changed before blob creation")
        body = json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}).encode()
        result = subprocess.run(
            ["gh", "api", "--hostname", "github.com", "--method", "POST",
             "repos/" + REPOSITORY + "/git/blobs", "--input", "-"],
            cwd=repo, input=body, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=180, check=False)
        require(result.returncode == 0 and len(result.stdout) <= MAX_REQUEST,
                "Immutable Git blob creation failed; earlier unreferenced blobs remain in the progress receipt")
        response = decode(result.stdout)
        require(response.get("sha") == expected["git_blob_sha1"],
                "GitHub returned a different content-addressed blob identity")
        receipt["files"][name] = {**expected, "returned_git_blob_sha1": response["sha"]}
        receipt["remote_operations"]["git_blobs_created"] += 1
        progress.write_bytes(encoded(receipt))
    require(context_guard(repo, request) == context
            and inspect_outputs(repo, request, context, directory) == sealed
            and len(receipt["files"]) == receipt["remote_operations"]["git_blobs_created"] == 12,
            "Complete output or control inventory changed during export")
    receipt["status"] = "publisher-verified-twelve-unreferenced-blobs-created"
    write_new(directory, "export-receipt.json", receipt)
    print("RELATIVE_UNIVERSAL_BLUEPRINT_BLOBS_F0DE " + json.dumps(receipt, sort_keys=True), flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--request-template", action="store_true")
    modes.add_argument("--prepare", action="store_true")
    modes.add_argument("--export", action="store_true")
    args = parser.parse_args()
    if args.request_template:
        print(encoded(request_template()).decode(), end="")
        return
    repo = Path.cwd().resolve()
    request = request_guard(repo)
    context = context_guard(repo, request)
    if args.prepare:
        prepare(repo, request, context)
    else:
        export(repo, request, context)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError, UnicodeError, AssertionError) as error:
        print(json.dumps({"schema": RECEIPT_SCHEMA, "status": "rejected-no-publication-acceptance",
                          "mathematical_acceptance_asserted_by_exporter": False,
                          "reason": str(error)}, ensure_ascii=False), file=sys.stderr)
        sys.exit(1)
