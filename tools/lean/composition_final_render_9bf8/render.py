#!/usr/bin/env python3
"""Render one accepted composition update and create only unreferenced Git blobs.

No Lean compilation, remote ref/tree/commit write, or Pages publication occurs.
The disabled configuration must receive separate final acceptance review.
"""
import base64
import copy
import hashlib
import io
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/composition-final-render-9bf8"
WORKFLOW = ".github/workflows/composition-final-render-9bf8.yml"
DIRECTORY = "tools/lean/composition_final_render_9bf8/"
CONFIG = "ci/lean/publication/composition-preglue-9bf8-render-target.json"
ROOT = Path(__file__).resolve().parents[3]
PINNED = {WORKFLOW, DIRECTORY + "render.py", DIRECTORY + "test_render.py"}
OPERATIONAL = PINNED | {CONFIG}
PROTECTED = {"tools/lean/ci.py", "tools/lean/lean_gate.py", ".github/workflows/lean-ci.yml"}
ACTION = "continuation-homotopies--composition-preglue"
DOCS = "docs/validation/homotopy-composition-preglue-9bf8/"
HISTORY = "blueprint/atomic/history/homotopy-composition-preglue-9bf8-before.json"
FINAL_ACCEPTANCE = DOCS + "final-render/accepted-proof-and-output-review.json"
REPORT = DOCS + "final-render/render-report.json"
BUILD_LOG = DOCS + "final-render/normal-builder.log"
MANIFEST = DOCS + "final-render/render-manifest.json"
BLUEPRINT = {
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/dependency_graph.svg",
    "blueprint/index.html", "blueprint/frozen.json", "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json", HISTORY,
}
PROOF_NAMES = {"Generic", "Tracks", "Selected", "Main", "NativeFiniteness",
               "SelectedLimits", "Application", "Audit"}
PROOF_PATHS = {"JainFirst/Unconditional/HomotopyCompositionPreglue/" + n + ".lean"
               for n in PROOF_NAMES}
CONDITIONS = [
    "cylindrical-comparison--actual-index-attachment",
    "continuation-maps--fixed-index-energy",
    "continuation-maps--index-zero-single-level",
    "continuation-maps--unbroken-limit-convergence",
]
ACCEPTED = "ACCEPTED_STANDARD_FRESH_AND_COMPLETE_EXECUTED_AUDIT"
ACCEPTANCE_CHECKS = {
    "standardCurrentRecipesPassed", "allSevenImplementationFreshChecksPassed",
    "freshAuditPassed", "completeActualOriginAuditPassed", "std3Only",
    "fullPublicTypesAndBodiesReviewed", "independentOriginalContractReviewPassed",
    "currentBaseCompatibilityReviewed", "renderProposalMathematicallyAccepted",
}
SVG = "{http://www.w3.org/2000/svg}"
XLINK = "{http://www.w3.org/1999/xlink}"
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
MAX_INPUT = 2 * 1024 * 1024
MAX_INPUT_TOTAL = 32 * 1024 * 1024
MAX_FILE = 64 * 1024 * 1024
MAX_TOTAL = 128 * 1024 * 1024
MAX_REPORT = 256 * 1024
MAX_BASE = 2 * 1024 * 1024 * 1024

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse_json(data):
    def invalid(_value):
        raise ValueError("Non-finite JSON number")
    return json.loads(data, object_pairs_hook=unique_object, parse_constant=invalid)

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()

def exact_keys(value, keys, label):
    require(isinstance(value, dict) and set(value) == set(keys), "Unexpected " + label + " fields")

def integer(value, low, high, label):
    require(type(value) is int and low <= value <= high, "Invalid " + label)

def safe_path(name):
    require(isinstance(name, str) and 1 <= len(name) <= 240
            and re.fullmatch(r"[A-Za-z0-9._/-]+", name)
            and not name.startswith("/") and not name.endswith("/")
            and all(p not in ("", ".", "..", ".git") for p in name.split("/")),
            "Unsafe repository path")
    return name

def base_path(name):
    require(isinstance(name, str) and 1 <= len(name) <= 1024
            and not name.startswith("/") and "\\" not in name and "\0" not in name
            and all(p not in ("", ".", "..", ".git") for p in name.split("/")),
            "Unsafe base-tree path")
    return name

def output_path(name):
    safe_path(name)
    require(name in BLUEPRINT | {REPORT, BUILD_LOG, MANIFEST},
            "Output is outside the fixed nine-file and three-receipt boundary")
    return name

def descriptor(value):
    exact_keys(value, {"gitBlob", "sha256", "bytes"}, "blob descriptor")
    require(isinstance(value["gitBlob"], str) and HEX40.fullmatch(value["gitBlob"])
            and isinstance(value["sha256"], str) and HEX64.fullmatch(value["sha256"]),
            "Invalid immutable blob identity")
    integer(value["bytes"], 1, MAX_INPUT, "input size")
    return value

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *_args, **_kwargs):
        return None

class GitHub:
    """Same-repository GET metadata/blob requests; POST is Git blobs only."""
    def __init__(self, token):
        require(isinstance(token, str) and bool(token), "Missing GitHub token")
        self.token = token
        self.opener = urllib.request.build_opener(NoRedirect())
        self.trees = {}

    def request(self, method, suffix, body=None, limit=8 * 1024 * 1024):
        get_ok = (suffix == "/git/ref/heads/main"
                  or re.fullmatch(r"/git/(blobs|trees|commits)/[0-9a-f]{40}", suffix)
                  or re.fullmatch(r"/actions/runs/[1-9][0-9]*/attempts/[1-9][0-9]*(/jobs\?per_page=100)?", suffix))
        require((method == "GET" and get_ok and body is None)
                or (method == "POST" and suffix == "/git/blobs"
                    and isinstance(body, dict) and set(body) == {"encoding", "content"}
                    and body["encoding"] == "base64"),
                "Only approved same-repository reads and immutable Git-blob POSTs are allowed")
        request = urllib.request.Request(
            "https://api.github.com/repos/" + REPO + suffix,
            method=method, data=None if body is None else json.dumps(body).encode(),
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "Content-Type": "application/json",
                     "User-Agent": "composition-final-render-9bf8"})
        try:
            with self.opener.open(request, timeout=45) as response:
                raw = response.read(limit + 1)
        except urllib.error.HTTPError as error:
            raise RuntimeError("GitHub API returned HTTP " + str(error.code)) from None
        except urllib.error.URLError:
            raise RuntimeError("GitHub API transport failed") from None
        require(len(raw) <= limit, "GitHub response exceeds budget")
        return parse_json(raw)

    def get_blob(self, expected):
        row = descriptor(expected)
        value = self.request("GET", "/git/blobs/" + row["gitBlob"])
        require(value.get("sha") == row["gitBlob"] and value.get("encoding") == "base64",
                "GitHub input identity differs")
        integer(value.get("size"), 1, MAX_INPUT, "GitHub input size")
        text = re.sub(r"[ \t\r\n]", "", value["content"]).encode("ascii")
        raw = base64.b64decode(text, validate=True)
        require(len(raw) == value["size"] == row["bytes"]
                and blob_id(raw) == row["gitBlob"] and sha(raw) == row["sha256"],
                "Immutable input body differs")
        return raw

    def tree(self, identity):
        require(isinstance(identity, str) and HEX40.fullmatch(identity), "Invalid tree identity")
        if identity not in self.trees:
            result = self.request("GET", "/git/trees/" + identity)
            require(result.get("sha") == identity and result.get("truncated") is False,
                    "Incomplete or different Git tree")
            rows = {}
            for entry in result["tree"]:
                name = entry["path"]
                require("/" not in name and name not in rows, "Nonlocal or duplicate tree entry")
                base_path(name)
                rows[name] = {k: entry[k] for k in ("mode", "type", "sha")}
            self.trees[identity] = rows
        return self.trees[identity]

    def source_file(self, tree, path):
        parts = safe_path(path).split("/")
        for part in parts[:-1]:
            row = self.tree(tree).get(part)
            require(row is not None and row["type"] == "tree", "Missing pinned source directory")
            tree = row["sha"]
        row = self.tree(tree).get(parts[-1])
        require(row is not None and row["type"] == "blob" and row["mode"] == "100644",
                "Pinned source must be a regular Git file")
        return row["sha"]

    def create_blob(self, raw):
        require(len(raw) <= MAX_FILE, "Output blob exceeds file budget")
        result = self.request("POST", "/git/blobs",
            {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")},
            limit=128 * 1024)
        require(result.get("sha") == blob_id(raw), "Created Git blob identity differs")
        return result["sha"]

def git(*args):
    return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT)

def git_tree(identity):
    rows = {}
    for item in git("ls-tree", "-z", identity).split(b"\0"):
        if not item:
            continue
        attributes, raw_name = item.split(b"\t", 1)
        mode, kind, object_id = attributes.decode("ascii").split()
        name = raw_name.decode("utf-8")
        base_path(name)
        require("/" not in name and name not in rows, "Invalid local tree entry")
        rows[name] = {"mode": mode, "type": kind, "sha": object_id}
    return rows

def compare_operational_tree(api, base_tree, head_tree, prefix=""):
    before = api.tree(base_tree) if base_tree else {}
    after = git_tree(head_tree) if head_tree else {}
    for name in set(before) | set(after):
        path = prefix + name
        old, new = before.get(name), after.get(name)
        if path in OPERATIONAL:
            require(old is None and new is not None and new["type"] == "blob"
                    and new["mode"] == "100644", "Operational file would replace a base file")
        elif any(p.startswith(path + "/") for p in OPERATIONAL):
            require(new is not None and new["type"] == "tree"
                    and (old is None or old["type"] == "tree"), "Operational directory mismatch")
            compare_operational_tree(api, None if old is None else old["sha"],
                                     new["sha"], path + "/")
        else:
            require(old == new, "Operational checkout changed a base entry: " + path)

def committed_bytes(relative, head, limit):
    path = ROOT / safe_path(relative)
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(ROOT),
            "Control must be a regular repository file")
    raw = path.read_bytes()
    require(len(raw) <= limit and raw == git("show", head + ":" + relative),
            "Uncommitted or oversized control bytes")
    return raw

def enabled_gate(config):
    require(config.get("schema") == "composition-final-render-target-9bf8/v1",
            "Unexpected renderer configuration schema")
    require(config.get("enabled") is True, "Final renderer is disabled")
    require(config.get("acceptance") is not None, "Missing final accepted evidence record")

def verify_self(config):
    enabled_gate(config)
    require(sys.flags.optimize == 0, "Python assertion checks must remain enabled")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_WORKFLOW_REF") ==
                REPO + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
            "Unexpected operational repository, event, branch or workflow")
    head = git("rev-parse", "HEAD").decode().strip()
    require(head == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA"),
            "Workflow and checkout identities differ")
    require(set(config["pinnedFiles"]) == PINNED and set(config["protectedControls"]) == PROTECTED,
            "Unexpected operational/control inventory")
    for path, digest in {**config["pinnedFiles"], **config["protectedControls"]}.items():
        require(isinstance(digest, str) and HEX64.fullmatch(digest)
                and sha(committed_bytes(path, head, MAX_INPUT)) == digest,
                "Reviewed control differs: " + path)
    committed_bytes(CONFIG, head, MAX_INPUT)
    require(not git("status", "--porcelain=v1", "--untracked-files=all"),
            "Use a clean isolated operational checkout")
    return head

def verify_live_base(api, config):
    result = api.request("GET", "/git/ref/heads/main")
    require(result["object"]["type"] == "commit"
            and result["object"]["sha"] == config["baseMain"], "Main moved; obtain a new review")
    commit = api.request("GET", "/git/commits/" + config["baseMain"])
    require(commit["sha"] == config["baseMain"]
            and commit["tree"]["sha"] == config["baseRootTree"], "Base commit/tree differs")

def verify_acceptance(api, config, proposal, raw):
    accepted = parse_json(raw)
    require(accepted.get("schema") == "composition-final-render-acceptance-9bf8/v1"
            and accepted.get("decision") == "accepted" and accepted.get("action") == ACTION,
            "Missing accepted final evidence decision")
    require(accepted["baseMain"] == config["baseMain"]
            and accepted["proofSourceCommit"] == config["proofSourceCommit"]
            and accepted["proofSourceTree"] == config["proofSourceTree"]
            and accepted["proposalGitBlob"] == config["proposal"]["gitBlob"]
            and accepted["proofFiles"] == proposal["implementationAndAudit"],
            "Final acceptance is for different source, base or proposal")
    require(set(accepted["checks"]) == ACCEPTANCE_CHECKS
            and all(v is True for v in accepted["checks"].values()),
            "Standard/fresh/Audit/mathematical acceptance is incomplete")
    require(accepted["checkerGitBlob"] ==
                proposal["metadataReview"]["currentExecutedAuditCheckerBlob"]
            and accepted["expectationsGitBlob"] ==
                proposal["metadataReview"]["currentExecutedAuditExpectationsBlob"],
            "Executed-Audit checker/expectations pins differ")
    standard = accepted["standard"]
    for field in ("runId", "attempt", "jobId"):
        integer(standard[field], 1, 10**15, field)
    require(standard["workflowPath"] == ".github/workflows/lean-ci.yml"
            and standard["controllerSha256"] == config["protectedControls"]["tools/lean/ci.py"]
            and standard["gateSha256"] == config["protectedControls"]["tools/lean/lean_gate.py"]
            and standard["workflowSha256"] == config["proofWorkflowSha256"],
            "Standard controller/gate/workflow pins differ")
    for field in ("freshEvidenceReview", "executedAuditReview", "originalContractReview"):
        value = api.get_blob(accepted[field])
        require(bool(value), "Empty independently reviewed evidence")
    suffix = "/actions/runs/" + str(standard["runId"]) + "/attempts/" + str(standard["attempt"])
    run = api.request("GET", suffix)
    require(run.get("id") == standard["runId"] and run.get("run_attempt") == standard["attempt"]
            and run.get("head_sha") == config["proofSourceCommit"]
            and run.get("status") == "completed" and run.get("conclusion") == "success"
            and run.get("path") == standard["workflowPath"] and run.get("event") == "push"
            and run.get("head_branch") == "codex/composition-native-acceptance-9bf8"
            and run.get("repository", {}).get("full_name") == REPO,
            "Exact source standard run/attempt has not succeeded")
    jobs = api.request("GET", suffix + "/jobs?per_page=100")
    require(jobs["total_count"] <= 100 and len(jobs["jobs"]) == jobs["total_count"],
            "Incomplete standard job inventory")
    selected = [j for j in jobs["jobs"] if j["id"] == standard["jobId"]]
    require(len(selected) == 1 and selected[0].get("status") == "completed"
            and selected[0].get("conclusion") == "success", "Standard job did not succeed")
    steps = selected[0].get("steps") or []
    require(any(s.get("name") == "Incremental build and scoped fresh checks"
                and s.get("conclusion") == "success" for s in steps),
            "Standard build/fresh step did not succeed")
    return accepted

def materialize_base(destination, head):
    expected = {}
    for row in git("ls-tree", "-rz", "--full-tree", head).split(b"\0"):
        if not row:
            continue
        attr, path = row.split(b"\t", 1)
        mode, kind, identity = attr.decode("ascii").split()
        name = base_path(path.decode("utf-8"))
        if name in OPERATIONAL:
            continue
        require(kind == "blob" and mode in ("100644", "100755"), "Unsupported base entry")
        expected[name] = identity
    require(len(expected) <= 100000, "Base file inventory exceeds budget")
    process = subprocess.Popen(["git", "--no-optional-locks", "archive", "--format=tar", head],
                               cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    seen, inventory, total = set(), {}, 0
    try:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for member in archive:
                if member.isdir():
                    continue
                name = base_path(member.name)
                require(member.isfile() and not member.linkname, "Base archive contains a link/extension")
                if name in OPERATIONAL:
                    continue
                require(name in expected and name not in seen and member.size <= MAX_FILE,
                        "Unexpected base archive member")
                with archive.extractfile(member) as stream:
                    raw = stream.read(member.size + 1)
                require(len(raw) == member.size and blob_id(raw) == expected[name],
                        "Base archive bytes differ from Git tree")
                total += len(raw)
                require(total <= MAX_BASE, "Base snapshot exceeds budget")
                path = destination / name
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as output:
                    output.write(raw)
                seen.add(name)
                inventory[name] = {"gitBlob": expected[name], "sha256": sha(raw), "bytes": len(raw)}
        require(process.wait(timeout=60) == 0 and seen == set(expected), "Base archive incomplete")
    finally:
        if process.poll() is None:
            process.kill()
            process.wait()
    return inventory

def read_json(root, path):
    return parse_json((root / path).read_bytes())

def write_blueprint(root, path, value):
    require(path in BLUEPRINT, "Unexpected blueprint mutation")
    target = root / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes((json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode())

def walk(node):
    yield node
    for child in node["children"]:
        yield from walk(child)

def reviewed_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return sha(json.dumps({k: v for k, v in node.items() if k not in generated},
                          ensure_ascii=False, sort_keys=True).encode())

def status_counts(data):
    return {s: sum(n["status"] == s for n in data["nodes"])
            for s in ("proved", "open", "conditional")}

def graph_edges(data):
    return {dep + "->" + n["id"] for n in data["nodes"] for dep in n["needs"]}

def ancestors(data, target):
    nodes = {n["id"]: n for n in data["nodes"]}
    seen, active = set(), set()
    def visit(key):
        require(key in nodes and key not in active, "Missing input or dependency cycle")
        if key in seen:
            return
        active.add(key)
        for dependency in nodes[key]["needs"]:
            visit(dependency)
        active.remove(key)
        seen.add(key)
    visit(target)
    return seen - {target}

def layout_groups(layout, kind):
    result = {}
    for item in walk(layout):
        if item["attributes"].get("class") != kind:
            continue
        if kind == "node":
            key = item["attributes"]["id"]
        else:
            titles = [c["text"] for c in item["children"] if c["tag"] == SVG + "title"]
            require(len(titles) == 1, "Arrow must have one title")
            key = titles[0]
        require(key not in result, "Duplicate frozen group")
        result[key] = item
    return result

def element(tag, attributes=None, text=None):
    return {"tag": SVG + tag, "attributes": attributes or {}, "text": text,
            "tail": "\n", "children": []}

def append_arrows(layout, areas, sources, target):
    before = copy.deepcopy(layout)
    nodes = layout_groups(layout, "node")
    edges = layout_groups(layout, "edge")
    area_of = {key: a["id"] for a in areas["areas"] for p in a["panels"] for key in p["nodeIds"]}
    panel_of = {key: p["id"] for a in areas["areas"] for p in a["panels"] for key in p["nodeIds"]}
    def centre(key):
        shapes = [x for x in walk(nodes["node-" + key]) if x["tag"] == SVG + "ellipse"]
        require(len(shapes) == 1, "Expected the retained node ellipse")
        values = tuple(float(shapes[0]["attributes"][k]) for k in ("cx", "cy", "rx", "ry"))
        require(all(math.isfinite(x) for x in values) and values[2] > 0 and values[3] > 0,
                "Invalid retained ellipse")
        return values
    additions = []
    identifiers = {"edge-composition-9bf8-" + str(i) for i in range(len(sources))}
    require(not any(x["attributes"].get("id") in identifiers for x in walk(layout)),
            "Owned new-arrow identifier already exists")
    for ordinal, source in enumerate(sources):
        require(source + "->" + target not in edges, "New direct arrow already exists")
        sx, sy, srx, sry = centre(source)
        tx, ty, trx, try_ = centre(target)
        require(sy < ty, "New prerequisite must remain above the target")
        angle = math.radians(-135 if ordinal == 0 else -45)
        ex, ey = tx + trx * math.cos(angle), ty + try_ * math.sin(angle)
        dx, dy = ex - sx, ey - sy
        factor = 1 / math.sqrt((dx / srx)**2 + (dy / sry)**2)
        ax, ay = sx + factor * dx, sy + factor * dy
        by = ey - 6.0
        path = (f"M {ax:.6f} {ay:.6f} C {ax:.6f} {ay + (ey-ay)*0.38:.6f} "
                f"{ex:.6f} {ey-90:.6f} {ex:.6f} {by:.6f}")
        group = element("g", {"id": "edge-composition-9bf8-" + str(ordinal),
            "class": "edge", "opacity": ".28",
            "data-cross-area": str(area_of[source] != area_of[target]).lower(),
            "data-cross-panel": str(panel_of[source] != panel_of[target]).lower()})
        group["text"] = "\n"
        group["children"] = [
            element("title", text=source + "->" + target),
            element("path", {"fill": "none", "stroke": "#aebbc6", "stroke-width": "0.6", "d": path}),
            element("polygon", {"fill": "#aebbc6", "stroke": "#aebbc6", "stroke-width": "0.6",
                "points": f"{ex:.6f},{ey:.6f} {ex-2.1:.6f},{by:.6f} "
                          f"{ex+2.1:.6f},{by:.6f} {ex:.6f},{ey:.6f}"})]
        additions.append(group)
    containers = [x for x in walk(layout)
                  if any(c["attributes"].get("class") == "node" for c in x["children"])]
    require(len(containers) == 1, "Unexpected frozen graph container")
    container = containers[0]
    position = next(i for i, c in enumerate(container["children"])
                    if c["attributes"].get("class") == "node")
    container["children"][position:position] = additions
    reversed_layout = copy.deepcopy(layout)
    for item in walk(reversed_layout):
        item["children"] = [c for c in item["children"] if c["attributes"].get("id") not in identifiers]
    require(reversed_layout == before, "Unrelated frozen geometry changed")
    require(layout_groups(layout, "node") == nodes, "A retained node group moved or changed")
    after = layout_groups(layout, "edge")
    require(all(after[k] == v for k, v in edges.items())
            and set(after) - set(edges) == {s + "->" + target for s in sources},
            "Unexpected old or new arrow change")
    return [s + "->" + target for s in sources]

def verify_proposal(config, proposal):
    require(proposal.get("target") == ACTION and proposal.get("publicationAllowed") is True
            and proposal.get("acceptanceStatus") == ACCEPTED,
            "The reviewed proposal is still pending")
    require(proposal["baseMain"] == config["baseMain"]
            and proposal["baseRootTree"] == config["baseRootTree"]
            and proposal["sourceCandidate"] == config["proofSourceCommit"]
            and proposal["sourceCandidateTree"] == config["proofSourceTree"],
            "Proposal base/source identities differ")
    require(proposal["addedDirectNeeds"] == CONDITIONS[:2]
            and [c["node"] for c in proposal["conditionalOn"]] == CONDITIONS
            and all(isinstance(c["hypothesis"], str) and c["hypothesis"].strip()
                    for c in proposal["conditionalOn"]),
            "Only the four reviewed original suppliers and two explicit arrows are permitted")
    before = proposal["targetBefore"]
    after = copy.deepcopy(before)
    require(before["status"] == "open", "The reviewed action is no longer Open")
    after["status"] = "conditional"
    after["needs"] += proposal["addedDirectNeeds"]
    after["conditionalOn"] = proposal["conditionalOn"]
    replacement = proposal["assumptionReplacement"]
    require(after["assumptions"].count(replacement["old"]) == 1,
            "Obsolete finite-counts sentence differs")
    after["assumptions"] = after["assumptions"].replace(replacement["old"], replacement["new"])
    after["evidence"] = proposal["evidence"]
    after["files"] += [r["path"] for r in proposal["implementationAndAudit"]]
    require(after == proposal["targetAfter"] and after["statement"] == before["statement"],
            "Proposal changes more than the accepted target fields")
    require(len(after["files"]) == len(set(after["files"]))
            and "continuation-maps--finite-counts" not in json.dumps(after)
            and "pending" not in after["evidence"].lower(),
            "Stale, duplicated, or still-pending final target")
    require({r["path"] for r in proposal["implementationAndAudit"]} == PROOF_PATHS
            and len(proposal["implementationAndAudit"]) == len(PROOF_PATHS),
            "Expected the same seven implementation roots and Audit")
    integer(proposal["expectedNodes"], 1, 100000, "reviewed node count")
    integer(proposal["expectedEdgesBefore"], 1, 1000000, "reviewed arrow count")
    require(proposal["expectedEdgesAfter"] == proposal["expectedEdgesBefore"] + 2,
            "Expected exactly two new direct arrows")

def install_owned_inputs(api, config, proposal, snapshot, acceptance_raw):
    require(set(config["proofInputs"]) == PROOF_PATHS, "Unexpected proof input inventory")
    by_path = {r["path"]: r for r in proposal["implementationAndAudit"]}
    expected_docs = set(proposal["reviewBasis"]) - {FINAL_ACCEPTANCE}
    require(len(proposal["reviewBasis"]) == len(set(proposal["reviewBasis"]))
            and set(config["evidenceInputs"]) == expected_docs and len(expected_docs) <= 32,
            "Evidence input mapping differs from the exact review basis")
    commit = api.request("GET", "/git/commits/" + config["proofSourceCommit"])
    require(commit["sha"] == config["proofSourceCommit"]
            and commit["tree"]["sha"] == config["proofSourceTree"], "Proof source tree differs")
    raw_inputs, records, total = {}, {}, 0
    for path in sorted(PROOF_PATHS):
        row = config["proofInputs"][path]
        require(row["gitBlob"] == by_path[path]["blob"]
                and row["sha256"] == by_path[path]["sha256"]
                and api.source_file(config["proofSourceTree"], path) == row["gitBlob"],
                "Proof input does not match the reviewed source commit")
        raw_inputs[path] = api.get_blob(row)
    for path in sorted(expected_docs):
        safe_path(path)
        require(path.startswith(DOCS) and path not in {REPORT, BUILD_LOG, MANIFEST},
                "Review input is outside the owned documentation boundary")
        raw_inputs[path] = api.get_blob(config["evidenceInputs"][path])
    require(FINAL_ACCEPTANCE not in raw_inputs, "Duplicate final acceptance input")
    raw_inputs[FINAL_ACCEPTANCE] = acceptance_raw
    require(set(config["proofControls"]) == PROTECTED, "Missing proof-controller pins")
    for path, row in config["proofControls"].items():
        require(api.source_file(config["proofSourceTree"], path) == row["gitBlob"],
                "Proof controller is not from the accepted source commit")
        raw = api.get_blob(row)
        expected = config["proofWorkflowSha256"] if path.endswith("lean-ci.yml") else config["protectedControls"][path]
        require(sha(raw) == expected, "Accepted proof controller/gate changed")
    for path, raw in raw_inputs.items():
        total += len(raw)
        require(total <= MAX_INPUT_TOTAL, "Owned inputs exceed budget")
        destination = snapshot / path
        if destination.exists():
            require(destination.is_file() and not destination.is_symlink()
                    and destination.read_bytes() == raw, "Owned input collides with existing peer data")
        else:
            destination.parent.mkdir(parents=True, exist_ok=True)
            with destination.open("xb") as stream:
                stream.write(raw)
        records[path] = {"gitBlob": blob_id(raw), "sha256": sha(raw), "bytes": len(raw)}
    for check in proposal["sourceChecks"]:
        require(check["path"] in PROOF_PATHS
                and check["sourceSha256"] == records[check["path"]]["sha256"],
                "Source-check anchor has a different file identity")
        lines = raw_inputs[check["path"]].decode("utf-8").splitlines()
        integer(check["line"], 1, len(lines), "declaration line")
        name = check["declaration"].split(".")[-1]
        require(re.search(r"\b" + re.escape(name) + r"\b", lines[check["line"] - 1]),
                "Reviewed declaration anchor moved")
    return records

def apply_proposal(snapshot, proposal, inputs, acceptance_blob):
    data = read_json(snapshot, "blueprint/milestones.json")
    catalogue = read_json(snapshot, "blueprint/atomic/catalogue.json")
    require("blueprint/" + data["meta"]["sourceAudit"] ==
            "blueprint/evidence/complete-source-audit.json", "Unexpected source-audit path")
    audit = read_json(snapshot, "blueprint/evidence/complete-source-audit.json")
    frozen = read_json(snapshot, "blueprint/frozen.json")
    layout = read_json(snapshot, "blueprint/frozen_layout.json")
    lock = read_json(snapshot, "blueprint/frozen.lock.json")
    areas = read_json(snapshot, "blueprint/layout_areas.json")
    originals = copy.deepcopy((data, catalogue, audit, frozen, layout, lock))
    before_data, before_catalogue, before_audit, before_frozen, before_layout, before_lock = originals
    live = {n["id"]: n for n in data["nodes"]}
    require(len(live) == len(data["nodes"]) == proposal["expectedNodes"]
            and len(graph_edges(data)) == proposal["expectedEdgesBefore"]
            and status_counts(data) == proposal["expectedCountsBefore"],
            "Reviewed base counts differ")
    require(live[ACTION] == proposal["targetBefore"]
            and all(k in live for k in CONDITIONS), "Target or original suppliers differ")
    require(audit["activeContracts"][ACTION]["nodeSha256"] == reviewed_digest(live[ACTION]),
            "Original target review digest differs")
    require(not (snapshot / HISTORY).exists(), "Do not overwrite a historical record")
    require(set(layout_groups(layout, "node")) == {"node-" + k for k in live}
            and set(layout_groups(layout, "edge")) == graph_edges(data),
            "Frozen groups differ from the complete current graph")
    for index, node in enumerate(data["nodes"]):
        if node["id"] == ACTION:
            data["nodes"][index] = copy.deepcopy(proposal["targetAfter"])
    matches = [i for i, n in enumerate(catalogue["nodes"]) if n["id"] == ACTION]
    require(len(matches) == 1 and catalogue["nodes"][matches[0]] == proposal["targetBefore"],
            "Catalogue target differs")
    catalogue["nodes"][matches[0]] = copy.deepcopy(proposal["targetAfter"])
    packet = "homotopyCompositionPreglue9bf8"
    require(packet not in catalogue.get("sourceEvidence", {}), "Do not overwrite source evidence")
    catalogue.setdefault("sourceEvidence", {})[packet] = {
        "current": True, "sourceCommit": proposal["sourceCandidate"],
        "publicationAllowed": True, "acceptanceStatus": ACCEPTED,
        "acceptanceGitBlob": acceptance_blob,
        "records": [{"path": p, "sourceSha256": r["sha256"], "activeSupport": [ACTION]}
                    for p, r in sorted(inputs.items())]}
    review = audit["activeContracts"][ACTION]
    review["nodeSha256"] = reviewed_digest(proposal["targetAfter"])
    basis = list(proposal["reviewBasis"])
    if FINAL_ACCEPTANCE not in basis:
        basis.append(FINAL_ACCEPTANCE)
    review["reviewBasis"] += basis
    review["sourceChecks"] += proposal["sourceChecks"]
    for path, record in inputs.items():
        if path in audit["sourceSha256"]:
            require(audit["sourceSha256"][path] == record["sha256"],
                    "Existing source-review hash collision")
        audit["sourceSha256"][path] = record["sha256"]
    frozen_nodes = {n["id"]: n for n in frozen["nodes"]}
    require(frozen_nodes[ACTION]["needs"] == proposal["targetBefore"]["needs"],
            "Frozen target prerequisites differ")
    frozen_nodes[ACTION]["needs"] = proposal["targetAfter"]["needs"].copy()
    new_arrows = append_arrows(layout, areas, proposal["addedDirectNeeds"], ACTION)
    require(ancestors(before_data, ACTION) == ancestors(data, ACTION),
            "The new direct arrows change the transitive mathematical prerequisites")
    require(status_counts(data) == proposal["expectedCountsAfter"]
            and len(graph_edges(data)) == proposal["expectedEdgesAfter"],
            "Proposed counts differ")
    require(data["meta"] == before_data["meta"]
            and [n for n in data["nodes"] if n["id"] != ACTION] ==
                [n for n in before_data["nodes"] if n["id"] != ACTION], "Peer active records changed")
    require([n for n in catalogue["nodes"] if n["id"] != ACTION] ==
                [n for n in before_catalogue["nodes"] if n["id"] != ACTION]
            and {k: v for k, v in catalogue.items() if k not in ("nodes", "sourceEvidence")} ==
                {k: v for k, v in before_catalogue.items() if k not in ("nodes", "sourceEvidence")}
            and {k: v for k, v in catalogue["sourceEvidence"].items() if k != packet} ==
                before_catalogue.get("sourceEvidence", {}), "Peer catalogue or evidence changed")
    require({k: v for k, v in audit["activeContracts"].items() if k != ACTION} ==
                {k: v for k, v in before_audit["activeContracts"].items() if k != ACTION}
            and all(audit["sourceSha256"][k] == v for k, v in before_audit["sourceSha256"].items())
            and {k: v for k, v in audit.items() if k not in ("activeContracts", "sourceSha256")} ==
                {k: v for k, v in before_audit.items() if k not in ("activeContracts", "sourceSha256")},
            "Peer source-review records changed")
    require([n for n in frozen["nodes"] if n["id"] != ACTION] ==
                [n for n in before_frozen["nodes"] if n["id"] != ACTION]
            and {k: v for k, v in frozen.items() if k != "nodes"} ==
                {k: v for k, v in before_frozen.items() if k != "nodes"}, "Unrelated frozen structure changed")
    for path, value in [
        ("blueprint/milestones.json", data), ("blueprint/atomic/catalogue.json", catalogue),
        ("blueprint/evidence/complete-source-audit.json", audit), ("blueprint/frozen.json", frozen),
        ("blueprint/frozen_layout.json", layout)]:
        write_blueprint(snapshot, path, value)
    require(lock["nodes"] == proposal["expectedNodes"]
            and lock["edges"] == proposal["expectedEdgesBefore"]
            and set(lock["files"]) == {"frozen.json", "frozen_layout.json", "layout_areas.json"},
            "Unexpected frozen-lock inventory")
    lock["edges"] = proposal["expectedEdgesAfter"]
    lock["reason"] += (
        " Accepted composition-preglue application: expose only the existing original "
        "index-attachment and fixed-index-energy suppliers as two direct inputs. "
        "Preserve every old node group, old arrow, panel and viewport; no freeze or relayout. "
        "Exact standard fresh/Audit and original-contract acceptance are recorded in "
        + FINAL_ACCEPTANCE + ".")
    for name in lock["files"]:
        lock["files"][name] = sha((snapshot / "blueprint" / name).read_bytes())
    write_blueprint(snapshot, "blueprint/frozen.lock.json", lock)
    history = {
        "schema": "composition-preglue-original-record-history-v3",
        "baseMain": proposal["baseMain"], "target": ACTION,
        "originalNode": proposal["targetBefore"],
        "originalSourceReview": before_audit["activeContracts"][ACTION],
        "originalFrozenLock": before_lock, "originalCounts": status_counts(before_data),
        "originalNodes": proposal["expectedNodes"], "originalEdges": proposal["expectedEdgesBefore"],
        "newNeeds": proposal["addedDirectNeeds"], "originalStatementPreserved": True,
        "originalFullCarrierAndSelectedWitnessesPreserved": True,
        "publicationAllowed": True, "acceptanceStatus": ACCEPTED, "acceptanceGitBlob": acceptance_blob,
    }
    write_blueprint(snapshot, HISTORY, history)
    return {"nodes": proposal["expectedNodes"], "edgesBefore": proposal["expectedEdgesBefore"],
            "edgesAfter": proposal["expectedEdgesAfter"], "countsBefore": status_counts(before_data),
            "countsAfter": status_counts(data), "newDirectArrows": new_arrows,
            "allOldFrozenObjectsPreservedByExactReverse": True,
            "peerActiveCatalogueSourceReviewAndEvidenceRecordsExact": True,
            "targetTransitiveAncestorsIdentical": True,
            "targetAncestorCount": len(ancestors(data, ACTION))}

def xml_record(node):
    return {"tag": node.tag, "attributes": dict(node.attrib), "text": node.text,
            "tail": node.tail, "children": [xml_record(child) for child in node]}

def target_geometry(node):
    value = copy.deepcopy(node)
    for item in walk(value):
        item["attributes"].pop("data-inputs-formalized", None)
        if item["tag"] in {SVG + "ellipse", SVG + "polygon", SVG + "path"}:
            for field in ("fill", "stroke", "stroke-width", "vector-effect"):
                item["attributes"].pop(field, None)
        if item["tag"] == SVG + "a":
            item["attributes"].pop(XLINK + "title", None)
    return value

def page_payload(text):
    prefix = "const data = "
    start = text.find(prefix)
    require(start >= 0, "Generated page has no data payload")
    result, end = json.JSONDecoder(object_pairs_hook=unique_object).raw_decode(text[start + len(prefix):])
    require(text[start + len(prefix) + end:].startswith(";\nconst nodes = "),
            "Unexpected generated payload delimiter")
    return result

def normalized_header(text):
    rows = re.findall(r"<header>[\s\S]*?</header>", text)
    require(len(rows) == 1, "Expected exactly one main header")
    expression = r'(<div class="legend" aria-label="Node status">)[\s\S]*?(</div>)'
    result, count = re.subn(expression, r"\1STATUS_LEGEND\2", rows[0])
    require(count == 1, "Expected exactly one status legend")
    return result

def verify_views(snapshot, before_html, before_svg, proposal, inputs):
    html = (snapshot / "blueprint/index.html").read_text()
    svg_raw = (snapshot / "blueprint/dependency_graph.svg").read_text()
    template = (snapshot / "blueprint/template.html").read_text()
    require(normalized_header(html) == normalized_header(before_html) == normalized_header(template),
            "Main header changed beyond the status legend")
    before = xml_record(ET.fromstring(before_svg))
    after = xml_record(ET.fromstring(svg_raw))
    old_nodes, new_nodes = layout_groups(before, "node"), layout_groups(after, "node")
    old_edges, new_edges = layout_groups(before, "edge"), layout_groups(after, "edge")
    require(set(old_nodes) == set(new_nodes)
            and len(new_nodes) == proposal["expectedNodes"]
            and len(old_edges) == proposal["expectedEdgesBefore"]
            and len(new_edges) == proposal["expectedEdgesAfter"], "Rendered group inventory differs")
    target_id = "node-" + ACTION
    require(all(new_nodes[k] == v for k, v in old_nodes.items() if k != target_id),
            "A rendered peer node changed")
    require(target_geometry(new_nodes[target_id]) == target_geometry(old_nodes[target_id]),
            "Target node geometry or non-status content changed")
    require(all(new_edges[k] == v for k, v in old_edges.items())
            and set(new_edges) - set(old_edges) ==
                {n + "->" + ACTION for n in proposal["addedDirectNeeds"]},
            "A rendered old arrow changed or an extra arrow appeared")
    reversed_svg = copy.deepcopy(after)
    new_ids = {"edge-composition-9bf8-0", "edge-composition-9bf8-1"}
    for node in walk(reversed_svg):
        node["children"] = [
            copy.deepcopy(old_nodes[target_id]) if child["attributes"].get("id") == target_id else child
            for child in node["children"] if child["attributes"].get("id") not in new_ids]
    require(reversed_svg == before, "Unrelated SVG panels, viewport or decorations changed")
    old_data, new_data = page_payload(before_html), page_payload(html)
    old_by_id = {n["id"]: n for n in old_data["nodes"]}
    new_by_id = {n["id"]: n for n in new_data["nodes"]}
    require(set(old_by_id) == set(new_by_id)
            and all(new_by_id[k] == v for k, v in old_by_id.items() if k != ACTION),
            "Rendered peer mathematical/source records changed")
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    require({k: v for k, v in new_by_id[ACTION].items() if k not in generated} ==
            proposal["targetAfter"], "Rendered target contract differs")
    require(all(new_by_id[ACTION].get(k) == old_by_id[ACTION].get(k)
                for k in generated - {"sources"}), "Target mathematical references changed")
    expected_sources = [{"path": p, "sha256": sha((snapshot / p).read_bytes())}
                        for p in proposal["targetAfter"]["files"]]
    require(new_by_id[ACTION]["sources"] == expected_sources, "Rendered source identities differ")
    require({k: v for k, v in old_data["meta"].items() if k not in {"generated", "source_digest"}} ==
                {k: v for k, v in new_data["meta"].items() if k not in {"generated", "source_digest"}}
            and {k: v for k, v in old_data.items() if k not in {"nodes", "meta"}} ==
                {k: v for k, v in new_data.items() if k not in {"nodes", "meta"}},
            "Unrelated rendered metadata changed")
    require(new_data["meta"]["source_digest"] ==
            sha((snapshot / "blueprint/milestones.json").read_bytes()),
            "Rendered milestone digest differs")
    return {"headerUnchangedExceptStatusLegend": True,
            "renderedPeerNodesAndRecordsExact": True, "targetGeometryExact": True,
            "allOldRenderedArrowsExact": True,
            "renderedSvgOutsideTargetStatusAndTwoArrowsExact": True,
            "renderedTargetSourcesExact": True,
            "headerSha256WithNormalizedLegend": sha(normalized_header(html).encode())}

def verify_output_inventory(snapshot, before, inputs):
    actual = {}
    for path in snapshot.rglob("*"):
        require(not path.is_symlink(), "Snapshot acquired a symbolic link")
        if path.is_file():
            name = path.relative_to(snapshot).as_posix()
            raw = path.read_bytes()
            actual[name] = {"gitBlob": blob_id(raw), "sha256": sha(raw), "bytes": len(raw)}
    require(set(before) <= set(actual), "A baseline file disappeared")
    added_inputs = set(inputs) - set(before)
    require(set(actual) - set(before) == added_inputs | {HISTORY}, "Unexpected snapshot addition")
    changed = {p for p in before if before[p] != actual[p]}
    require(changed | {HISTORY} == BLUEPRINT, "Changed files differ from the exact nine-path boundary")
    require(all(actual[p] == record for p, record in inputs.items()), "An owned input changed")
    require(all(actual[p] == record for p, record in before.items() if p not in BLUEPRINT),
            "A peer source, control, header, archive or history changed")
    return {p: actual[p] for p in sorted(BLUEPRINT)}

def validate_configuration(config):
    exact_keys(config, {
        "schema", "enabled", "baseMain", "baseRootTree", "proofSourceCommit", "proofSourceTree",
        "proposal", "proofInputs", "evidenceInputs", "acceptance", "pinnedFiles",
        "protectedControls", "proofControls", "proofWorkflowSha256", "builderSha256",
        "templateSha256"}, "configuration")
    for field in ("baseMain", "baseRootTree", "proofSourceCommit", "proofSourceTree"):
        require(isinstance(config[field], str) and HEX40.fullmatch(config[field]), "Invalid commit/tree pin")
    for field in ("proofWorkflowSha256", "builderSha256", "templateSha256"):
        require(isinstance(config[field], str) and HEX64.fullmatch(config[field]), "Invalid control digest")
    descriptor(config["proposal"])
    if config["acceptance"] is not None:
        descriptor(config["acceptance"])

def main():
    raw_config = committed_bytes(CONFIG, git("rev-parse", "HEAD").decode().strip(), MAX_INPUT)
    config = parse_json(raw_config)
    validate_configuration(config)
    head = verify_self(config)
    api = GitHub(os.environ.get("GITHUB_TOKEN"))
    verify_live_base(api, config)
    compare_operational_tree(api, config["baseRootTree"], git("rev-parse", "HEAD^{tree}").decode().strip())
    proposal_raw = api.get_blob(config["proposal"])
    proposal = parse_json(proposal_raw)
    verify_proposal(config, proposal)
    acceptance_raw = api.get_blob(config["acceptance"])
    acceptance = verify_acceptance(api, config, proposal, acceptance_raw)
    print("Validated exact base, accepted proposal, proof-source review and successful standard run.", flush=True)
    with tempfile.TemporaryDirectory(prefix="composition-final-render-9bf8-",
                                     dir=os.environ.get("RUNNER_TEMP")) as temporary:
        state = Path(temporary)
        snapshot = state / "snapshot"
        snapshot.mkdir()
        inventory = materialize_base(snapshot, head)
        bindings = proposal["currentMetadataBindings"]
        require(len(bindings) == len({row["path"] for row in bindings}), "Duplicate metadata binding")
        for row in bindings:
            require(row["path"] in inventory and inventory[row["path"]]["gitBlob"] == row["blob"],
                    "Pinned builder/metadata/manuscript input differs")
        require(inventory["blueprint/build.py"]["sha256"] == config["builderSha256"]
                and inventory["blueprint/template.html"]["sha256"] == config["templateSha256"],
                "Normal builder or header/template changed")
        before_html = (snapshot / "blueprint/index.html").read_text()
        before_svg = (snapshot / "blueprint/dependency_graph.svg").read_text()
        inputs = install_owned_inputs(api, config, proposal, snapshot, acceptance_raw)
        checks = apply_proposal(snapshot, proposal, inputs, config["acceptance"]["gitBlob"])
        log = state / "normal-builder.log"
        environment = dict(os.environ)
        environment["PYTHONDONTWRITEBYTECODE"] = "1"
        environment.pop("PYTHONOPTIMIZE", None)
        environment.pop("PYTHONPATH", None)
        for secret in ("GITHUB_TOKEN", "GH_TOKEN", "ACTIONS_RUNTIME_TOKEN"):
            environment.pop(secret, None)
        command = [sys.executable, str(snapshot / "blueprint/build.py")]
        with log.open("xb") as stream:
            completed = subprocess.run(command, cwd=snapshot, env=environment,
                                       stdout=stream, stderr=subprocess.STDOUT, timeout=180)
        require(completed.returncode == 0, "The unchanged normal blueprint builder failed")
        require(log.stat().st_size <= MAX_REPORT, "Builder log exceeds receipt budget")
        checks.update(verify_views(snapshot, before_html, before_svg, proposal, inputs))
        output_records = verify_output_inventory(snapshot, inventory, inputs)
        require(sum(r["bytes"] for r in output_records.values()) <= MAX_TOTAL
                and all(r["bytes"] <= MAX_FILE for r in output_records.values()),
                "Generated output exceeds the reviewed budget")
        report = {
            "schema": "composition-final-render-report-9bf8/v1",
            "classification": "Verified rendered candidates only; source acceptance is consumed from the pinned reviewed receipt.",
            "action": ACTION, "baseMain": config["baseMain"], "baseRootTree": config["baseRootTree"],
            "proofSourceCommit": config["proofSourceCommit"], "proofSourceTree": config["proofSourceTree"],
            "proposal": config["proposal"], "acceptance": config["acceptance"],
            "operationalCommit": head, "configurationSha256": sha(raw_config),
            "pinnedFiles": config["pinnedFiles"], "protectedControls": config["protectedControls"],
            "builderSha256": config["builderSha256"], "templateSha256": config["templateSha256"],
            "normalBuilderCommand": ["python3", "blueprint/build.py"],
            "normalBuilderExit": completed.returncode, "normalBuilderLogSha256": sha(log.read_bytes()),
            "allBaselineFilesChecked": len(inventory), "allBaselineBytesChecked": sum(r["bytes"] for r in inventory.values()),
            "sourceInputs": inputs, "candidateFiles": output_records, "checks": checks,
            "targetBefore": proposal["targetBefore"], "targetAfter": proposal["targetAfter"],
            "noLeanCompilation": True, "noFreezeOrRelayout": True,
            "refsCreated": False, "treesCreated": False, "commitsCreated": False, "pagesPublished": False,
            "producer": {k: os.environ.get(k) for k in (
                "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA",
                "GITHUB_REF", "GITHUB_EVENT_NAME")},
            "postRenderIndependentOutputReviewStillRequired": True,
        }
        report_raw = encoded(report)
        require(len(report_raw) <= MAX_REPORT, "Render report exceeds budget")
        staged = {p: snapshot / p for p in BLUEPRINT}
        (state / "report.json").write_bytes(report_raw)
        staged[REPORT] = state / "report.json"
        staged[BUILD_LOG] = log
        records = dict(output_records)
        for path in (REPORT, BUILD_LOG):
            raw = staged[path].read_bytes()
            records[path] = {"gitBlob": blob_id(raw), "sha256": sha(raw), "bytes": len(raw)}
        # No POST is reachable before complete rendering and all preservation checks.
        verify_live_base(api, config)
        created = {}
        for path in sorted(records):
            output_path(path)
            raw = staged[path].read_bytes()
            record = records[path]
            require(len(raw) == record["bytes"] and sha(raw) == record["sha256"]
                    and blob_id(raw) == record["gitBlob"], "Verified candidate changed before publication")
            identity = api.create_blob(raw)
            created[path] = dict(record, gitBlob=identity)
            print("COMPOSITION_RENDER_BLOB " + json.dumps({"path": path, **created[path]}, sort_keys=True), flush=True)
        verify_live_base(api, config)
        manifest = {
            "schema": "composition-final-render-manifest-9bf8/v1", "completed": True,
            "operation": "create-unreferenced-git-blobs", "action": ACTION,
            "baseMain": config["baseMain"], "baseRootTree": config["baseRootTree"],
            "proofSourceCommit": config["proofSourceCommit"], "proofSourceTree": config["proofSourceTree"],
            "operationalCommit": head, "configurationSha256": sha(raw_config),
            "proposal": config["proposal"], "acceptance": config["acceptance"],
            "candidateBlueprintPaths": sorted(BLUEPRINT), "files": created, "inputFiles": inputs,
            "checks": checks, "normalBuilderExit": completed.returncode,
            "refsCreated": False, "treesCreated": False, "commitsCreated": False, "pagesPublished": False,
            "postRenderIndependentOutputReviewStillRequired": True,
            "integrationRequiresLatestMainRecheck": True,
            "producer": report["producer"],
        }
        manifest_raw = encoded(manifest)
        require(len(manifest_raw) <= MAX_REPORT, "Complete result manifest exceeds budget")
        output_path(MANIFEST)
        manifest_blob = api.create_blob(manifest_raw)
        envelope = {"manifestPath": MANIFEST, "gitBlob": manifest_blob,
                    "sha256": sha(manifest_raw), "bytes": len(manifest_raw), "manifest": manifest}
        text = json.dumps(envelope, ensure_ascii=False, sort_keys=True)
        require(len(text.encode()) <= MAX_REPORT, "Log envelope exceeds budget")
        print("COMPOSITION_RENDER_COMPLETE_BEGIN", flush=True)
        print(text, flush=True)
        print("COMPOSITION_RENDER_COMPLETE_END", flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
        raise SystemExit(1)
