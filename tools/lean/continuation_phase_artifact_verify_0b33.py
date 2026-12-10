#!/usr/bin/env python3
"""Independently verify one pinned original integration artifact as data only.

No archive code is imported or executed. No Lean process, cache admission, proof
rebuild, producer-environment impersonation, or mathematical acceptance occurs.
"""
from __future__ import annotations

import argparse
import base64
from collections import Counter
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import secrets
import subprocess
import tarfile
import tempfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
ACTION = "continuation-maps--breaking-phase-slice"
PRODUCER_BRANCH = "codex/continuation-phase-equation-integration-0b33"
VERIFY_BRANCH = "codex/continuation-phase-artifact-verify-0b33"
WORKFLOW = ".github/workflows/continuation-equation-phase-integration-check-0b33.yml"
PACKER = "tools/lean/continuation_equation_phase_integration_evidence_0b33.py"
PHASE = "JainFirst/Unconditional/ContinuationPhysicalPhase/"
DEPENDENCY = "JainFirst/Unconditional/ContinuationEquationContinuity/"
PREFIX = "blueprint/evidence/continuation-physical-phase-20261209-0b33/"
PROVENANCE = PREFIX + "integration-main-0909d32d-generic/"
CONTRIBUTION = PROVENANCE + "contribution.json"
CI_CONTRIBUTION = "ci/lean/contributions/continuation-equation-phase-integration-0b33.json"
INVENTORY = PROVENANCE + "inventory.json"
PIN_PATH = PREFIX + "artifact-verification/pins.json"
AUDIT = "JainFirst.Unconditional.ContinuationPhysicalPhase.EquationIntegrationAudit"
OWNERS = tuple("JainFirst.Unconditional.ContinuationPhysicalPhase." + name for name in """
CompactAlignment CompactContinuity CompactNativeContinuity CompactPhase CompactReference CompactTube
ComparisonContinuity ComponentDerivative ComponentTest DualContinuity EquationPredecessor
FiniteProbeContinuity LinearSlice MovingAlignment MovingContinuity MovingNativeContinuity MovingPhase
MovingReference MovingTube NativeContract NativeParameterPullback NativePhaseContinuity
NativeProbeContinuity PaperPhaseContract PaperReferences PhysicalPullback Ray Readout
ReferenceComponentTest ReferenceCovector ReferenceFrame ReferencePhase RotationAlignment SourceProbes
""".split())
ROOTS = sorted([*OWNERS, AUDIT])
KINDS = {"definition": 57, "theorem": 188, "inductive": 10, "constructor": 10}
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
BASE = "81c91c4f762003d3ead701ddfbddbc6551236c89"
MAIN = "0909d32dacf62934dedf0df23351a2467ad19062"
PREDECESSOR = "ce64be11f681e2d7f4a14d503af8c8fc723df174"
PHASE_SOURCE = "c832ba9a14011effd02779a294a3dbb5f1036d96"
PRIOR = "39ae2ae6ce89eed1782848935ae5cd167c649bcd"
ADAPTER = "80839eab1389bf5a8f7808a454640e2c004f7d09"
PARENTS = [MAIN, PREDECESSOR, PHASE_SOURCE, PRIOR]
CONFIG_HASHES = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
GATE_HASHES = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
REVIEWED_BLOBS = {
    PACKER: "933328559d65a81a6dbadcfe1ccdbb555d1f8d41",
    WORKFLOW: "29bc3358050a1c5615e30d6a50436b9c8bb1491a",
    AUDIT.replace(".", "/") + ".lean": "38e006f9ea72a210ad29a00774e31a11a457f6d1",
}
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
LIMIT = 192 * 1024**2
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
PIN_KEYS = {
    "schema", "run_id", "run_attempt", "job_id", "source_commit", "source_tree",
    "workflow_sha", "event", "artifact_id", "artifact_zip_bytes",
    "artifact_zip_sha256", "evidence_tar_sha256",
}
ENV_KEYS = ("GITHUB_REPOSITORY", "GITHUB_REF", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA",
            "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME")


class VerificationError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerificationError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def object_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def parse(data):
    return json.loads(data, object_pairs_hook=object_pairs)


def safe_name(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
            "Invalid archive or source path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts
            and "." not in path.parts and path.as_posix() == name,
            "Noncanonical or traversing path")
    return name


def regular(member):
    return member.isfile() and not member.issparse()


class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, target):
        old, new = urllib.parse.urlsplit(request.full_url), urllib.parse.urlsplit(target)
        require(new.scheme == "https" and new.hostname and not new.username
                and not new.password and new.port in (None, 443), "Unsafe download redirect")
        redirected = super().redirect_request(request, fp, code, message, headers, target)
        if redirected is not None and new.hostname.lower() != old.hostname.lower():
            for mapping in (redirected.headers, redirected.unredirected_hdrs):
                for key in list(mapping):
                    if key.lower() in ("authorization", "cookie", "proxy-authorization"):
                        del mapping[key]
        return redirected


class GitHub:
    def __init__(self):
        token = os.environ.get("GH_TOKEN")
        require(bool(token), "GH_TOKEN is required")
        self.token = token
        self.opener = urllib.request.build_opener(SafeRedirect())
        self.trees = {}
        self.commits = {}

    def request(self, route, binary=False):
        require(route.startswith("/") and "\\" not in route and "#" not in route
                and ".." not in route.split("/") and "\n" not in route and "\r" not in route,
                "Invalid GitHub route")
        request = urllib.request.Request(
            "https://api.github.com/repos/" + REPO + route,
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/octet-stream" if binary else "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "User-Agent": "jain-phase-artifact-verifier-0b33"})
        try:
            return self.opener.open(request, timeout=60)
        except (urllib.error.URLError, OSError) as error:
            # Emit only fixed stage labels, a class name and a numeric HTTP status.
            # Never include URLs, exception text, headers, tokens or response bodies.
            endpoint = "/".join(route.split("/")[1:3])
            stage = {
                "actions/runs": "producer_run",
                "actions/jobs": "producer_job",
                "actions/artifacts": "producer_artifact",
                "git/commits": "source_commit",
                "git/trees": "source_tree",
            }.get(endpoint, "source_compare" if route.startswith("/compare/") else "other")
            if stage == "producer_artifact" and route.endswith("/zip"):
                stage = "artifact_download"
            status = error.code if isinstance(error, urllib.error.HTTPError) else None
            details = {"stage": stage, "exception_class": type(error).__name__,
                       "http_status": status if type(status) is int else None}
            raise VerificationError("GitHub request failed " + json.dumps(details, sort_keys=True)) from None

    def get(self, route):
        with self.request(route) as response:
            data = response.read(32 * 1024**2 + 1)
        require(len(data) <= 32 * 1024**2, "GitHub metadata exceeds the bounded size")
        return parse(data)

    def download(self, route, path, expected_bytes, expected_sha):
        require(0 < expected_bytes <= LIMIT + 8 * 1024**2, "Original ZIP exceeds the bound")
        count, h = 0, hashlib.sha256()
        with self.request(route, binary=True) as response, path.open("xb") as output:
            while True:
                block = response.read(1024**2)
                if not block:
                    break
                count += len(block)
                require(count <= expected_bytes, "Original ZIP is larger than its pin")
                h.update(block)
                output.write(block)
        require(count == expected_bytes and h.hexdigest() == expected_sha,
                "Original ZIP size or SHA256 differs")

    def commit(self, commit):
        require(HEX40.fullmatch(commit), "Invalid source commit")
        if commit not in self.commits:
            value = self.get("/git/commits/" + commit)
            require(value["sha"] == commit, "Git commit identity differs")
            self.commits[commit] = value
        return self.commits[commit]

    def tree(self, commit):
        if commit not in self.trees:
            tree_sha = self.commit(commit)["tree"]["sha"]
            value = self.get("/git/trees/" + tree_sha + "?recursive=1")
            require(value["sha"] == tree_sha and value["truncated"] is False,
                    "Git tree is incomplete")
            rows = {}
            for row in value["tree"]:
                if row["type"] == "tree":
                    continue
                path = safe_name(row["path"])
                require(path not in rows, "Duplicate Git tree path")
                rows[path] = (row["mode"], row["type"], row["sha"])
            self.trees[commit] = rows
        return self.trees[commit]


def pins(path):
    require(path.as_posix() == PIN_PATH and path.is_file() and not path.is_symlink(),
            "Use the required regular owned pins.json input")
    raw = path.read_bytes()
    require(len(raw) < 65536, "Pins file is too large")
    value = parse(raw)
    require(set(value) == PIN_KEYS
            and value["schema"] == "continuation-phase-artifact-verification-pins-0b33/v1",
            "Explicit successful-producer pins are required")
    for key in ("run_id", "run_attempt", "job_id", "artifact_id", "artifact_zip_bytes"):
        require(type(value[key]) is int and value[key] > 0, "Invalid positive numeric pin")
    for key in ("source_commit", "source_tree", "workflow_sha"):
        require(isinstance(value[key], str) and HEX40.fullmatch(value[key]), "Invalid Git identity pin")
    for key in ("artifact_zip_sha256", "evidence_tar_sha256"):
        require(isinstance(value[key], str) and HEX64.fullmatch(value[key]), "Invalid SHA256 pin")
    require(value["event"] in ("push", "workflow_dispatch"), "Unexpected producer event")
    return value, raw


def producer(api, pin):
    run = api.get("/actions/runs/" + str(pin["run_id"]))
    job = api.get("/actions/jobs/" + str(pin["job_id"]))
    artifact = api.get("/actions/artifacts/" + str(pin["artifact_id"]))
    require(run["id"] == pin["run_id"] and run["run_attempt"] == pin["run_attempt"]
            and run["head_sha"] == pin["source_commit"] and run["head_branch"] == PRODUCER_BRANCH
            and run["path"] == WORKFLOW and run["event"] == pin["event"]
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["repository"]["full_name"] == REPO
            and run["head_repository"]["full_name"] == REPO, "Original successful run differs")
    require(job["id"] == pin["job_id"] and job["run_id"] == pin["run_id"]
            and job["run_attempt"] == pin["run_attempt"]
            and job["head_sha"] == pin["source_commit"] and job["head_branch"] == PRODUCER_BRANCH
            and job["name"] == "fresh-integration-roots"
            and job["status"] == "completed" and job["conclusion"] == "success",
            "Original successful compiler job differs")
    required_steps = {
        "Check unchanged build infrastructure and evidence-helper syntax",
        "Plan and bind all 34 owners and the 265-head integration audit",
        "Restore locked packages and official mathlib cache",
        "Incremental dependencies and fresh implementation and integration-audit roots",
        "Package exact source and bounded owned compiler evidence",
        "Upload source, outputs, receipts and complete logs",
    }
    steps = {step["name"]: step for step in job["steps"]}
    require(required_steps <= set(steps)
            and all(steps[name]["conclusion"] == "success" for name in required_steps),
            "An original required acceptance step did not succeed")
    expected_name = "continuation-equation-phase-integration-0b33-{}-{}".format(
        pin["run_id"], pin["run_attempt"])
    require(artifact["id"] == pin["artifact_id"] and artifact["name"] == expected_name
            and artifact["size_in_bytes"] == pin["artifact_zip_bytes"]
            and artifact["digest"] == "sha256:" + pin["artifact_zip_sha256"]
            and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == pin["run_id"]
            and artifact["workflow_run"]["head_sha"] == pin["source_commit"],
            "Original integration artifact metadata differs")
    require(api.commit(pin["source_commit"])["tree"]["sha"] == pin["source_tree"],
            "Original source tree pin differs")
    require(pin["workflow_sha"] == pin["source_commit"], "Producer workflow/source pin differs")
    return {"run_id": run["id"], "run_attempt": run["run_attempt"], "job_id": job["id"],
            "source_commit": run["head_sha"], "source_tree": pin["source_tree"],
            "workflow_sha": pin["workflow_sha"], "workflow_path": run["path"],
            "branch": run["head_branch"], "event": run["event"],
            "artifact_id": artifact["id"], "artifact_name": artifact["name"],
            "artifact_zip_bytes": artifact["size_in_bytes"], "artifact_digest": artifact["digest"]}


def archive(path, pin):
    with zipfile.ZipFile(path) as outer:
        members = outer.infolist()
        require(len(members) == 3 and {item.filename for item in members}
                == {"evidence.tar.gz", "evidence.sha256", "manifest.json"}, "ZIP inventory differs")
        for item in members:
            safe_name(item.filename)
            require(not item.is_dir() and not (item.flag_bits & 1)
                    and ((item.external_attr >> 16) & 0o170000) in (0, 0o100000),
                    "ZIP contains a linked, encrypted or special entry")
            require(0 <= item.file_size < (LIMIT if item.filename == "evidence.tar.gz" else 8 * 1024**2),
                    "ZIP member exceeds its bound")
        body = outer.read("evidence.tar.gz")
        sidecar = outer.read("evidence.sha256")
        exterior = outer.read("manifest.json")
    require(sha(body) == pin["evidence_tar_sha256"]
            and sidecar == (pin["evidence_tar_sha256"] + "  evidence.tar.gz\n").encode(),
            "Original inner archive or sidecar differs")
    contents, total = {}, 0
    with tarfile.open(fileobj=io.BytesIO(body), mode="r:gz") as inner:
        for member in inner:
            name = safe_name(member.name)
            require(name not in contents and regular(member), "Tar has duplicate or nonregular members")
            total += member.size
            require(0 <= member.size < LIMIT and total < LIMIT + 8 * 1024**2,
                    "Tar exceeds the original bounded evidence size")
            stream = inner.extractfile(member)
            require(stream is not None, "Tar member has no data")
            data = stream.read(member.size + 1)
            require(len(data) == member.size, "Tar member length differs")
            contents[name] = data
    require(contents.get("manifest.json") == exterior, "Exterior and inner manifests differ")
    manifest = parse(exterior)
    files = manifest["files"]
    require(isinstance(files, dict) and set(contents) == {"manifest.json", *files},
            "Original manifest and exact tar inventory differ")
    require(sum(len(contents[name]) for name in files) < LIMIT, "Original payload bound exceeded")
    for name, record in files.items():
        safe_name(name)
        require(set(record) == {"sha256", "bytes"} and type(record["bytes"]) is int
                and record["bytes"] == len(contents[name]) and record["sha256"] == sha(contents[name]),
                "An original manifest file size or SHA256 differs")
    return manifest, contents


def permitted(path):
    return path.startswith((PHASE, PREFIX, "docs/validation/continuation-phase-slice-20261209-0b33/")) \
        or path in (WORKFLOW, PACKER, CI_CONTRIBUTION)


def source_binding(api, pin, manifest, files):
    current, baseline = api.tree(pin["source_commit"]), api.tree(BASE)
    comparison = api.get("/compare/" + BASE + "..." + pin["source_commit"])
    require(comparison["status"] in ("ahead", "identical")
            and comparison["merge_base_commit"]["sha"] == BASE, "Producer is not an integration descendant")
    changed = {path for path in set(current) | set(baseline) if current.get(path) != baseline.get(path)}
    require(all(permitted(path) for path in changed), "Producer changes a protected source namespace")
    protected = [*CONFIG_HASHES, *GATE_HASHES, CONTRIBUTION, INVENTORY,
                 PHASE + "Audit.lean", PHASE + "NativeCoreAudit.lean", AUDIT.replace(".", "/") + ".lean"]
    require(all(current.get(path) == baseline.get(path) and path in baseline for path in protected),
            "Original protected gates, audit or scope changed")
    require([parent["sha"] for parent in api.commit(BASE)["parents"]] == PARENTS,
            "Original composition parents differ")
    main = api.tree(MAIN)
    require(all(baseline.get(path) == item for path, item in main.items()),
            "Original composition alters existing pinned main source")
    addition_prefixes = (DEPENDENCY, PHASE, PREFIX, "blueprint/evidence/continuation-physical-phase-0b33/")
    require(all(path.startswith(addition_prefixes) for path in set(baseline) - set(main)),
            "Original composition contains an unowned addition")
    predecessor, phase = api.tree(PREDECESSOR), api.tree(PHASE_SOURCE)
    require({p: v for p, v in baseline.items() if p.startswith(DEPENDENCY)}
            == {p: v for p, v in predecessor.items() if p.startswith(DEPENDENCY)},
            "Original predecessor namespace differs")
    require(all(baseline.get(p) == v for p, v in phase.items() if p.startswith(PHASE)),
            "Original phase composition differs")
    phase_paths = {p for p in current if p.startswith(PHASE)}
    expected_source = phase_paths | set(CONFIG_HASHES) | set(GATE_HASHES) | {
        PACKER, WORKFLOW, CONTRIBUTION, CI_CONTRIBUTION, INVENTORY, PROVENANCE + "README.md"}
    actual_source = {name[7:] for name in files if name.startswith("source/")}
    require(actual_source == expected_source, "Archived source inventory is not exact")
    for path in actual_source:
        item = current.get(path)
        require(item is not None and item[0] in ("100644", "100755") and item[1] == "blob"
                and item[2] == git_blob(files["source/" + path]), "Archived source differs from producer tree")
    for path, expected in {**CONFIG_HASHES, **GATE_HASHES}.items():
        require(sha(files["source/" + path]) == expected, "Reviewed configuration or common gate differs")
    for path, expected in REVIEWED_BLOBS.items():
        require(current[path][2] == expected, "Reviewed producer packer, workflow or audit differs")
    require(files["source/" + CONTRIBUTION] == files["source/" + CI_CONTRIBUTION],
            "Original contribution copies differ")
    contribution = parse(files["source/" + CONTRIBUTION])
    require(contribution == {"action": ACTION, "roots": list(OWNERS), "audits": [AUDIT]},
            "Original complete contribution differs")
    require({p for p in phase_paths if p.endswith(".lean")} ==
            {m.replace(".", "/") + ".lean" for m in ROOTS} | {PHASE + "Audit.lean", PHASE + "NativeCoreAudit.lean"},
            "Phase source census differs")
    inventory = parse(files["source/" + INVENTORY])
    require(inventory["composition_parents"] == PARENTS, "Inventory composition differs")
    for label, commit in (("main", MAIN), ("dependency", PREDECESSOR), ("physical_phase", PHASE_SOURCE),
                          ("adapter", ADAPTER), ("prior_integration", PRIOR)):
        require(inventory["source_pins"][label]["commit"] == commit, "Inventory source pin differs")
    expected_phase = sorted(p for p in phase if p.startswith(PHASE))
    require([row["path"] for row in inventory["preserved_phase_files"]] == expected_phase,
            "Preserved phase inventory differs")
    return inventory, sorted(changed)


def receipts(pin, manifest, files, changed):
    require(manifest["schema"] == "continuation-equation-physical-phase-integration-0b33/v2"
            and manifest["action"] == ACTION and manifest["source_commit"] == pin["source_commit"]
            and manifest["full_action_acceptance"] is False
            and manifest["acceptance"] == "compiler-results-only-independent-original-contract-audit-and-evidence-review-required",
            "Original manifest schema or acceptance boundary differs")
    for key, expected in (("integration_source", BASE), ("main_source", MAIN),
                          ("prior_integration_source", PRIOR), ("dependency_source", PREDECESSOR),
                          ("phase_source", PHASE_SOURCE), ("adapter_source", ADAPTER),
                          ("composition_parents", PARENTS), ("contribution_manifest", CONTRIBUTION),
                          ("ci_contribution_manifest", CI_CONTRIBUTION), ("implementation_owners", list(OWNERS)),
                          ("owned_roots", ROOTS), ("audit_roots", [AUDIT]),
                          ("required_public_heads", 265), ("required_contract_definitions", 57)):
        require(manifest[key] == expected, "Original integration manifest field differs: " + key)
    expected_producer = {
        "GITHUB_REPOSITORY": REPO, "GITHUB_REF": "refs/heads/" + PRODUCER_BRANCH,
        "GITHUB_SHA": pin["source_commit"], "GITHUB_WORKFLOW_SHA": pin["workflow_sha"],
        "GITHUB_RUN_ID": str(pin["run_id"]), "GITHUB_RUN_ATTEMPT": str(pin["run_attempt"]),
        "GITHUB_EVENT_NAME": pin["event"]}
    require(manifest["producer"] == expected_producer, "Original recorded producer identity differs")
    plan, summary = parse(files["run/plan.json"]), parse(files["run/summary.json"])
    results, inherited = parse(files["run/strict-results.json"]), parse(files["run/strict-inherited.json"])
    scope = parse(files["validation/equation-phase-integration-scope.json"])
    require(plan["schema"] == "jain-lean-checkpoint-v1" and plan["action"] == ACTION
            and plan["source_commit"] == pin["source_commit"] and plan["roots"] == ROOTS
            and plan["audits"] == [AUDIT] and plan["base"] is None
            and plan["comparison_base"] is None and plan["changed_paths"] == []
            and plan["whole_project"] is False, "Original fresh plan differs")
    require(plan["source_sha256"] == {m: sha(files["source/" + m.replace(".", "/") + ".lean"]) for m in ROOTS},
            "Original planned source hashes differ")
    require(scope["source_commit"] == pin["source_commit"] and scope["owned_roots"] == list(OWNERS)
            and scope["audit_roots"] == [AUDIT] and scope["current_root_source_sha256"] == plan["source_sha256"]
            and sorted(scope["changes_since_integration"]) == changed
            and scope["required_public_heads"] == 265 and scope["required_contract_definitions"] == 57,
            "Original scope record differs")
    identity = summary["identity"]
    require(identity == manifest["identity"] and identity["schema"] == "jain-lean-checkpoint-v1"
            and identity["platform"] == "Linux" and identity["architecture"] == "x86_64"
            and identity["compiler_sha256"] == COMPILER_SHA
            and identity["configuration"] == CONFIG_HASHES, "Original compiler/configuration records differ")
    require(summary["schema"] == "jain-lean-checkpoint-v1" and summary["plan"] == plan
            and summary["status"] == manifest["build_status"] == "strict-roots-passed-review-required"
            and summary["exit_code"] == 0 and manifest["complete_fresh_receipts"] is True,
            "Original build did not complete all fresh checks")
    require(inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True
            and inherited["acceptance"] == "dependency-progress-only", "Inherited stability record differs")
    for destination, entry in inherited["borrowed"].items():
        require(PurePosixPath(destination).is_absolute()
                and PurePosixPath(entry["source"]).is_absolute()
                and HEX64.fullmatch(entry["sha256"]), "Malformed original borrowed-input record")
    records = results["records"]
    require(results["audits"] == [AUDIT] and len(records) == 35
            and {r["module"] for r in records} == set(ROOTS)
            and results["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Original receipt inventory differs")
    expected_outputs = set()
    for record in records:
        module = record["module"]
        require(record["status"] == "passed" and record["exit_code"] == 0
                and record["inputs_stable"] is True and record["compiler_sha256"] == COMPILER_SHA
                and record["source_sha256"] == plan["source_sha256"][module],
                "An original fresh receipt failed or differs")
        compiler, invocation = record["compiler_command"], record["command"]
        require(len(compiler) == 9 and compiler[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"]
                and compiler[4] == "-o" and compiler[6] == "-i"
                and invocation[1:] == compiler[1:]
                and PurePosixPath(compiler[0]).name == "lean" and PurePosixPath(invocation[0]).name == "lean",
                "Original compiler/gate command differs")
        module_path = module.replace(".", "/")
        require(compiler[-1].endswith("/" + module_path + ".lean")
                and compiler[5].endswith("/strict/" + module_path + ".olean")
                and compiler[7].endswith("/strict/" + module_path + ".ilean"),
                "Original command source or output ownership differs")
        outputs = {"strict/" + module_path + suffix for suffix in SUFFIXES}
        require(set(record["outputs_sha256"]) == outputs, "Original six-companion output inventory differs")
        expected_outputs |= {"run/" + name for name in outputs}
        for name, expected in record["outputs_sha256"].items():
            require(sha(files["run/" + name]) == expected, "An original compiled output hash differs")
        require(sha(files["run/logs/" + module + ".log"]) == record["log_sha256"],
                "An original fresh compiler log hash differs")
        require(isinstance(record["imports_sha256"], dict) and record["imports_sha256"],
                "Original imported-artifact inventory is absent")
        for path, expected in record["imports_sha256"].items():
            require(PurePosixPath(path).is_absolute() and HEX64.fullmatch(expected),
                    "Malformed original direct-input record")
            if "/strict/" in path:
                suffix = path.split("/strict/", 1)[1]
                packed = "run/strict/" + suffix
                if packed in files:
                    require(sha(files[packed]) == expected, "Included owned import differs")
                else:
                    require(path in inherited["borrowed"] and inherited["borrowed"][path]["sha256"] == expected,
                            "Original borrowed import is unbound")
    require({p for p in files if p.startswith("run/strict/")} == expected_outputs
            and len(expected_outputs) == 210, "Original strict namespace payload differs")
    for name in ("run/logs/incremental.log", "run/logs/fresh-driver.log"):
        require(name in files, "A complete original driver log is missing")
    return plan, records, inherited


def audit(files, inventory, manifest):
    census = inventory["exhaustive_owned_audit"]
    require(census["module"] == AUDIT and census["expected_owner_count"] == 34
            and census["expected_public_head_count"] == 265
            and census["expected_expanded_contract_count"] == 57
            and census["expected_kind_counts"] == KINDS
            and [r["module"] for r in census["owners"]] == list(OWNERS),
            "Original exhaustive audit census differs")
    path = "run/logs/" + AUDIT + ".log"
    raw = files[path]
    rows = {kind: [] for kind in ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")}
    for line in raw.decode("utf-8").splitlines():
        for kind in rows:
            marker = "CONTINUATION_PHYSICAL_PHASE_" + kind + " "
            if marker in line:
                rows[kind].append(parse(line.split(marker, 1)[1]))
    public = rows["PUBLIC"]
    require([{"name": r["name"], "module": r["module"], "kind": r["kind"]} for r in public]
            == census["public_heads"] and len(public) == 265
            and len({r["name"] for r in public}) == 265
            and Counter(r["kind"] for r in public) == Counter(KINDS),
            "Complete original public type inventory differs")
    for row in public:
        require(isinstance(row["type"], str) and row["type"] and "⋯" not in row["type"],
                "Incomplete original elaborated public type")
    contracts = rows["CONTRACT"]
    require([r["name"] for r in contracts] == census["expanded_contracts"]
            and len(contracts) == 57 and len({r["name"] for r in contracts}) == 57,
            "Complete original definition-body inventory differs")
    public_by_name = {r["name"]: r for r in public}
    for row in contracts:
        require(public_by_name[row["name"]]["kind"] == "definition"
                and public_by_name[row["name"]]["module"] == row["module"]
                and isinstance(row["body"], str) and row["body"] and "⋯" not in row["body"],
                "Original expanded definition is incomplete or misbound")
    declarations = rows["AXIOMS"]
    require(len({r["name"] for r in declarations}) == len(declarations) and declarations,
            "Original actual-origin declarations are absent or duplicated")
    by_owner = {owner: [] for owner in OWNERS}
    declaration_by_name = {}
    for row in declarations:
        require(row["module"] in by_owner and type(row["private"]) is bool
                and type(row["exported"]) is bool and type(row["required_public"]) is bool
                and len(set(row["axioms"])) == len(row["axioms"])
                and set(row["axioms"]) <= set(AXIOMS), "Unexpected original origin/recursive axiom")
        require(row["required_public"] == (row["name"] in public_by_name),
                "Original required-public declaration flag differs")
        by_owner[row["module"]].append(row)
        declaration_by_name[row["name"]] = row
    for name, row in public_by_name.items():
        declaration = declaration_by_name[name]
        require(declaration["module"] == row["module"] and declaration["kind"] == row["kind"]
                and declaration["exported"] is True and declaration["private"] is False
                and declaration["type_fingerprint"] == row["type_fingerprint"],
                "Original public type is not bound to its actual origin")
    require([r["module"] for r in rows["ORIGIN"]] == list(OWNERS), "Original owner summary inventory differs")
    for origin in rows["ORIGIN"]:
        ds = by_owner[origin["module"]]
        ps = [r for r in public if r["module"] == origin["module"]]
        expected = {
            "declarations": len(ds), "private": sum(r["private"] for r in ds),
            "exported": sum(r["exported"] for r in ds), "required_public": len(ps),
            "distinct_axioms": sorted({a for r in ds for a in r["axioms"]}),
            **{"required_" + plural: sum(r["kind"] == kind for r in ps)
               for kind, plural in (("theorem", "theorems"), ("definition", "definitions"),
                                    ("inductive", "inductives"), ("constructor", "constructors"))}}
        require(ds and all(origin[k] == v for k, v in expected.items() if k != "distinct_axioms")
                and len(origin["distinct_axioms"]) == len(set(origin["distinct_axioms"]))
                and sorted(origin["distinct_axioms"]) == expected["distinct_axioms"],
                "Original owner totals differ")
    require(len(rows["TOTAL"]) == 1, "Original total summary is absent or repeated")
    total = rows["TOTAL"][0]
    expected_total = {
        "modules": 34, "declarations": len(declarations),
        "private": sum(r["private"] for r in declarations),
        "exported": sum(r["exported"] for r in declarations), "required_public": 265,
        "required_theorems": 188, "required_definitions": 57, "required_inductives": 10,
        "required_constructors": 10, "allowed_axioms": AXIOMS,
        "distinct_axioms": sorted({a for r in declarations for a in r["axioms"]})}
    require(all(total[k] == v for k, v in expected_total.items() if k != "distinct_axioms")
            and len(total["distinct_axioms"]) == len(set(total["distinct_axioms"]))
            and sorted(total["distinct_axioms"]) == expected_total["distinct_axioms"],
            "Original complete audit totals differ")
    corroboration = parse(files["validation/equation-phase-integration-audit-transcript.json"])
    require(corroboration == manifest["audit_transcript"]
            and corroboration["audit_module"] == AUDIT
            and corroboration["log_sha256"] == sha(raw)
            and corroboration["inventory_corroborated"] is True
            and corroboration["row_counts"] == {k: len(v) for k, v in rows.items()}
            and corroboration["totals"] == rows["TOTAL"]
            and corroboration["acceptance"] == "transcript-counts-only-independent-audit-review-still-required",
            "Original transcript corroboration differs")
    return rows


def emit_bytes(name, data):
    # Short ASCII lines avoid losing a very long type/body to log-line limits.
    chunks = [data[offset:offset + 3072] for offset in range(0, len(data), 3072)] or [b""]
    print("PHASE_VERIFIED_STREAM " + json.dumps({
        "name": name, "bytes": len(data), "sha256": sha(data), "chunks": len(chunks),
        "encoding": "base64-of-original-bytes"}, sort_keys=True), flush=True)
    for index, chunk in enumerate(chunks):
        print("PHASE_VERIFIED_CHUNK " + json.dumps({
            "name": name, "index": index, "bytes": len(chunk), "sha256": sha(chunk),
            "data": base64.b64encode(chunk).decode("ascii")}, sort_keys=True), flush=True)
    print("PHASE_VERIFIED_STREAM_END " + json.dumps({
        "name": name, "sha256": sha(data), "chunks": len(chunks)}, sort_keys=True), flush=True)



GRAPH_REFERENCE_COMMIT = "d92059a5f356a3e652b60f7b5110242a108cac14"
GRAPH_REFERENCE_PATH = ("blueprint/evidence/continuation-physical-phase-0b33/"
                        "integration-graph-81c91c4f/analyze_graph.py")
GRAPH_REFERENCE_BLOB = "c25f3f6817e8ce03724c4e7b07695088f4f34830"
MAIN_CHANGED_MODULES = (
    "JainFirst.Unconditional.DiscCollarPreglueCloseness.RadialFromCapture",
    "JainFirst.Unconditional.DiscCollarPreglueCloseness.Shell",
)
IMPORT_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_\.]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*\Z")


def uncomment(text):
    """Lexer from the reviewed graph reference; never execute source contents."""
    out = []; i = 0; depth = 0; string = False
    while i < len(text):
        c = text[i]
        if depth:
            if text.startswith('/-', i): depth += 1; out.extend('  '); i += 2
            elif text.startswith('-/', i): depth -= 1; out.extend('  '); i += 2
            else: out.append('\n' if c == '\n' else ' '); i += 1
        elif string:
            if c == '\\' and i + 1 < len(text): out.extend('  '); i += 2
            elif c == '"': string = False; out.append(' '); i += 1
            else: out.append('\n' if c == '\n' else ' '); i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            if end < 0: out.extend(' ' * (len(text)-i)); i = len(text)
            else: out.extend(' ' * (end-i)); i = end
        elif text.startswith('/-', i): depth = 1; out.extend('  '); i += 2
        elif c == '"': string = True; out.append(' '); i += 1
        else: out.append(c); i += 1
    require(depth == 0, "Unclosed source comment")
    return ''.join(out)


def source_graph(api, pin, plan, temporary):
    """Read pinned Git objects; no checkout, Lean, cache or archive-code execution."""
    source_tree, main_tree = api.tree(pin["source_commit"]), api.tree(MAIN)
    object_dir = Path(temporary) / "producer-source.git"
    # The sole Git remote is fixed. Its authorization lives only in child env;
    # redirects, credentials helpers, hooks, replace objects and outside configs
    # are disabled. No child stderr or potentially credential-bearing error is
    # printed. The fetched object database is task-owned and temporary.
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "LC_ALL": "C.UTF-8",
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_TERMINAL_PROMPT": "0", "GIT_NO_REPLACE_OBJECTS": "1",
    }
    git_config = [
        ("core.hooksPath", os.devnull), ("credential.helper", ""),
        ("http.followRedirects", "false"), ("protocol.allow", "never"),
        ("protocol.https.allow", "always"),
        ("http.https://github.com/.extraheader", "AUTHORIZATION: basic " +
         base64.b64encode(("x-access-token:" + api.token).encode()).decode()),
    ]
    env["GIT_CONFIG_COUNT"] = str(len(git_config))
    for index, (key, value) in enumerate(git_config):
        env["GIT_CONFIG_KEY_" + str(index)] = key
        env["GIT_CONFIG_VALUE_" + str(index)] = value

    def git(*args, timeout=300):
        try:
            result = subprocess.run(
                ["git", "--git-dir=" + str(object_dir), *args], env=env,
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                timeout=timeout, check=False)
        except (OSError, subprocess.TimeoutExpired):
            raise VerificationError("Isolated source Git operation failed") from None
        require(result.returncode == 0, "Isolated source Git operation failed")
        return result.stdout

    git("init", "--bare", "--template=")
    git("remote", "add", "origin", "https://github.com/" + REPO + ".git")
    git("config", "remote.origin.promisor", "true")
    git("config", "remote.origin.partialclonefilter", "blob:limit=2097152")
    git("fetch", "--quiet", "--no-tags", "--depth=1", "--filter=blob:limit=2097152",
        "origin", pin["source_commit"], timeout=600)
    require(git("rev-parse", "FETCH_HEAD").decode().strip() == pin["source_commit"],
            "Fetched source commit differs")
    commit_data = git("cat-file", "commit", pin["source_commit"])
    require(hashlib.sha1(b"commit " + str(len(commit_data)).encode() + b"\0" + commit_data).hexdigest()
            == pin["source_commit"]
            and commit_data.splitlines()[0] == ("tree " + pin["source_tree"]).encode(),
            "Fetched source commit/tree objects differ")
    local_tree = {}
    for record in git("ls-tree", "-r", "-z", pin["source_commit"], "--",
                      "JainFirst", "JainFirst.lean").split(b"\0"):
        if record:
            metadata, path = record.split(b"\t", 1)
            mode, kind, oid = metadata.decode().split()
            name = safe_name(path.decode("utf-8"))
            require(name not in local_tree, "Duplicate local source tree path")
            local_tree[name] = (mode, kind, oid)
    require(local_tree == {path: row for path, row in source_tree.items()
                           if path == "JainFirst.lean" or path.startswith("JainFirst/")},
            "Fetched project tree and pinned producer API tree disagree")
    process = subprocess.Popen(
        ["git", "--git-dir=" + str(object_dir), "cat-file", "--batch"],
        env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    rows, seen, active, order = {}, set(), set(), []
    total_source_bytes = 0

    def read(module):
        nonlocal total_source_bytes
        if module in rows:
            return
        require((module == "JainFirst" or module.startswith("JainFirst."))
                and IMPORT_NAME.fullmatch(module),
                "Unexpected project module name")
        path = module.replace(".", "/") + ".lean"
        item = source_tree.get(path)
        require(item is not None and item[0] in ("100644", "100755") and item[1] == "blob",
                "A transitive project source is absent or not a regular Git blob: " + module)
        oid = item[2]
        require(HEX40.fullmatch(oid), "Invalid source Git blob identity")
        process.stdin.write((oid + "\n").encode())
        process.stdin.flush()
        header = process.stdout.readline(256).decode().strip().split()
        require(len(header) == 3 and header[0] == oid and header[1] == "blob"
                and header[2].isdigit(), "Source Git object response differs")
        size = int(header[2])
        require(0 <= size <= 8 * 1024**2, "Project source exceeds the read bound")
        data = process.stdout.read(size)
        require(len(data) == size and process.stdout.read(1) == b"\n"
                and git_blob(data) == oid, "Project source body differs from its producer Git blob")
        total_source_bytes += size
        require(total_source_bytes <= 256 * 1024**2 and len(rows) < 10000,
                "Project source graph exceeds its explicit read bound")
        names = []
        for line in uncomment(data.decode("utf-8")).splitlines():
            match = re.match(r"^\s*(?:(?:public|meta)\s+)*import\s+(.*)$", line)
            if match:
                terms = match.group(1).split()
                if terms and terms[0] == "all":
                    terms = terms[1:]
                for term in terms:
                    require(IMPORT_NAME.fullmatch(term), "Unparsed import token in " + module)
                    if term not in names:
                        names.append(term)
        if module in OWNERS:
            classification = "owned_implementation"
        elif module == AUDIT:
            classification = "integration_audit"
        elif path.startswith(DEPENDENCY):
            classification = ("predecessor_audit" if module.endswith(".Audit")
                              else "predecessor_implementation")
        elif path in (PHASE + "Audit.lean", PHASE + "NativeCoreAudit.lean"):
            classification = "primary_audit"
        elif main_tree.get(path) == item:
            classification = "original_pinned_main"
        else:
            raise VerificationError("Unclassified transitive project source: " + module)
        rows[module] = {
            "module": module, "path": path, "git_blob": oid, "source_sha256": sha(data),
            "bytes": size, "imports": names,
            "project_imports": [name for name in names
                                if name == "JainFirst" or name.startswith("JainFirst.")],
            "classification": classification,
        }
        if module in plan["source_sha256"]:
            require(rows[module]["source_sha256"] == plan["source_sha256"][module],
                    "Source graph and original selected-root plan disagree")

    try:
        # Iterative DFS retains the reviewed analyzer's cycle and closure checks
        # without imposing Python's recursion limit on a long valid import chain.
        for root in plan["roots"]:
            stack = [(root, False)]
            while stack:
                module, finishing = stack.pop()
                if finishing:
                    active.remove(module)
                    seen.add(module)
                    order.append(module)
                    continue
                if module in seen:
                    continue
                require(module not in active, "Cyclic transitive project imports")
                active.add(module)
                read(module)
                stack.append((module, True))
                stack.extend((dep, False) for dep in reversed(rows[module]["project_imports"]))
    finally:
        if process.stdin is not None:
            process.stdin.close()
        if process.poll() is None:
            process.terminate()
        try:
            process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=10)
    require(set(rows) == seen and len(order) == len(rows), "Incomplete source closure traversal")
    inventory = {
        "schema": "continuation-phase-producer-source-graph-0b33/v1",
        "source_commit": pin["source_commit"], "source_tree": pin["source_tree"],
        "roots": plan["roots"], "dependency_first_order": order,
        "rows": [rows[module] for module in sorted(rows)],
        "parser_reference": {"commit": GRAPH_REFERENCE_COMMIT, "path": GRAPH_REFERENCE_PATH,
                             "git_blob": GRAPH_REFERENCE_BLOB},
        "qualification": "pinned source import graph only; no compiler or cache acceptance",
    }
    raw = (json.dumps(inventory, indent=2, sort_keys=True) + "\n").encode()
    summary = {
        "source_commit": pin["source_commit"], "source_tree": pin["source_tree"],
        "roots": len(plan["roots"]), "project_modules": len(rows),
        "source_bytes_rehashed": total_source_bytes, "inventory_sha256": sha(raw),
        "classification": dict(sorted(Counter(r["classification"] for r in rows.values()).items())),
        "current_main_changed_module_membership": {m: m in rows for m in MAIN_CHANGED_MODULES},
        "readback_main_present":
            "JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback.Main" in rows,
        "source_graph_verified": True, "compiled_here": False,
        "dependency_artifact_qualification": False,
    }
    return raw, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", type=Path, required=True)
    args = parser.parse_args()
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_REF") == "refs/heads/" + VERIFY_BRANCH,
            "Verifier must run on its separate guarded branch")
    verifier = {key: os.environ.get(key) for key in ENV_KEYS}
    require(all(verifier.values()), "Real verifier event identity is incomplete")
    pin, pin_bytes = pins(args.pins)
    require(str(pin["run_id"]) != verifier["GITHUB_RUN_ID"], "Producer and verifier runs must differ")
    api = GitHub()
    original = producer(api, pin)
    with tempfile.TemporaryDirectory(prefix="jain-phase-artifact-verify-0b33-") as temporary:
        path = Path(temporary) / "original.zip"
        api.download("/actions/artifacts/" + str(pin["artifact_id"]) + "/zip", path,
                     pin["artifact_zip_bytes"], pin["artifact_zip_sha256"])
        manifest, files = archive(path, pin)
        inventory, changed = source_binding(api, pin, manifest, files)
        plan, records, inherited = receipts(pin, manifest, files, changed)
        rows = audit(files, inventory, manifest)
        graph_bytes, graph_summary = source_graph(api, pin, plan, temporary)
        report = {
            "schema": "continuation-phase-original-artifact-verification-0b33/v1",
            "producer": original, "verifier": verifier, "pins_sha256": sha(pin_bytes),
            "verifier_script_sha256": sha(Path(__file__).read_bytes()),
            "original_evidence_tar_sha256": pin["evidence_tar_sha256"],
            "original_manifest_sha256": sha(files["manifest.json"]),
            "original_files_verified": len(manifest["files"]), "fresh_roots": len(records),
            "owned_companions_verified": 210, "audit_row_counts": {k: len(v) for k, v in rows.items()},
            "archive_integrity_verified": True, "source_and_receipt_consistency_verified": True,
            "complete_transcript_verified": True, "full_action_acceptance": False,
            "independent_mathematical_review": "pending",
            "compiler_binary_rehashed_here": False,
            "compiler_identity": "original records match preserved official compiler SHA; no compiler installed or run",
            "omitted_dependency_payloads_rehashed": False,
            "dependency_limit": "original stable-input records verified as records; absent dependency bodies not rehashed",
            "source_graph": graph_summary,
            "graph_limit": "separate source closure reconstructed from exact producer Git blobs; inherited namespace is not used as an import graph"}
        print("PHASE_ARTIFACT_VERIFICATION " + json.dumps(report, sort_keys=True), flush=True)
        stop_token = "phase-" + secrets.token_hex(16)
        print("::stop-commands::" + stop_token, flush=True)
        streams = [
            "manifest.json", "run/plan.json", "run/summary.json", "run/strict-results.json",
            "run/strict-inherited.json", "validation/equation-phase-integration-scope.json",
            "validation/equation-phase-integration-audit-transcript.json",
            "source/" + INVENTORY, "run/logs/" + AUDIT + ".log",
        ]
        for name in streams:
            emit_bytes(name, files[name])
        emit_bytes("verification/producer-source-graph.json", graph_bytes)
        print("::" + stop_token + "::", flush=True)
        print("PHASE_ARTIFACT_VERIFICATION_END " + json.dumps({
            "streams": len(streams) + 1, "producer_run_id": pin["run_id"],
            "independent_mathematical_review": "pending", "full_action_acceptance": False},
            sort_keys=True), flush=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Network failures can carry signed redirect URLs; never dump tracebacks.
        message = str(error) if isinstance(error, VerificationError) else type(error).__name__
        print("PHASE_ARTIFACT_VERIFICATION_FAILED " + json.dumps({"error": message}), flush=True)
        raise SystemExit(1)
