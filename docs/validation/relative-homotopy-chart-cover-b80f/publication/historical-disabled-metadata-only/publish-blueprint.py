#!/usr/bin/env python3
"""Draft fail-closed publisher for one reviewed chart-cover metadata transition.
It never compiles Lean, grants mathematical acceptance, updates main, or merges a PR.
Activation requires separately authored exact-source gate and independent approvals.
"""
import argparse
import base64
from collections import Counter
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/relative-homotopy-chart-cover-publish-b80f"
ACTION = "continuation-analysis--parameter-chart-cover"
KEY = "relativeHomotopyChartCoverB80f"
PREFIX = "JainFirst/Unconditional/RelativeHomotopyChartCover/"
OWNED = {PREFIX + n + ".lean" for n in (
    "Charts", "Families", "Reassociate", "NativeCarrier", "Weighted", "Native",
    "Carriers", "Selected", "AllProblems", "Aggregate", "Audit")}
META = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/atomic/manifest.json", "blueprint/evidence/complete-source-audit.json")
FROZEN = ("blueprint/frozen.json", "blueprint/frozen.lock.json",
          "blueprint/frozen_layout.json", "blueprint/layout_areas.json")
GENERATED = ("blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html")
HISTORY = "blueprint/atomic/history/relative-homotopy-chart-cover-b80f-before.json"
EVIDENCE = "blueprint/evidence/relative-homotopy-chart-cover-b80f/publication-receipt.json"
CRITICAL = ("JainFirst", "JainFirst.lean", "tools/lean", "ci/lean",
            "lean-toolchain", "lakefile.toml", "lake-manifest.json")
SHA = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def read_json(path):
    data = path.read_bytes()
    require(len(data) <= 16 * 1024**2, "JSON byte limit exceeded")
    return data, json.loads(data, object_pairs_hook=unique,
                           parse_constant=lambda _: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))

def safe(repo, name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and p.as_posix() == name and ".." not in p.parts
            and "\\" not in name and p.parts, "Unsafe repository path")
    path = repo.joinpath(*p.parts)
    require(path.resolve().is_relative_to(repo)
            and not any(q.is_symlink() for q in [path, *path.parents] if q.is_relative_to(repo)),
            "Symlink or escaping repository path")
    return path

def git(repo, *args, env=None):
    return subprocess.check_output(["git", *args], cwd=repo, env=env, text=True).strip()

def json_pin(repo, value):
    require(isinstance(value, dict) and set(value) == {"path", "sha256"}
            and SHA.fullmatch(value["sha256"] or ""), "Invalid immutable JSON pin")
    data, parsed = read_json(safe(repo, value["path"]))
    require(digest(data) == value["sha256"], "Pinned JSON bytes differ")
    return parsed

def activation(pins, patch):
    require(pins.get("schema") == "b80f-chart-cover-publication-pins/v1"
            and pins.get("enabled") is True, "Publication is disabled")
    require(patch.get("schema") == "jain-b80f-conditional-node-publication/v1"
            and patch.get("draftOnly") is False and patch.get("publishable") is True,
            "Draft node patch cannot activate publication")
    require(patch["action"] == ACTION and patch["ownedMetadataKey"] == KEY, "Foreign action")
    a = patch["acceptance"]
    require(all(value is not None for value in a.values()), "Acceptance/source pins remain unset")
    require(not patch["sourceReviewCandidate"]["requiresFinalSourceAndLineRebinding"],
            "Source checks and line references have not been finalized")
    require(COMMIT.fullmatch(a["acceptedSourceCommit"] or "")
            and COMMIT.fullmatch(a["acceptedSourceTree"] or "")
            and set(a["acceptedSourceMap"]) == OWNED
            and all(SHA.fullmatch(h or "") for h in a["acceptedSourceMap"].values()),
            "Invalid exact-source acceptance map")
    require(set(pins["latestMain"]) == {"commit", "tree"}
            and all(COMMIT.fullmatch(v or "") for v in pins["latestMain"].values()),
            "Latest reviewed main is not pinned")
    return a

def action_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return digest(json.dumps({k: v for k, v in node.items() if k not in generated},
                             ensure_ascii=False, sort_keys=True).encode())

def at_node(data):
    rows = [n for n in data["nodes"] if n["id"] == ACTION]
    require(len(rows) == 1, "Expected exactly one target node")
    return rows[0]

def write_json(path, value, new=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb" if new else "wb") as stream:
        stream.write(encoded(value))

def unchanged_except(before, after, allowed):
    require({k: v for k, v in before.items() if k not in allowed}
            == {k: v for k, v in after.items() if k not in allowed},
            "Unexpected JSON leaf changed")

def checked_publication_inputs(repo, source, inputs):
    workflow = ".github/workflows/relative-chart-cover-publication-b80f.yml"
    require(isinstance(inputs, list) and inputs and len(inputs) == len(set(inputs))
            and workflow in inputs and all(isinstance(p, str) and (p == workflow
                or p.startswith("docs/validation/relative-homotopy-chart-cover-b80f/publication/")
                or p.startswith("blueprint/evidence/relative-homotopy-chart-cover-b80f/")) for p in inputs),
            "Publication input path pins are incomplete or foreign")
    require(set(git(repo, "diff", "--no-renames", "--name-only", source, "HEAD").splitlines()) == set(inputs),
            "Complete publication ancestry diff differs from exact owned input paths")
    for path in inputs:
        require(safe(repo, path).is_file(), "Publication input is absent or unsafe")

# This optional mode permits only independently reviewed metadata/paper integration.
# It is deliberately stricter than an added-module or dependency-equivalence mode.
INTEGRATION_CRITICAL = ("JainFirst", "JainFirst.lean", "tools", "ci", ".github",
                        "AGENTS.md", "lean-toolchain", "lakefile.toml", "lake-manifest.json")

def git_entries(repo, ref):
    raw = subprocess.check_output(["git", "ls-tree", "-r", "-z", "--full-tree", ref], cwd=repo)
    require(len(raw) <= 32 * 1024**2 and (not raw or raw.endswith(b"\0")),
            "Git tree inventory exceeds bound or is incomplete")
    result = {}
    for record in raw.split(b"\0")[:-1]:
        header, name = record.split(b"\t", 1)
        mode, kind, blob = header.decode("ascii").split(" ")
        path = name.decode("utf-8")
        p = PurePosixPath(path)
        require(path and not p.is_absolute() and p.as_posix() == path
                and ".." not in p.parts and "\\" not in path
                and not any(c in path for c in "\r\n\t") and path not in result
                and COMMIT.fullmatch(blob), "Unsafe or duplicate Git tree entry")
        result[path] = {"mode": mode, "type": kind, "git_blob": blob}
    return result

def critical_entries(entries):
    return {p: value for p, value in entries.items()
            if any(p == root or p.startswith(root + "/") for root in INTEGRATION_CRITICAL)}

def integration_owned_path(path):
    return (path in OWNED
            or path == "ci/lean/contributions/relative-homotopy-chart-cover-b80f.json"
            or path == ".github/workflows/relative-chart-cover-validation-b80f.yml"
            or path.startswith("docs/validation/relative-homotopy-chart-cover-b80f/"))

def metadata_integration_path(path):
    # Exact changed entries must additionally be accepted by the independent review.
    # No Lean source or compiled artifact can enter through a documentation prefix.
    name = PurePosixPath(path).name.lower()
    native = (".lean", ".olean", ".olean.private", ".olean.server", ".ilean", ".ir",
              ".ir.sig", ".trace", ".c", ".o", ".obj", ".so", ".dylib", ".dll", ".a")
    return ((path in {"README.md", "leftover_plan.md"}
             or any(path.startswith(root) for root in ("blueprint/", "docs/", "paper/")))
            and not name.endswith(native)
            and not any(name.endswith(suffix + ".hash") for suffix in native))

def checked_source_integration(repo, source, a, latest, value):
    if value is None:
        subprocess.run(["git", "merge-base", "--is-ancestor", latest["commit"], source],
                       cwd=repo, check=True)
        subprocess.run(["git", "merge-base", "--is-ancestor", source, "HEAD"],
                       cwd=repo, check=True)
        return source, None
    require(isinstance(value, dict)
            and set(value) == {"mode", "commit", "tree", "review"}
            and value["mode"] == "reviewed-metadata-only-main"
            and isinstance(value["commit"], str) and COMMIT.fullmatch(value["commit"])
            and isinstance(value["tree"], str) and COMMIT.fullmatch(value["tree"]),
            "Invalid independently reviewed metadata-only integration pin")
    integrated = value["commit"]
    require(git(repo, "rev-parse", integrated + "^{tree}") == value["tree"],
            "Reviewed integration tree differs")
    for ancestor, descendant in ((source, integrated), (latest["commit"], integrated),
                                 (integrated, "HEAD")):
        subprocess.run(["git", "merge-base", "--is-ancestor", ancestor, descendant],
                       cwd=repo, check=True)
    review = json_pin(repo, value["review"])
    require(review.get("schema") == "b80f-chart-cover-metadata-only-integration-review/v1"
            and review.get("decision") == "approved" and review.get("action") == ACTION
            and review.get("acceptedSource") ==
                {"commit": source, "tree": a["acceptedSourceTree"]}
            and review.get("latestMain") == latest
            and review.get("integration") ==
                {"commit": integrated, "tree": value["tree"]}
            and review.get("mathematicalAcceptanceSha256") ==
                a["independentMathematicalAcceptanceSha256"]
            and review.get("unchangedCriticalRoots") == list(INTEGRATION_CRITICAL)
            and review.get("metadataOnlyImportResolutionUnchanged") is True
            and review.get("noMathematicalAcceptanceInferredFromIntegration") is True,
            "Missing exact independent integration review; proof identity cannot be relabeled")
    accepted_entries = git_entries(repo, source)
    latest_entries = git_entries(repo, latest["commit"])
    integrated_entries = git_entries(repo, integrated)
    accepted_critical = critical_entries(accepted_entries)
    require(critical_entries(integrated_entries) == accepted_critical,
            "Integration changed, added or removed accepted critical source/control entries")
    critical_digest = digest(json.dumps(accepted_critical, sort_keys=True,
                                       separators=(",", ":")).encode())
    require(review.get("criticalEntriesSha256") == critical_digest,
            "Independent review does not bind the complete unchanged critical inventory")
    owned_overlay = {p: row for p, row in accepted_entries.items()
                     if p not in latest_entries and integration_owned_path(p)}
    require(all(row["type"] == "blob" and row["mode"] in {"100644", "100755"}
                for row in owned_overlay.values()), "Owned overlay contains a link or nonregular file")
    expected = dict(latest_entries)
    expected.update(owned_overlay)
    require(integrated_entries == expected,
            "Integration must preserve the entire latest-main tree plus accepted-only owned files")
    require(review.get("acceptedOnlyOwnedEntries") == owned_overlay,
            "Independent review does not bind the exact owned overlay")
    changes = [{"path": p, "before": accepted_entries.get(p), "after": integrated_entries.get(p)}
               for p in sorted(set(accepted_entries) | set(integrated_entries))
               if accepted_entries.get(p) != integrated_entries.get(p)]
    require(all(metadata_integration_path(row["path"])
                and all(entry is None or (entry["type"] == "blob"
                        and entry["mode"] in {"100644", "100755"})
                        for entry in (row["before"], row["after"])) for row in changes),
            "Integration contains a nonmetadata change, source artifact or link")
    require(review.get("metadataChanges") == changes,
            "Complete metadata-only path/mode/blob inventory differs from independent review")
    return integrated, {"mode": value["mode"], "commit": integrated, "tree": value["tree"],
                        "review": value["review"], "criticalEntriesSha256": critical_digest,
                        "metadataChangedPathCount": len(changes),
                        "qualification": "Metadata/paper integration only; accepted source remains the separately recorded genuine compiled commit."}

def prepare(repo, pins_path):
    pin_raw, pins = read_json(pins_path)
    require(pins.get("schema") == "b80f-chart-cover-publication-pins/v1"
            and pins.get("enabled") is True, "Publication is disabled")
    patch_raw, patch = read_json(safe(repo, pins["patch"]["path"]))
    require(SHA.fullmatch(pins["patch"]["sha256"] or "")
            and digest(patch_raw) == pins["patch"]["sha256"], "Final patch hash differs")
    a = activation(pins, patch)  # No Git writes, metadata edits or builder run precedes this.
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Wrong repository or branch")
    tip = git(repo, "rev-parse", "HEAD")
    require(tip == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA")
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_WORKFLOW_REF") == REPOSITORY +
                "/.github/workflows/relative-chart-cover-publication-b80f.yml@refs/heads/" + BRANCH,
            "Checkout differs from the genuine dedicated push workflow producer")
    require(git(repo, "remote", "get-url", "origin") in
            {"https://github.com/" + REPOSITORY, "https://github.com/" + REPOSITORY + ".git"},
            "Unexpected publication remote")
    require(not git(repo, "status", "--porcelain", "--untracked-files=all"), "Checkout is not clean")
    latest = pins["latestMain"]
    require(git(repo, "ls-remote", "origin", "refs/heads/main").split()[0] == latest["commit"],
            "Main advanced; preserve and review its changes before publication")
    require(patch["base"]["commit"] == latest["commit"] and patch["base"]["tree"] == latest["tree"]
            and git(repo, "rev-parse", latest["commit"] + "^{tree}") == latest["tree"],
            "Reviewed base/tree mismatch")
    source = a["acceptedSourceCommit"]
    require(git(repo, "rev-parse", source + "^{tree}") == a["acceptedSourceTree"],
            "Accepted source tree mismatch")
    publication_base, integration_record = checked_source_integration(
        repo, source, a, latest, pins.get("sourceIntegration"))
    require(not git(repo, "diff", "--name-only", source, "HEAD", "--", *CRITICAL),
            "Publication checkout changed accepted Lean/controllers/configuration")
    checked_publication_inputs(repo, publication_base, pins["publicationInputPaths"])
    for path, h in a["acceptedSourceMap"].items():
        require(digest(safe(repo, path).read_bytes()) == h, "Accepted owned source differs")

    approval = json_pin(repo, pins["independentPatchApproval"])
    require(approval.get("decision") == "approved" and approval.get("action") == ACTION
            and approval.get("sourceCommit") == source
            and approval.get("patchSha256") == digest(patch_raw),
            "Final patch lacks its separately pinned independent approval")
    require(a["independentPatchApproval"] == pins["independentPatchApproval"]["path"],
            "Patch approval path mismatch")
    acceptance = json_pin(repo, {"path": a["independentMathematicalAcceptancePath"],
                                "sha256": a["independentMathematicalAcceptanceSha256"]})
    require(acceptance.get("decision") == "accepted" and acceptance.get("action") == ACTION
            and acceptance.get("sourceCommit") == source and acceptance.get("freshRootCount") == 11
            and acceptance.get("originalContractAccepted") is True,
            "Missing separately accepted original mathematical contract/evidence")
    summary = json_pin(repo, a["fullFreshGateReceipt"])
    roots = {p[:-5].replace("/", ".") for p in OWNED}
    require(summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0
            and summary["plan"]["source_commit"] == source and summary["plan"]["action"] == ACTION
            and len(summary["plan"]["roots"]) == 11 and set(summary["plan"]["roots"]) == roots
            and summary["plan"]["audits"] == ["JainFirst.Unconditional.RelativeHomotopyChartCover.Audit"]
            and summary["plan"]["source_sha256"] == {
                p[:-5].replace("/", "."): h for p, h in a["acceptedSourceMap"].items()},
            "Full exact-source eleven-root gate receipt differs")
    audit = json_pin(repo, a["fullAuditReceipt"])
    require(audit.get("decision") == "accepted" and audit.get("sourceCommit") == source
            and audit.get("publicHeads") == 64 and audit.get("definitionBodies") == 17
            and audit.get("constructorTypes") == 2 and audit.get("recursiveAxiomAuditAccepted") is True
            and set(audit.get("allowedAxioms", [])) == {"propext", "Classical.choice", "Quot.sound"},
            "Complete independently accepted semantic/axiom audit is missing")
    archive_manifest = json_pin(repo, a["originalEvidenceArchiveManifest"])
    archive_digest = archive_manifest.get("archive_sha256")
    accepted_digest = acceptance.get("archiveSha256")
    require(isinstance(archive_digest, str) and SHA.fullmatch(archive_digest)
            and isinstance(accepted_digest, str) and SHA.fullmatch(accepted_digest)
            and archive_digest == accepted_digest,
            "Accepted original evidence archive digest is absent, malformed or different")

    for path in META:
        require(git(repo, "hash-object", "--", path) == patch["base"]["metadataBlobs"][path]["git_blob"],
                "Base metadata drift")
    frozen = {row["path"]: row["git_blob"] for row in patch["base"]["frozenBlobs"]}
    require(set(frozen) == set(FROZEN), "Incomplete frozen-position pins")
    for path, blob in frozen.items():
        require(git(repo, "hash-object", "--", path) == blob, "Frozen source differs")
    require(set(pins["builderSha256"]) == {"blueprint/build.py", "blueprint/template.html",
            "blueprint/archive_template.html", "blueprint/organized_layout.py"}, "Incomplete builder controls")
    for path, h in pins["builderSha256"].items():
        require(SHA.fullmatch(h or "") and digest(safe(repo, path).read_bytes()) == h,
                "Reviewed ordinary builder control differs")

    before = {path: read_json(safe(repo, path))[1] for path in META}
    after = deepcopy(before)
    old, node = patch["before"], patch["afterCandidate"]
    require(at_node(before[META[0]]) == at_node(before[META[1]]) == old
            and action_digest(old) == patch["beforeReviewedActionDigest"], "Original full target differs")
    require(old["status"] == "open" and node["status"] == "conditional", "Only reviewed Conditional transition allowed")
    unchanged_except(old, node, {"status", "files", "evidence", "conditionalOn"})
    require(node["files"] == old["files"] + sorted(OWNED)
            and node["needs"] == old["needs"] == patch["requiredPrerequisites"]
            and [x["node"] for x in node["conditionalOn"]] == ["continuation-analysis--parameter-sections"],
            "Original files, witnesses, prerequisites or conditional inputs changed")
    require(action_digest(node) == a["finalNodeDigest"], "Final accepted target digest differs")
    require("PRIVATE CANDIDATE" not in node["evidence"] and node["evidence"].strip(),
            "Private candidate evidence cannot be published")
    payloads = patch["acceptedMetadataPayloads"]
    require(set(payloads) == {"catalogueSourceEvidence", "manifestPacket", "activeContract", "auditPacket"},
            "Final reviewed metadata payloads are incomplete")
    for path in META[:2]:
        rows = after[path]["nodes"]
        rows[next(i for i, n in enumerate(rows) if n["id"] == ACTION)] = deepcopy(node)
    require(KEY not in before[META[1]].get("sourceEvidence", {})
            and KEY not in before[META[2]] and KEY not in before[META[3]],
            "Owned publication key already exists; review its prior history")
    after[META[1]].setdefault("sourceEvidence", {})[KEY] = payloads["catalogueSourceEvidence"]
    after[META[2]][KEY] = payloads["manifestPacket"]
    after[META[3]]["activeContracts"][ACTION] = payloads["activeContract"]
    require(payloads["activeContract"]["nodeSha256"] == action_digest(node)
            and payloads["activeContract"]["sourceChecks"]
            and KEY in payloads["activeContract"]["reviewBasis"], "Final action source review is incomplete")
    after[META[3]]["sourceSha256"].update(a["acceptedSourceMap"])
    after[META[3]]["statusCounts"] = dict(Counter(n["status"] for n in after[META[0]]["nodes"]))
    after[META[3]][KEY] = payloads["auditPacket"]
    # Whole-object comparisons enforce the exact allowed leaves, including every peer/historical record.
    for path in META[:2]:
        require([n["id"] for n in before[path]["nodes"]] == [n["id"] for n in after[path]["nodes"]],
                "Action inventory/order changed")
        require([n for n in before[path]["nodes"] if n["id"] != ACTION]
                == [n for n in after[path]["nodes"] if n["id"] != ACTION], "Peer node changed")
        require([n["needs"] for n in before[path]["nodes"]] == [n["needs"] for n in after[path]["nodes"]],
                "Prerequisite edges changed")
    unchanged_except(before[META[0]], after[META[0]], {"nodes"})
    unchanged_except(before[META[1]], after[META[1]], {"nodes", "sourceEvidence"})
    require({k:v for k,v in after[META[1]]["sourceEvidence"].items() if k != KEY}
            == before[META[1]].get("sourceEvidence", {}), "Prior source evidence changed")
    unchanged_except(before[META[2]], after[META[2]], {KEY})
    unchanged_except(before[META[3]], after[META[3]], {"activeContracts", "sourceSha256", "statusCounts", KEY})
    require({k:v for k,v in after[META[3]]["activeContracts"].items() if k != ACTION}
            == {k:v for k,v in before[META[3]]["activeContracts"].items() if k != ACTION},
            "Peer active-contract review changed")
    require({k:v for k,v in after[META[3]]["sourceSha256"].items() if k not in OWNED}
            == {k:v for k,v in before[META[3]]["sourceSha256"].items() if k not in OWNED},
            "Peer source fingerprint changed")
    forbidden = set(patch["forbiddenChangedPaths"]) | set(FROZEN) | set(pins["builderSha256"])
    unchanged_files = {p: safe(repo,p).read_bytes() if safe(repo,p).exists() else None for p in forbidden}
    require(not safe(repo,HISTORY).exists() and not safe(repo,EVIDENCE).exists(), "Owned history/evidence exists")
    write_json(safe(repo,HISTORY), {"action": ACTION, "base": patch["base"], "node": old,
               "activeContract": before[META[3]]["activeContracts"][ACTION]}, new=True)
    for path in META:
        write_json(safe(repo,path), after[path])
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    subprocess.run(["python3", "blueprint/build.py"], cwd=repo, env=env, check=True)
    for path in META:
        require(read_json(safe(repo,path))[1] == after[path],
                "Builder changed reviewed metadata objects")
    for path, data in unchanged_files.items():
        require((safe(repo,path).read_bytes() if safe(repo,path).exists() else None) == data,
                "Frozen/history/builder control changed during ordinary render")
    require(not git(repo, "diff", "--name-only", source, "HEAD", "--", *CRITICAL),
            "Accepted source/control commits changed")
    require(not git(repo, "diff", "--name-only", "--", *CRITICAL), "Builder modified Lean/controllers/config")
    receipt = {"schema":"b80f-blueprint-publication/v1","action":ACTION,"status":"conditional",
               "sourceCommit":source,"sourceTree":a["acceptedSourceTree"],"reviewedMain":latest,
               "sourceIntegration":integration_record,
               "workflowProducer":tip,"patchSha256":digest(patch_raw),
               "mathematicalAcceptanceSha256":a["independentMathematicalAcceptanceSha256"],
               "finalNodeSha256":action_digest(node),"frozenGitBlobs":frozen,
               "builderSha256":pins["builderSha256"],
               "statusCounts":after[META[3]]["statusCounts"],
               "generatedSha256":{p:digest(safe(repo,p).read_bytes()) for p in GENERATED},
               "qualification":"Previously accepted source/evidence attached by ordinary builder; no acceptance inferred from rendering."}
    write_json(safe(repo,EVIDENCE), receipt, new=True)
    allowed = set(META) | set(GENERATED) | {HISTORY, EVIDENCE}
    changed = set(git(repo, "diff", "--name-only").splitlines())
    changed.update(git(repo, "ls-files", "--others", "--exclude-standard").splitlines())
    require(changed <= allowed and set(META) <= changed, "Unexpected publication output path")
    return pins, tip, source, sorted(changed), receipt

def publish(repo, pins, tip, source, changed):
    require(os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH, "Publication branch guard failed")
    require(git(repo, "ls-remote", "origin", "refs/heads/main").split()[0] == pins["latestMain"]["commit"],
            "Main changed during render")
    require(git(repo, "ls-remote", "origin", "refs/heads/" + BRANCH).split()[0] == tip,
            "Publication branch lease changed")
    subprocess.run(["git", "add", "--", *changed], cwd=repo, check=True)
    require(set(git(repo, "diff", "--cached", "--name-only").splitlines()) == set(changed), "Staged path inventory differs")
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    subprocess.run(["git", "commit", "-m", "Record conditional chart cover and accepted evidence"], cwd=repo, check=True)
    commit = git(repo, "rev-parse", "HEAD")
    require(git(repo, "rev-parse", "HEAD^") == tip, "Publication commit is not the reviewed producer child")
    env = os.environ.copy()
    token = env.pop("GH_TOKEN", None)
    require(token, "Expected scoped GitHub Actions write token")
    auth = base64.b64encode(("x-access-token:" + token).encode()).decode()
    env["GIT_CONFIG_COUNT"] = "1"
    env["GIT_CONFIG_KEY_0"] = "http.https://github.com/.extraheader"
    env["GIT_CONFIG_VALUE_0"] = "AUTHORIZATION: basic " + auth
    # Ordinary fast-forward push to one literal owned branch; never main or a PR source ref.
    subprocess.run(["git", "push", "--porcelain", "origin", "HEAD:refs/heads/" + BRANCH],
                   cwd=repo, env=env, check=True)
    require(git(repo, "ls-remote", "origin", "refs/heads/" + BRANCH).split()[0] == commit, "Published ref differs")
    return {"commit":commit,"branch":BRANCH,"acceptedSourceCommit":source,
            "rootReviewRequiredBeforePrimaryPRUpdate":True}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", type=Path, required=True)
    parser.add_argument("--publish", action="store_true")
    args=parser.parse_args()
    repo=Path.cwd().resolve()
    pins,tip,source,changed,receipt=prepare(repo,args.pins.resolve())
    result=publish(repo,pins,tip,source,changed) if args.publish else {"prepared":True,"changed":changed}
    print(json.dumps(result,sort_keys=True,indent=2))

if __name__=="__main__":
    main()
