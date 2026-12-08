#!/usr/bin/env python3
"""Release exactly the merged equation reservation through unreferenced Git objects.

Temporary owned PR110 controller. Never updates a ref, PR, node, or proof source.
All runtime pins are fixed and independently reviewed before execution.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener

REPO = "gexahedron/unit-vector-flows-lean"
CONTROL_PR = 110
CONTROL_BASE = "bbf084a0aef7ff4d440f7035809d75723118b768"
BRANCH = "codex/trine-integrate-objects-20261208-6e3577"
HELPER = "tools/review/trine_release_equation_claim_6e3577.py"
WORKFLOW = ".github/workflows/trine-integrate-objects-6e3577.yml"
CLAIM_PATH = "blueprint/coordination.md"
ACTION = "ordinary-low-dimensional-compactification--trine-equation-passage"
PUBLICATION_HEAD = "fbbff36354c8f176b81d25639370dab4bdd0c24d"
PUBLICATION_BRANCH = "codex/publish-trine-equation-20261207-6e3577"
CI_RUN = 48009439475
CI_ATTEMPT = 1
CI_JOB = 147283506458
CI_WORKFLOW = ".github/workflows/lean-ci.yml"
ACCEPTANCE_SHA256 = "a86a5d4c44d3c7b6e1294964fbbde9253b2fd2b0dec921c749d57dbeb0cacafc"
PINS = json.loads(r'''{
  "currentCommit": "ab21d12420f528cdf964a038b4bc7ddb8d399987",
  "currentTree": "3b47b418d68289eef3a7d715753ee2fb19c1a08d",
  "mergeCommit": "cf7e84d63505a4b1bc027211b93d0f09cd8cf34e",
  "coordinationBefore": {
    "gitBlobSha": "e8af70a01f4e65ae7e7e1a18f53eea15fae0eb97",
    "sha256": "9f5c408624ce7ea979671017627d1649eae6147a8da3dfb47cdad3d51088b3e8",
    "bytes": 278838
  },
  "coordinationAfter": {
    "sha256": "984eeb15853a08787651637f4fb4a6301a946b357b155a0922348c1d69d8319c",
    "bytes": 278343
  },
  "finalReview": {
    "gitBlobSha": "0c6dc5a506bae5c44ccf197ae1e9f12e079f322e",
    "sha256": "226ab8703e05c7ae4a305eb2ee73c80fd8347105389ff58d701590d7245f040e",
    "bytes": 23904
  },
  "finalReviewBindings": [
    {
      "path": [
        "schema"
      ],
      "expected": "trine-standard-ci-execution-observation/v1"
    },
    {
      "path": [
        "decision"
      ],
      "expected": "OBSERVED_FINAL_STANDARD_CI_SUCCESS"
    },
    {
      "path": [
        "run",
        "id"
      ],
      "expected": 48009439475
    },
    {
      "path": [
        "run",
        "attempt"
      ],
      "expected": 1
    },
    {
      "path": [
        "run",
        "job_id"
      ],
      "expected": 147283506458
    },
    {
      "path": [
        "source",
        "head"
      ],
      "expected": "fbbff36354c8f176b81d25639370dab4bdd0c24d"
    },
    {
      "path": [
        "source",
        "logged_checkout_and_plan_commit"
      ],
      "expected": "413a81efd4c0c73306ca20f654e29ccb474ce076"
    },
    {
      "path": [
        "source",
        "workflow_sha256"
      ],
      "expected": "1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45"
    },
    {
      "path": [
        "source",
        "ci_controller_sha256"
      ],
      "expected": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
    }
  ]
}''')
OLD_PARAGRAPH = "Active Codex local-S equation-passage lane (7 Dec, session `6e35771f3037`): Published exact reviewed proof at `e0c3591d69ed3b004d06b60526d035153b4f7655` on its separate contribution branch. Immutable-pin helper PR #96, run `47903016041`, completed equation job `146920592195` successfully: all four fresh roots, exhaustive originating-declaration audit and expanded original-contract consumer passed. The overall run is still compiling the separate selection job; completed-run review, full independent artifact acceptance and fresh publication CI remain pending. The exact source-execution ZIP is preserved at [archive commit f51c49f](https://github.com/gexahedron/unit-vector-flows-lean/tree/f51c49f76e80ec4f41c7abeff8d8896bc24b19a0/blueprint/evidence/trine-validation-6e3577/archives/equation), SHA256 `60777d0dc86b43152459c857f9cd73e7b52215af8244e666cea69ea6efb62708`, as 27 verified parts. This is evidence preservation, not mathematical acceptance; all three session action reservations remain active.  CLAIMED exactly `ordinary-low-dimensional-compactification--trine-equation-passage`. Construct the actual original local-S translated-limit equation-passage property from the published small-energy gradient estimate and generic equation-passage upgrade, preserving the same datum, full chords, weight, branes, subsequence and translations. Additive sources only under `JainFirst/Unconditional/NativeTrineEquationPassage/`, with a unique single-action contribution manifest and exhaustive actual-origin audit. The stage index-two, chain-to-native convergence, compactification assembly, collars, disc and continuation actions remain unclaimed by this lane. No supplied target equation-passage or target limit-solution premise earns proof credit. Fresh exact-source strict compilation, exhaustive standard-three-axiom audit and independent original-contract/manuscript/evidence review precede any acceptance or status change. Preserve all concurrent claims and frozen graph positions."
REPLACEMENT_TEMPLATE = "Completed Codex local-S equation-passage lane (8 Dec, session `6e35771f3037`): RELEASED exactly `ordinary-low-dimensional-compactification--trine-equation-passage`. [PR #106](https://github.com/gexahedron/unit-vector-flows-lean/pull/106) merged as `MERGE_SHA`; original reviewed proof `e0c3591d69ed3b004d06b60526d035153b4f7655`, accepted publication head `fbbff36354c8f176b81d25639370dab4bdd0c24d`. Final combined Lean CI run `48009439475`, attempt 1, job `147283506458` passed the four fresh strict roots, exhaustive audit of 13 originating declarations and expanded original-contract consumer, with only `Classical.choice`, `Quot.sound` and `propext`. [Accepted source, compiler/audit evidence and independent reviews](evidence/trine-equation-passage-6e3577/acceptance.json) retain the original datum, full chords, branes, translated sequence and limit. The positive local energy threshold precedes the sequence and finite exceptional set; the same-sequence conclusion proves the original Floer equation, both boundary conditions, smoothness and all chart derivatives off that set. No new extraction or change of the retained exponential weight occurs. Removing concentration, global finite energy/ends, filled-profile construction and the full compactification remain separate obligations. The common compactness-selection and index-two-breaking reservations of this session remain active and their nodes Open. No peer claim, source or frozen layout was changed."
PRESERVED_CLAIMS = {
    "Active Codex common local-S compactness-selection lane (7 Dec, session `6e35771f3037`)": "5569c43a1679b87ab2c07b265a234af7a6abe28506a096dddc4354b2c20840ee",
    "Active Codex local-S index-two breaking lane (7 Dec, session `6e35771f3037`)": "b53876bac01f191b0eb80e3422cd0707a63b8f1a4379a0bf2465e2f28f94cdca",
}
WRITES_ENABLED = False

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def decode(raw):
    def unique(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=unique)

def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode("utf-8")

def fixed_sha(value, length=40):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(length) + "}", value) is not None

def validate_pins():
    for key in ("currentCommit", "currentTree", "mergeCommit"):
        require(fixed_sha(PINS[key]), "Unfilled final immutable pin: " + key)
    for key in ("coordinationBefore", "finalReview"):
        pin = PINS[key]
        require(fixed_sha(pin["gitBlobSha"]) and fixed_sha(pin["sha256"], 64)
                and type(pin["bytes"]) is int and 0 < pin["bytes"] <= 1024**2,
                "Unfilled bounded blob pin: " + key)
    require(fixed_sha(PINS["coordinationAfter"]["sha256"], 64)
            and type(PINS["coordinationAfter"]["bytes"]) is int
            and 0 < PINS["coordinationAfter"]["bytes"] <= 1024**2,
            "Unfilled exact replacement output pin")
    bindings = PINS["finalReviewBindings"]
    require(isinstance(bindings, list) and 4 <= len(bindings) <= 16,
            "Final independent review bindings are required")
    required = [
        {"path": ["schema"], "expected": "trine-standard-ci-execution-observation/v1"},
        {"path": ["decision"], "expected": "OBSERVED_FINAL_STANDARD_CI_SUCCESS"},
        {"path": ["run", "id"], "expected": CI_RUN},
        {"path": ["run", "attempt"], "expected": CI_ATTEMPT},
        {"path": ["run", "job_id"], "expected": CI_JOB},
        {"path": ["source", "head"], "expected": PUBLICATION_HEAD},
    ]
    require(all(binding in bindings for binding in required),
            "Final review must bind its positive decision, schema, run, attempt, job, and head")
    checkout = [binding for binding in bindings
                if binding["path"] == ["source", "logged_checkout_and_plan_commit"]]
    require(len(checkout) == 1 and fixed_sha(checkout[0]["expected"]),
            "Final review must bind the actual logged checkout and plan commit")

class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

def api_get(path, limit=8 * 1024**2):
    parsed = urlsplit(path)
    require(path.startswith("/") and not path.startswith("//")
            and not parsed.scheme and not parsed.netloc and not parsed.fragment
            and all(part not in (".", "..") for part in parsed.path.split("/")),
            "Unsafe read-only API path")
    return request("GET", path, None, limit)

def object_post(kind, value):
    require(WRITES_ENABLED and kind in ("blobs", "trees", "commits"),
            "Git-object write gate is closed")
    return request("POST", "/git/" + kind, value, 8 * 1024**2)

def request(method, path, value, limit):
    if method == "POST":
        require(WRITES_ENABLED and path in ("/git/blobs", "/git/trees", "/git/commits"),
                "Write outside the three exact Git-object endpoints")
        payload = json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        require(len(payload) <= 2 * 1024**2, "Oversized object request")
    else:
        require(method == "GET" and value is None, "Unsupported request")
        payload = None
    headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"],
               "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "trine-equation-claim-release"}
    if payload is not None:
        headers["Content-Type"] = "application/json"
    req = Request("https://api.github.com/repos/" + REPO + path,
                  data=payload, headers=headers, method=method)
    with build_opener(NoRedirect()).open(req, timeout=60) as response:
        raw = response.read(limit + 1)
    require(len(raw) <= limit, "Bounded API response exceeded")
    return decode(raw)

def read_blob(blob_id, limit=8 * 1024**2):
    require(fixed_sha(blob_id), "Invalid Git blob ID")
    obj = api_get("/git/blobs/" + blob_id, 2 * limit + 4096)
    require(obj["sha"] == blob_id and obj["encoding"] == "base64", "Unexpected blob response")
    raw = base64.b64decode(obj["content"].replace("\n", ""), validate=True)
    require(len(raw) == obj["size"] <= limit and git_blob(raw) == blob_id,
            "Git blob body differs")
    return raw

def pinned_blob(pin):
    raw = read_blob(pin["gitBlobSha"], 1024**2)
    require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"], "Pinned blob differs")
    return raw

def contents_at(path, commit, expected):
    obj = api_get("/contents/" + path + "?ref=" + commit, 256 * 1024)
    require(obj["path"] == path and obj["encoding"] == "base64", "Unexpected control response")
    raw = base64.b64decode(obj["content"].replace("\n", ""), validate=True)
    require(obj["sha"] == git_blob(expected) and raw == expected, "Executed control differs")

def git(control, *args):
    env = dict(os.environ)
    env.pop("GH_TOKEN", None)
    env.pop("GITHUB_TOKEN", None)
    return subprocess.run(["git", "-C", str(control), *args], check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          env=env).stdout

def own_control(control):
    event = decode(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr = event["pull_request"]
    require(os.environ["GITHUB_EVENT_NAME"] == "pull_request"
            and os.environ["GITHUB_REPOSITORY"] == REPO
            and event["number"] == pr["number"] == CONTROL_PR and pr["draft"] is True
            and pr["head"]["repo"]["full_name"] == pr["base"]["repo"]["full_name"] == REPO
            and pr["head"]["ref"] == BRANCH and pr["base"]["ref"] == "main",
            "Not the owned draft PR110")
    event_ref = "refs/pull/110/merge"
    require(os.environ["GITHUB_REF"] == event_ref
            and os.environ["GITHUB_WORKFLOW_REF"] == REPO + "/" + WORKFLOW + "@" + event_ref,
            "Actual workflow identity differs")
    require(git(control, "rev-parse", "HEAD").decode().strip() == pr["head"]["sha"]
            and not git(control, "status", "--porcelain", "--untracked-files=all").strip(),
            "Control checkout differs")
    require(git(control, "merge-base", CONTROL_BASE, "HEAD").decode().strip() == CONTROL_BASE,
            "Control is not an extension of reviewed PR110")
    delta = git(control, "diff", "--no-renames", "--name-status", CONTROL_BASE, "HEAD").decode().splitlines()
    require(len(delta) == 2 and set(delta) == {"M\t" + WORKFLOW, "A\t" + HELPER},
            "Control changes extend beyond the two owned paths")
    helper = (control / HELPER).read_bytes()
    workflow = (control / WORKFLOW).read_bytes()
    require(sha(helper) == os.environ["CLAIM_RELEASE_HELPER_SHA256"], "Helper checksum differs")
    executed = os.environ["GITHUB_WORKFLOW_SHA"]
    require(fixed_sha(executed), "Invalid executed control commit")
    contents_at(WORKFLOW, executed, workflow)
    contents_at(HELPER, executed, helper)
    live = api_get("/pulls/110")
    require(live["state"] == "open" and live["draft"] is True
            and live["head"]["sha"] == pr["head"]["sha"]
            and live["head"]["ref"] == BRANCH, "Owned control PR changed")
    return {"repository": REPO, "pullRequest": CONTROL_PR,
            "runId": int(os.environ["GITHUB_RUN_ID"]), "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
            "headCommit": pr["head"]["sha"], "controlCommit": executed,
            "eventCommit": os.environ["GITHUB_SHA"], "eventBaseCommit": pr["base"]["sha"],
            "eventRef": event_ref, "workflowRef": os.environ["GITHUB_WORKFLOW_REF"],
            "helperSha256": sha(helper), "workflowSha256": sha(workflow)}

def tree_entries(tree_id):
    require(fixed_sha(tree_id), "Invalid tree ID")
    obj = api_get("/git/trees/" + tree_id + "?recursive=1")
    require(obj["sha"] == tree_id and obj["truncated"] is False, "Truncated Git tree")
    result = {}
    for row in obj["tree"]:
        if row["type"] == "tree":
            continue
        require(row["path"] not in result and row["type"] in ("blob", "commit"),
                "Duplicate or unknown tree entry")
        result[row["path"]] = {key: row[key] for key in ("mode", "type", "sha")}
    return result

def check_publication():
    pr = api_get("/pulls/106")
    require(pr["state"] == "closed" and pr["merged"] is True
            and pr["merge_commit_sha"] == PINS["mergeCommit"]
            and pr["head"]["sha"] == PUBLICATION_HEAD
            and pr["head"]["ref"] == PUBLICATION_BRANCH and pr["base"]["ref"] == "main"
            and pr["head"]["repo"]["full_name"] == pr["base"]["repo"]["full_name"] == REPO,
            "PR106 has not merged with the reviewed exact head")
    run = api_get("/actions/runs/" + str(CI_RUN) + "/attempts/" + str(CI_ATTEMPT))
    require(run["id"] == CI_RUN and run["run_attempt"] == CI_ATTEMPT
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["head_sha"] == PUBLICATION_HEAD and run["head_branch"] == PUBLICATION_BRANCH
            and run["event"] == "pull_request" and run["path"] == CI_WORKFLOW
            and run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPO,
            "Exact final publication CI has not succeeded")
    # The exact merged PR is authenticated above. Its run association may be empty after merge.
    associations = run["pull_requests"]
    require(isinstance(associations, list) and
            (not associations or any(p["number"] == 106 and p["head"]["sha"] == PUBLICATION_HEAD
                                     for p in associations)),
            "Final CI is associated with a different publication PR")
    jobs = api_get("/actions/runs/" + str(CI_RUN) + "/attempts/" + str(CI_ATTEMPT) + "/jobs?per_page=100")
    require(jobs["total_count"] == len(jobs["jobs"]) and jobs["total_count"] <= 100,
            "Incomplete final CI job census")
    matched = [job for job in jobs["jobs"] if job["id"] == CI_JOB]
    require(len(matched) == 1, "Exact final CI job absent")
    job = matched[0]
    require(job["run_id"] == CI_RUN and job["head_sha"] == PUBLICATION_HEAD
            and job["status"] == "completed" and job["conclusion"] == "success",
            "Exact final publication job has not succeeded")
    review_raw = pinned_blob(PINS["finalReview"])
    review = decode(review_raw)
    require(isinstance(review, dict), "Final independent review is not an object")
    for binding in PINS["finalReviewBindings"]:
        value = review
        require(isinstance(binding["path"], list) and binding["path"], "Invalid review binding")
        for component in binding["path"]:
            value = value[component]
        require(value == binding["expected"], "Final review binding differs")
    checkout = next(binding["expected"] for binding in PINS["finalReviewBindings"]
                    if binding["path"] == ["source", "logged_checkout_and_plan_commit"])
    immutable_commits = {"loggedCheckout": checkout, "publicationHead": PUBLICATION_HEAD,
                         "actualMerge": PINS["mergeCommit"]}
    immutable_trees = {}
    for role, commit_id in immutable_commits.items():
        fixed = api_get("/git/commits/" + commit_id)
        require(fixed["sha"] == commit_id and fixed_sha(fixed["tree"]["sha"]),
                "Immutable final-publication commit differs")
        immutable_trees[role] = fixed["tree"]["sha"]
    require(len(set(immutable_trees.values())) == 1,
            "Logged final-CI checkout, publication head, and actual merge trees differ")
    comparison = api_get("/compare/" + PINS["mergeCommit"] + "..." + PINS["currentCommit"])
    require(comparison["merge_base_commit"]["sha"] == PINS["mergeCommit"]
            and comparison["behind_by"] == 0
            and comparison["status"] in ("ahead", "identical"),
            "Fixed current main does not contain the actual publication merge")
    return {"pullRequest": 106, "publicationHead": PUBLICATION_HEAD,
            "mergeCommit": PINS["mergeCommit"], "mergedAt": pr["merged_at"],
            "runId": CI_RUN, "attempt": CI_ATTEMPT, "jobId": CI_JOB,
            "runUrl": run["html_url"], "jobUrl": job["html_url"],
            "runConclusion": run["conclusion"], "jobConclusion": job["conclusion"],
            "finalIndependentReview": PINS["finalReview"],
            "finalReviewBindings": PINS["finalReviewBindings"],
            "runPullRequestAssociations": associations,
            "immutablePublicationTrees": immutable_trees,
            "newCompilerExecution": False, "newAcceptanceCreated": False}

def prepare_change(entries):
    entry = entries[CLAIM_PATH]
    require(entry["type"] == "blob" and entry["mode"] == "100644"
            and entry["sha"] == PINS["coordinationBefore"]["gitBlobSha"],
            "Fresh current coordination input differs")
    before = pinned_blob(PINS["coordinationBefore"])
    text = before.decode("utf-8")
    require(text.count(OLD_PARAGRAPH) == 1 and OLD_PARAGRAPH in text.split("\n\n"),
            "The exact equation reservation is not a unique whole paragraph")
    require(REPLACEMENT_TEMPLATE.count("MERGE_SHA") == 1, "Invalid approved paragraph template")
    replacement = REPLACEMENT_TEMPLATE.replace("MERGE_SHA", PINS["mergeCommit"])
    require(replacement not in text and "\n\n" not in replacement, "Replacement is already present or not one paragraph")
    old = OLD_PARAGRAPH.encode("utf-8")
    new = replacement.encode("utf-8")
    prefix, suffix = before.split(old)
    after = prefix + new + suffix
    require(len(after) == PINS["coordinationAfter"]["bytes"]
            and sha(after) == PINS["coordinationAfter"]["sha256"],
            "Exact root-approved output differs")
    require(after[:len(prefix)] == prefix and after[len(prefix) + len(new):] == suffix,
            "Bytes outside the approved paragraph changed")
    after_text = after.decode("utf-8")
    preserved = {}
    for start, digest in PRESERVED_CLAIMS.items():
        old_rows = [p for p in text.split("\n\n") if p.startswith(start + ":")]
        new_rows = [p for p in after_text.split("\n\n") if p.startswith(start + ":")]
        require(len(old_rows) == len(new_rows) == 1 and old_rows == new_rows
                and sha(old_rows[0].encode("utf-8")) == digest,
                "A remaining trine reservation changed")
        preserved[start] = digest
    milestones = decode(read_blob(entries["blueprint/milestones.json"]["sha"]))
    nodes = {row["id"]: row for row in milestones["nodes"]}
    require(len(nodes) == len(milestones["nodes"]), "Duplicate node ID")
    require(nodes[ACTION]["status"] == "proved"
            and all(nodes["ordinary-low-dimensional-compactification--trine-" + suffix]["status"] == "open"
                    for suffix in ("compactness-selection", "index-two-breaking")),
            "Equation completion or remaining Open action statuses differ")
    acceptance_path = "blueprint/evidence/trine-equation-passage-6e3577/acceptance.json"
    acceptance = read_blob(entries[acceptance_path]["sha"], 128 * 1024)
    require(sha(acceptance) == ACCEPTANCE_SHA256, "Original acceptance changed")
    return after, {
        "path": CLAIM_PATH, "mode": entry["mode"],
        "before": PINS["coordinationBefore"],
        "after": {"gitBlobSha": git_blob(after), "sha256": sha(after), "bytes": len(after)},
        "oldParagraphSha256": sha(old), "newParagraphSha256": sha(new),
        "unchangedPrefixBytes": len(prefix), "unchangedPrefixSha256": sha(prefix),
        "unchangedSuffixBytes": len(suffix), "unchangedSuffixSha256": sha(suffix),
        "remainingClaimsPreserved": preserved,
        "originalAcceptanceSha256": ACCEPTANCE_SHA256,
        "actionStatusesVerified": {ACTION: "proved",
            "ordinary-low-dimensional-compactification--trine-compactness-selection": "open",
            "ordinary-low-dimensional-compactification--trine-index-two-breaking": "open"},
        "oldParagraph": OLD_PARAGRAPH, "newParagraph": replacement}

def create_objects(entries, after):
    global WRITES_ENABLED
    require(api_get("/git/ref/heads/main")["object"]["sha"] == PINS["currentCommit"],
            "Main moved before object creation; refresh the fixed input pins")
    WRITES_ENABLED = True
    try:
        blob_id = git_blob(after)
        made_blob = object_post("blobs", {"content": after.decode("utf-8"), "encoding": "utf-8"})
        require(made_blob["sha"] == blob_id and read_blob(blob_id, 1024**2) == after,
                "Created coordination blob differs")
        expected = dict(entries)
        expected[CLAIM_PATH] = {"mode": entries[CLAIM_PATH]["mode"], "type": "blob", "sha": blob_id}
        made_tree = object_post("trees", {"base_tree": PINS["currentTree"], "tree": [
            {"path": CLAIM_PATH, **expected[CLAIM_PATH]}]})
        tree_id = made_tree["sha"]
        require(tree_entries(tree_id) == expected, "Created tree changes another path or mode")
        made_commit = object_post("commits", {
            "message": "Release the merged retained trine equation-passage reservation",
            "tree": tree_id, "parents": [PINS["currentCommit"]]})
        commit_id = made_commit["sha"]
        require(fixed_sha(commit_id), "Invalid created commit ID")
        readback = api_get("/git/commits/" + commit_id)
        require(readback["sha"] == commit_id and readback["tree"]["sha"] == tree_id
                and [p["sha"] for p in readback["parents"]] == [PINS["currentCommit"]],
                "Created commit readback differs")
    finally:
        WRITES_ENABLED = False
    return {"commit": commit_id, "tree": tree_id, "parents": [PINS["currentCommit"]],
            "coordinationBlob": blob_id, "trackedFilesPreserved": len(entries),
            "changedPaths": [CLAIM_PATH],
            "allOtherTreeEntriesAndModesUnchanged": True,
            "mainObservedAfterCreation": api_get("/git/ref/heads/main")["object"]["sha"],
            "state": "OBJECTS_CREATED_NOT_PUBLISHED", "refWrites": False,
            "prWrites": False, "mergePerformed": False, "newAcceptanceCreated": False}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    validate_pins()
    require(not args.control.is_symlink() and not args.report.is_symlink(),
            "Symlink work root")
    control, report = args.control.resolve(), args.report.resolve()
    require(control != report and not report.is_relative_to(control)
            and not control.is_relative_to(report) and not report.exists(),
            "Report root overlaps control or already exists")
    identity = own_control(control)
    publication = check_publication()
    require(api_get("/git/ref/heads/main")["object"]["sha"] == PINS["currentCommit"],
            "Main differs from the chosen current input")
    current = api_get("/git/commits/" + PINS["currentCommit"])
    require(current["sha"] == PINS["currentCommit"]
            and current["tree"]["sha"] == PINS["currentTree"], "Current commit/tree pin differs")
    entries = tree_entries(PINS["currentTree"])
    after, replacement = prepare_change(entries)
    created = create_objects(entries, after)
    receipt = {"schema": "trine-equation-reservation-release/v1",
               "execution": identity, "authenticatedPublication": publication,
               "currentMainCommit": PINS["currentCommit"], "currentMainTree": PINS["currentTree"],
               "replacement": replacement, "createdObjects": created,
               "rootIndependentReadbackAndLeasedPublicationRequired": True,
               "temporaryControlPrMustNotMerge": True}
    raw = canonical(receipt)
    require(len(raw) <= 32 * 1024, "Release receipt exceeds bound")
    report.mkdir()
    (report / "claim-release-receipt.json").write_bytes(raw)
    print("TRINE_CLAIM_RELEASE_REPORT=" + json.dumps({
        "name": "claim-release-receipt.json", "bytes": len(raw), "sha256": sha(raw),
        "base64": base64.b64encode(raw).decode("ascii")}, sort_keys=True), flush=True)
    print("TRINE_CLAIM_RELEASE_READY=" + json.dumps({
        "commit": created["commit"], "tree": created["tree"],
        "coordinationBlob": created["coordinationBlob"]}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
