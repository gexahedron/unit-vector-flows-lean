#!/usr/bin/env python3
"""Prepare one independently accepted equation publication and export exact bytes.

Read-only GitHub access; no refs, commits, PRs, compiler invocation, new acceptance,
or second baseline build. The unchanged promotion helper remains the staging gate.
Unfilled input pins are a deliberate refusal, never an inferred acceptance.
"""
from pathlib import Path, PurePosixPath
import argparse, base64, hashlib, importlib.util, io, json, os, re, signal, stat
import subprocess, sys, time, zipfile
from urllib.error import HTTPError
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener

REPO = "gexahedron/unit-vector-flows-lean"
BASE = "0459d9fc1e41b383bf0ac921a631e878813883a6"
BASE_TREE = "60b3a3ea8690f712ead9f8bb0215691579b7b3a9"
PROOF = "e0c3591d69ed3b004d06b60526d035153b4f7655"
PROOF_TREE = "0ef832f93398ac1f534243fbd861fa59191333b3"
RECORDS = "a1f35a62caf2da9ea9706d65765c1120a5d5bd91"
PREFIX = "blueprint/evidence/trine-validation-6e3577/preparation/"
BRANCH = "codex/trine-promotion-export-20261208-6e3577"
HELPER = "tools/review/trine_promotion_export_6e3577.py"
WORKFLOW = ".github/workflows/trine-promotion-export-6e3577.yml"
ACTION = "ordinary-low-dimensional-compactification--trine-equation-passage"
BASELINE_HELPER_BLOB = "b0b9821bf9477863feed98d6076ea7b01e51374a"
BASELINE_HELPER_BYTES = 31936
BASELINE_HELPER = "tools/review/trine_baseline_recovery_6e3577.py"
BASELINE_HELPER_SHA = "a9f17c7cd13006caaa0f52de52a313ad9b27e616af7ee7a895cac911dd687d38"
BASELINE_WORKFLOW = ".github/workflows/trine-baseline-recovery-6e3577.yml"
BASELINE_WORKFLOW_BLOB = "a0b6aaa1a497adb69c828e8108697a185c694e53"
BASELINE_WORKFLOW_SHA = "7d98ef11f4409468798cbf34482517b0c1b7e3805ef7531d3fe0d0c23f265027"
PROMOTE_SHA = "39adbd12de0693c4da47278081982d1ab866cbe8c899fe95b58a60f062f6a479"
REGISTRY_SHA = "c73d82eae9a0065f518c8c04ffa752a6e54c6bbf2af8356696ca48145a66091e"
PEER_CODEC = "blueprint/evidence/retained-unary-geometry-f409/reintegration-9df/control-source.py"
PEER_RECONSTRUCTOR = "blueprint/evidence/retained-unary-geometry-f409/reintegration-9df/root-reconstruction-function-body.js.txt"
PEER_CODEC_SHA = "c98c575fcc2ef33604ec9ca263966bd3860c246ccf87d39575ea1bbab93591be"
PEER_RECONSTRUCTOR_SHA = "19d5602ae484a392d6ba498974b3284cde77b01ea9eadb0fcf21c3856b905877"
ARCHIVE_COMMIT = "f51c49f76e80ec4f41c7abeff8d8896bc24b19a0"
ARCHIVE_PREFIX = "blueprint/evidence/trine-validation-6e3577/archives/equation/evidence.zip.parts/"
ARCHIVE_MANIFEST_SHA = "a7d7d380ebfac7d82b0a150fdaeea04192098251fe149dbc8bb60e0ef2b2cc2d"
PROOF_ZIP_SHA = "60777d0dc86b43152459c857f9cd73e7b52215af8244e666cea69ea6efb62708"
PROOF_ZIP_BYTES = 7014421
PROOF_MEMBERS = {
    "run-strict-results.json": (14328, "ce602355cc1f1d30bd99ba57cc73bdc44ed7d341f04b69a21223f98ea567cad0"),
    "logs/JainFirst.Unconditional.NativeTrineEquationPassage.Audit.log":
        (5257, "ad8cee539b9fe15daafce3590926e1ba20221773a6b0e6eb3e833a7d03f4cc1d"),
}
# Fill only from a completed authenticated baseline run and independently accepted
# reports. Any update changes the helper checksum and requires a new source review.
PINS = {
    "baseline": {
        "runId": 47974044611, "attempt": 1, "jobId": 147166939187, "artifactId": 16129736357,
        "artifactName": "trine-6e3577-direct-baseline-47974044611-1",
        "artifactSha256": "c4118e5f55c81eb65523813e34015691a552b0ef2bcf5f37d5c470221c4d6297",
        "artifactBytes": 2782392,
        "headCommit": "313d52499788158de4ecf25c83cf8a393ee81396",
        "runHeadSha": "313d52499788158de4ecf25c83cf8a393ee81396",
        "workflowCommit": "12516306239c8f430daae57f2e9aaabe17a01de4",
        "inventorySha256": "7ae47f765566009c57aad9cb6a165a2b4cd549590b158ab6b1b8419095cd738d",
        "receiptSha256": "595c43874fbc8bdabfc85fbed26eace425a53226e56b2d26d758e6b6dd80e9e2",
        "compatibilityObservationSha256": "54dc3f1770dc793d58a7807939ef952154b93ca18e334c2d2c7b1c0d562847fb",
        "identitySha256": "36db0cd362967eb8a384dda1287cbc468b59d97b62023f6b3ce1db946d903b31",
    },
    "acceptedInputs": {
        "gitBlobSha": "9d1ccc2971c09e9cc1dcf356cd650811e5319f8d",
        "sha256": "2ef091d72f7b3559184eb9c4cce5849b8efb1b4da5d713307dd8b983ab8c3572",
        "bytes": 4584,
    },
}

def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def decode(data):
    return json.loads(data, object_pairs_hook=unique)

def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

def fetch(url, limit, api=False):
    parsed = urlsplit(url)
    require(parsed.scheme == "https" and not parsed.username and not parsed.password
            and not parsed.fragment, "Unsafe retrieval URL")
    headers = {"User-Agent": "trine-promotion-export-review"}
    if api:
        require(parsed.netloc == "api.github.com" and
                parsed.path.startswith("/repos/" + REPO + "/"), "Foreign API request")
        headers.update(Authorization="Bearer " + os.environ["GH_TOKEN"],
                       **{"X-GitHub-Api-Version": "2022-11-28"})
    with build_opener(NoRedirect()).open(Request(url, headers=headers), timeout=60) as response:
        data = response.read(limit + 1)
    require(len(data) <= limit, "Retrieval exceeds byte bound")
    return data

def api(path, limit=2 * 1024**2):
    fixed_comparison = "/compare/" + BASE + "..." + PINS["baseline"]["headCommit"]
    require(path.startswith("/") and (".." not in path or path == fixed_comparison),
            "Unsafe API path")
    return decode(fetch("https://api.github.com/repos/" + REPO + path, limit, api=True))

def checked_blob(ref, limit=4 * 1024**2):
    require(isinstance(ref, dict) and re.fullmatch("[0-9a-f]{40}", ref.get("gitBlobSha") or "")
            and re.fullmatch("[0-9a-f]{64}", ref.get("sha256") or "")
            and type(ref.get("bytes")) is int and 0 <= ref["bytes"] <= limit,
            "Missing immutable input blob pin")
    result = api("/git/blobs/" + ref["gitBlobSha"], 2 * limit + 4096)
    require(result["sha"] == ref["gitBlobSha"] and result["encoding"] == "base64",
            "Wrong immutable blob response")
    data = base64.b64decode(result["content"].replace("\n", ""), validate=True)
    require(len(data) == result["size"] == ref["bytes"] and
            sha(data) == ref["sha256"] and blob(data) == ref["gitBlobSha"],
            "Immutable input bytes differ")
    return data

def load_module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, "Cannot load reviewed library")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def validate_pins():
    pins = PINS["baseline"]
    for key in ("runId", "attempt", "jobId", "artifactId", "artifactBytes"):
        require(type(pins.get(key)) is int and pins[key] > 0, "Missing actual baseline pin: " + key)
    require(pins["artifactBytes"] <= 40 * 1024**2, "Baseline artifact ZIP exceeds bound")
    for key in ("headCommit", "runHeadSha", "workflowCommit"):
        require(re.fullmatch("[0-9a-f]{40}", pins.get(key) or ""), "Missing Git pin: " + key)
    for key in ("artifactSha256", "inventorySha256", "receiptSha256",
                "compatibilityObservationSha256", "identitySha256"):
        require(re.fullmatch("[0-9a-f]{64}", pins.get(key) or ""), "Missing evidence pin: " + key)
    require(pins.get("artifactName") ==
            f"trine-6e3577-direct-baseline-{pins['runId']}-{pins['attempt']}",
            "Unexpected baseline artifact name")
    require(all(PINS["acceptedInputs"].get(k) is not None
                for k in ("gitBlobSha", "sha256", "bytes")),
            "Independent accepted-input manifest is not yet pinned")
    return pins

def control_identity(B, root):
    event = decode(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr = event["pull_request"]
    require(os.environ["GITHUB_EVENT_NAME"] == "pull_request"
            and os.environ["GITHUB_REPOSITORY"] == REPO and pr["draft"] is True
            and pr["head"]["repo"]["full_name"] == pr["base"]["repo"]["full_name"] == REPO
            and pr["head"]["ref"] == BRANCH and pr["base"]["ref"] == "main",
            "Not the fixed owned draft control PR")
    require(type(event["number"]) is int and event["number"] > 0
            and pr["number"] == event["number"], "PR number mismatch")
    event_ref = "refs/pull/" + str(event["number"]) + "/merge"
    require(os.environ["GITHUB_REF"] == event_ref
            and os.environ["GITHUB_WORKFLOW_REF"] == REPO + "/" + WORKFLOW + "@" + event_ref,
            "Executed workflow/event ref mismatch")
    require(B.git(root, "rev-parse", "HEAD").decode().strip() == pr["head"]["sha"]
            and not B.git(root, "status", "--porcelain", "--untracked-files=all").strip(),
            "Control checkout differs from event head")
    changes = B.git(root, "diff", "--name-status", BASE, "HEAD").decode().splitlines()
    require(len(changes) == 2 and set(changes) == {"A\t" + HELPER, "A\t" + WORKFLOW}
            and B.git(root, "merge-base", BASE, "HEAD").decode().strip() == BASE,
            "Control must add only its two owned files above the fixed baseline")
    executed = os.environ["GITHUB_WORKFLOW_SHA"]
    require(re.fullmatch("[0-9a-f]{40}", executed), "Invalid executed workflow commit")
    result = api("/contents/" + WORKFLOW + "?ref=" + executed)
    require(result["path"] == WORKFLOW and result["encoding"] == "base64",
            "Executed workflow response mismatch")
    workflow = base64.b64decode(result["content"].replace("\n", ""), validate=True)
    require(blob(workflow) == result["sha"] and workflow == B.safe(root, WORKFLOW).read_bytes(),
            "Executed workflow differs from owned control head")
    helper = B.safe(root, HELPER).read_bytes()
    require(sha(helper) == os.environ["PROMOTION_HELPER_SHA256"], "Promotion helper checksum mismatch")
    return {"repository": REPO, "runId": int(os.environ["GITHUB_RUN_ID"]),
            "runAttempt": int(os.environ["GITHUB_RUN_ATTEMPT"]), "headCommit": pr["head"]["sha"],
            "eventCommit": os.environ["GITHUB_SHA"], "eventBaseCommit": pr["base"]["sha"],
            "eventRef": event_ref, "pullRequest": event["number"], "controlCommit": executed,
            "workflowRef": os.environ["GITHUB_WORKFLOW_REF"], "workflowSha256": sha(workflow),
            "helperSha256": sha(helper), "baselineCommit": BASE, "baselineTree": BASE_TREE,
            "proofSourceCommit": PROOF, "scope": "Prepare reviewed bytes only; no GitHub writes"}

def artifact_zip(pins):
    run = api("/actions/runs/" + str(pins["runId"]) + "/attempts/" + str(pins["attempt"]))
    job = api("/actions/jobs/" + str(pins["jobId"]))
    artifact = api("/actions/artifacts/" + str(pins["artifactId"]))
    require(run["id"] == pins["runId"] and run["run_attempt"] == pins["attempt"]
            and run["repository"]["full_name"] == REPO and run["head_repository"]["full_name"] == REPO
            and run["event"] == "pull_request" and run["status"] == "completed"
            and run["conclusion"] == "success" and run["head_sha"] == pins["runHeadSha"]
            and run["head_branch"] == "codex/trine-baseline-recovery-20261208-6e3577"
            and run["path"].split("@", 1)[0] == BASELINE_WORKFLOW,
            "Baseline workflow did not complete successfully at the exact pin")
    require(job["id"] == pins["jobId"] and job["run_id"] == pins["runId"]
            and job["run_attempt"] == pins["attempt"] and job["head_sha"] == pins["runHeadSha"]
            and job["name"] == "baseline" and job["status"] == "completed"
            and job["conclusion"] == "success", "Wrong or unsuccessful baseline job")
    steps = {s["name"]: s for s in job["steps"]}
    for name in ("Authenticate inputs, observe closure, and build the fixed baseline once",
                 "Upload bounded baseline and compatibility observations"):
        require(name in steps and steps[name]["conclusion"] == "success",
                "Required baseline producer/upload step did not pass")
    require(artifact["id"] == pins["artifactId"] and artifact["name"] == pins["artifactName"]
            and artifact["expired"] is False and artifact["size_in_bytes"] == pins["artifactBytes"]
            and artifact["digest"] == "sha256:" + pins["artifactSha256"]
            and artifact["workflow_run"]["id"] == pins["runId"]
            and artifact["workflow_run"]["head_sha"] == pins["runHeadSha"],
            "Baseline artifact metadata differs from reviewed pins")
    comparison = api("/compare/" + BASE + "..." + pins["headCommit"], 2 * 1024**2)
    expected = {BASELINE_HELPER: BASELINE_HELPER_BLOB,
                BASELINE_WORKFLOW: BASELINE_WORKFLOW_BLOB}
    rows = comparison["files"]
    require(comparison["status"] == "ahead" and comparison["base_commit"]["sha"] == BASE
            and comparison["merge_base_commit"]["sha"] == BASE and len(rows) == 2
            and {r["filename"]: r["sha"] for r in rows} == expected
            and all(r["status"] == "added" for r in rows), "Unreviewed baseline producer head")
    workflow = fetch(f"https://raw.githubusercontent.com/{REPO}/{pins['workflowCommit']}/{BASELINE_WORKFLOW}",
                     64 * 1024)
    require(sha(workflow) == BASELINE_WORKFLOW_SHA, "Unreviewed baseline workflow contents")
    url = f"https://api.github.com/repos/{REPO}/actions/artifacts/{pins['artifactId']}/zip"
    try:
        fetch(url, 4096, api=True)
    except HTTPError as error:
        require(error.code in (302, 303), "Unexpected artifact download response")
        location = error.headers.get("Location", "")
        error.close()
    else:
        raise ValueError("Artifact endpoint did not provide its signed download")
    parsed = urlsplit(location)
    require(parsed.scheme == "https" and not parsed.username and not parsed.password
            and not parsed.fragment and (parsed.hostname or "").endswith(".blob.core.windows.net"),
            "Unexpected artifact storage host")
    raw = fetch(location, pins["artifactBytes"])
    require(len(raw) == pins["artifactBytes"] and sha(raw) == pins["artifactSha256"],
            "Downloaded baseline artifact bytes differ")
    return raw, {"run": run, "job": job, "artifact": artifact,
                 "producerHeadCommit": pins["headCommit"], "workflowCommit": pins["workflowCommit"]}

def baseline_archive(B, raw, work, pins):
    files = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        require(len(infos) <= 256 and len({x.filename for x in infos}) == len(infos),
                "Duplicate or excessive baseline ZIP entries")
        total = 0
        for info in infos:
            name = info.filename.rstrip("/") if info.is_dir() else info.filename
            B.safe(work, name)
            require(not info.flag_bits & 1, "Encrypted baseline ZIP entry")
            if info.is_dir():
                continue
            require(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG),
                    "Nonregular baseline ZIP entry")
            total += info.file_size
            require(info.file_size <= 12 * 1024**2 and total <= 32 * 1024**2,
                    "Expanded baseline artifact exceeds bound")
            data = archive.read(info)
            require(len(data) == info.file_size, "Truncated baseline artifact member")
            files[name] = data
    require(len(files) <= 40 and "inventory.json" in files, "Invalid baseline report inventory")
    inventory = decode(files["inventory.json"])
    require(sha(files["inventory.json"]) == pins["inventorySha256"]
            and inventory["schema"] == "trine-direct-git-baseline-reports/v1"
            and inventory["baselineCommit"] == BASE and inventory["baselineTree"] == BASE_TREE
            and inventory["decision"] == "PENDING" and inventory["proofAcceptance"] is False
            and inventory["promotionPerformed"] is False and inventory["gitHubWrites"] is False,
            "Baseline inventory identity/scope differs")
    require(set(files) - {"inventory.json"} == set(inventory["files"]),
            "Baseline artifact has unlisted or missing files")
    for name, row in inventory["files"].items():
        require(row["bytes"] == len(files[name]) and row["sha256"] == sha(files[name]),
                "Baseline member checksum mismatch: " + name)
    identity = decode(files["execution-identity.json"])
    require(sha(files["execution-identity.json"]) == pins["identitySha256"]
            and identity["eventCommit"] == pins["workflowCommit"]
            and identity["repository"] == REPO and identity["runId"] == pins["runId"]
            and identity["runAttempt"] == pins["attempt"] and identity["headCommit"] == pins["headCommit"]
            and identity["controlCommit"] == pins["workflowCommit"]
            and identity["controlSha256"] == BASELINE_WORKFLOW_SHA
            and identity["helperSha256"] == BASELINE_HELPER_SHA
            and identity["baselineCommit"] == BASE and identity["baselineTree"] == BASE_TREE
            and identity["proofSourceCommit"] == PROOF, "Baseline producer identity mismatch")
    return files, inventory, identity

def verify_checkout(B, root):
    entries = B.tree(root, BASE, BASE_TREE)
    require(B.actual_files(root, (".git",)) == set(entries), "Fresh baseline inventory differs")
    records, total = {}, 0
    for name, entry in entries.items():
        data = B.verified_bytes(root, name, entry)
        total += len(data)
        require(total <= 1024**3, "Fresh baseline exceeds byte bound")
        records[name] = dict(entry, bytes=len(data), sha256=sha(data))
    for name, digest in B.CONTROLS.items():
        require(records[name]["sha256"] == digest, "Current control/configuration changed")
    return entries, records

def restore_baseline(B, base, entries, records, files, pins):
    meta = base / "snapshot-provenance"
    require(not meta.exists() and not meta.is_symlink(), "Baseline provenance already exists")
    required = ("baseline-verification.json", "materialization.json", "expected-git-blobs.json",
                "expected-git-modes.json", "published/manifest.json")
    data = {name: files["snapshot-provenance/" + name] for name in required}
    receipt, material = decode(data[required[0]]), decode(data[required[1]])
    published = decode(data["published/manifest.json"])
    require(sha(data["baseline-verification.json"]) == pins["receiptSha256"]
            and receipt["baseCommit"] == BASE and receipt["rootTreeSha"] == BASE_TREE
            and receipt["exitCode"] == 0 and receipt["inputChangesAfterBuild"] == []
            and receipt["materializationManifestSha256"] == sha(data["materialization.json"])
            and receipt["publishedManifestSha256"] == sha(data["published/manifest.json"])
            and receipt["command"] == "python3 blueprint/build.py"
            and receipt["completeTrackedByteAndModeInventoryVerified"] is True,
            "Baseline receipt identity or verification mismatch")
    require(material["baseCommit"] == BASE and material["rootTreeSha"] == BASE_TREE
            and material["missing"] == {}
            and set(material["files"]) == set(entries) - set(B.OUTPUTS),
            "Materialization does not cover the exact baseline input inventory")
    for name, row in material["files"].items():
        require(all(row[k] == records[name][k] for k in ("bytes", "sha256", "gitBlobSha", "mode")),
                "Materialized input differs from fresh Git: " + name)
    require(material["fileCount"] == len(material["files"])
            and material["totalInputBytes"] == sum(r["bytes"] for r in material["files"].values())
            and receipt["trackedRegularFiles"] == len(records)
            and receipt["materializedInputFiles"] == len(material["files"])
            and receipt["materializedInputBytes"] == material["totalInputBytes"],
            "Baseline inventory counts differ")
    require(decode(data["expected-git-blobs.json"]) ==
            {n: r["gitBlobSha"] for n, r in entries.items()}
            and decode(data["expected-git-modes.json"]) == {n: r["mode"] for n, r in entries.items()},
            "Baseline Git blob/mode inventory differs")
    for group in ("JainFirst", "blueprint", "paper"):
        require(material[group + "TreeSha"] ==
                B.git(base, "rev-parse", BASE + ":" + group).decode().strip(), "Subtree pin differs")
    require(published["baseCommit"] == BASE and set(published["files"]) == set(B.PUBLISHED),
            "Published baseline inventory differs")
    meta.mkdir()
    for name, row in published["files"].items():
        original = B.verified_bytes(base, name, entries[name])
        require(row["bytes"] == len(original) and row["sha256"] == sha(original)
                and row["gitBlobSha"] == blob(original), "Published bytes differ from fixed Git")
        B.write(meta, "published/" + name, original)
    for name, raw in data.items():
        B.write(meta, name, raw)
    require(receipt["buildLogSha256"] == sha(files["baseline-build.log"]),
            "Original baseline builder log hash differs")
    B.write(meta, "baseline-build.log", files["baseline-build.log"])
    differences = decode(files["baseline-output-differences.json"])
    require(differences["baselineCommit"] == BASE and differences["promotionPerformed"] is False
            and differences["acceptance"] == "PENDING" and differences["standaloneRunnableBaseline"] is False,
            "Wrong baseline reconstruction description")
    changes = {r["path"]: r for r in differences["changes"]}
    require(len(changes) == len(differences["changes"]) and set(changes) <= set(B.OUTPUTS)
            and set(receipt["outputs"]) == set(B.OUTPUTS), "Invalid regenerated-output inventory")
    require(set(changes) == {n for n, row in receipt["outputs"].items()
                            if row["sha256"] != records[n]["sha256"]}, "Missing regenerated payload")
    for name, row in changes.items():
        raw = files[row["payload"]]
        require(row["payload"] == "generated/" + name and row["encoding"] == "utf-8"
                and row["beforeSha256"] == records[name]["sha256"]
                and row["beforeGitBlobSha"] == entries[name]["gitBlobSha"]
                and row["afterSha256"] == sha(raw) and row["afterGitBlobSha"] == blob(raw)
                and row["bytes"] == len(raw), "Generated payload identity mismatch")
        raw.decode("utf-8")
        require(name == "blueprint/index.html", "Unexpected baseline output delta")
        old = B.safe(meta, "published/" + name).read_bytes()
        pattern = rb'"generated": "[^"]+"'
        left, n = re.subn(pattern, b'"generated": "<timestamp>"', old)
        right, m = re.subn(pattern, b'"generated": "<timestamp>"', raw)
        require(n == m == 1 and left == right, "Baseline index changed beyond its generated timestamp")
        B.safe(base, name).write_bytes(raw)
    for name, row in receipt["outputs"].items():
        actual = B.safe(base, name).read_bytes()
        require(sha(actual) == row["sha256"] and blob(actual) == row["gitBlobSha"]
                and len(actual) == row["bytes"], "Restored output differs from successful receipt")
    require(B.actual_files(base, (".git", "snapshot-provenance")) == set(entries),
            "Rehydration changed baseline file inventory")
    for name in material["files"]:
        B.verified_bytes(base, name, entries[name])
    for name in B.OUTPUTS:
        require(bool(B.safe(base, name).stat().st_mode & 0o111) ==
                (entries[name]["mode"] == "100755"), "Restored output mode differs")
    observation_raw = files["equation-compatibility-observation.json"]
    observation = decode(observation_raw)
    require(sha(observation_raw) == pins["compatibilityObservationSha256"]
            and observation["baselineReceiptSha256"] == pins["receiptSha256"]
            and observation["baselineCommit"] == BASE and observation["baselineTree"] == BASE_TREE
            and observation["sourceCommit"] == PROOF and observation["decision"] == "PENDING"
            and observation["publicationCIRequired"] is True
            and observation["actualRecursiveCompilerImportClosureClaimed"] is False,
            "Wrong baseline static compatibility observation")
    inherited_raw = files["equation-inherited-source-sha256.json"]
    inherited = decode(inherited_raw)
    require(sha(inherited_raw) == observation["inheritedSourceMap"]["sha256"] and len(inherited) == 1319,
            "Wrong inherited static closure map")
    graph_raw = files["equation-static-closure.json"]
    graph = decode(graph_raw)
    require(sha(graph_raw) == observation["sourceClosure"]["sha256"]
            and len(graph["modules"]) == 1323 and graph["sourceCommit"] == PROOF
            and graph["baselineCommit"] == BASE and graph["actualRecursiveCompilerImportClosureClaimed"] is False,
            "Wrong static project closure graph")
    for name, digest in inherited.items():
        require(name in records and records[name]["sha256"] == digest, "Inherited source changed")
    for name, digest in B.CONFIG.items():
        require(records[name]["sha256"] == digest and observation["configuration"][name]["sha256"] == digest,
                "Compiler/Lake configuration changed")
    return receipt, material, observation, inherited

def source_snapshot(B, proof, files, registry, work):
    spec = registry["actions"][ACTION]
    require(spec["sourceCommit"] == PROOF and spec["validationSourceCommits"] == [PROOF],
            "Frozen proof source/action pin differs")
    proof_entries = B.tree(proof, PROOF, PROOF_TREE)
    required = set(spec["filesSha256"]) | set(spec["pinnedReviewsGitBlobs"])
    require(len(spec["filesSha256"]) == 6 and len(required) == 7, "Wrong seven-file source scope")
    source = work / "source-snapshot"
    source.mkdir()
    sources = {}
    for name in sorted(required):
        raw = B.verified_bytes(proof, name, proof_entries[name])
        require(files["source-snapshot/" + name] == raw, "Source snapshot differs from pinned proof")
        if name in spec["filesSha256"]:
            require(sha(raw) == spec["filesSha256"][name], "Owned source SHA256 differs")
        else:
            require(blob(raw) == spec["pinnedReviewsGitBlobs"][name], "Pinned source review differs")
        require(proof_entries[name]["mode"] == "100644", "Unexpected source publication mode")
        B.write(source, name, raw)
        sources[name] = {"bytes": len(raw), "sha256": sha(raw),
                         "gitBlobSha": blob(raw), "mode": proof_entries[name]["mode"]}
    return source, spec, sources

def fingerprint(B, root, exclude=()):
    return {n: {"sha256": sha(B.safe(root, n).read_bytes()),
                "executable": bool(B.safe(root, n).stat().st_mode & 0o111)}
            for n in sorted(B.actual_files(root, exclude))}

def proof_members():
    manifest_raw = fetch(f"https://raw.githubusercontent.com/{REPO}/{ARCHIVE_COMMIT}/{ARCHIVE_PREFIX}manifest.json",
                         64 * 1024)
    require(len(manifest_raw) == 5627 and sha(manifest_raw) == ARCHIVE_MANIFEST_SHA,
            "Original equation archive manifest differs")
    manifest = decode(manifest_raw)
    require(manifest["schema"] == "gexahedron.concatenated-file-parts/v1"
            and manifest["operation"] == "byte-concatenation"
            and manifest["referenceBase"] == "manifest-directory"
            and manifest["bytes"] == PROOF_ZIP_BYTES and manifest["sha256"] == PROOF_ZIP_SHA
            and manifest["partBytes"] == 262144 and len(manifest["parts"]) == 27,
            "Original proof archive identity differs")
    chunks, offset = [], 0
    for index, row in enumerate(manifest["parts"], 1):
        name = f"part-{index:05}.bin"
        require(row["index"] == index and row["offset"] == offset and row["path"] == name
                and row["bytes"] == (262144 if index < 27 else 198677),
                "Proof archive part order/size differs")
        raw = fetch(f"https://raw.githubusercontent.com/{REPO}/{ARCHIVE_COMMIT}/{ARCHIVE_PREFIX}{name}",
                    row["bytes"])
        require(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Proof archive part differs")
        chunks.append(raw)
        offset += len(raw)
    raw = b"".join(chunks)
    require(len(raw) == PROOF_ZIP_BYTES and sha(raw) == PROOF_ZIP_SHA, "Proof ZIP checksum differs")
    members = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        require(len(infos) <= 8192 and len({x.filename for x in infos}) == len(infos),
                "Ambiguous proof ZIP members")
        for name, (size, digest) in PROOF_MEMBERS.items():
            info = archive.getinfo(name)
            require(not info.is_dir() and not info.flag_bits & 1 and info.file_size == size
                    and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG),
                    "Selected proof member type/size differs")
            data = archive.read(info)
            require(len(data) == size and sha(data) == digest, "Selected proof member checksum differs")
            members[name] = data
    return members

def accepted_packet(B, work, files, observation, inherited, pins):
    packet_raw = checked_blob(PINS["acceptedInputs"], 2 * 1024**2)
    packet = decode(packet_raw)
    require(packet["schema"] == "trine-promotion-accepted-inputs/v1"
            and packet["action"] == ACTION and packet["baselineCommit"] == BASE
            and packet["proofSourceCommit"] == PROOF
            and packet["baselineInventorySha256"] == pins["inventorySha256"]
            and packet["baselineReceiptSha256"] == pins["receiptSha256"]
            and packet["baselineCompatibilityObservationSha256"] == pins["compatibilityObservationSha256"],
            "Accepted-input packet does not bind the actual baseline")
    acceptance_raw = checked_blob(packet["acceptance"], 2 * 1024**2)
    acceptance = decode(acceptance_raw)
    require(acceptance["schema"] == "trine-publication-acceptance/v1"
            and acceptance["decision"] == "ACCEPTED" and acceptance["action"] == ACTION
            and acceptance["sourceCommit"] == acceptance["proofSourceCommit"] == PROOF
            and acceptance["baselineCommit"] == BASE and acceptance["evidenceRoot"] == "accepted/"
            and set(acceptance["reviews"]) == {"originalContract", "artifact", "compatibility"},
            "An actual matching accepted envelope is required")
    references = packet["files"]
    require(isinstance(references, dict) and 4 <= len(references) <= 80, "Accepted evidence inventory bound")
    selections = [ref["member"] for ref in references.values() if ref["kind"] == "proof-zip"]
    require(len(selections) == 2 and set(selections) == set(PROOF_MEMBERS),
            "Exactly the two pinned small proof members are required")
    extracted = proof_members()
    evidence = work / "accepted-evidence"
    evidence.mkdir()
    total, copied = 0, {}
    for name, ref in references.items():
        B.safe(evidence, name)
        require(name.endswith((".json", ".md", ".log")) and type(ref.get("bytes")) is int
                and 0 <= ref["bytes"] <= 4 * 1024**2
                and re.fullmatch("[0-9a-f]{64}", ref.get("sha256") or ""),
                "Invalid accepted evidence path/size/hash")
        if ref["kind"] == "git-blob":
            data = checked_blob(ref)
        elif ref["kind"] == "baseline-report":
            require(ref["member"] in files, "Missing authenticated baseline report")
            data = files[ref["member"]]
        elif ref["kind"] == "proof-zip":
            data = extracted[ref["member"]]
        else:
            raise ValueError("Unsupported accepted-input transport")
        total += len(data)
        require(len(data) == ref["bytes"] and sha(data) == ref["sha256"]
                and total <= 16 * 1024**2, "Accepted evidence bytes differ or exceed bound")
        B.write(evidence, name, data)
        copied[name] = data
    compiler_ref = acceptance["compilerReceipt"]
    require(references[compiler_ref["path"]]["kind"] == "proof-zip"
            and references[compiler_ref["path"]]["member"] == "run-strict-results.json"
            and compiler_ref["sha256"] == PROOF_MEMBERS["run-strict-results.json"][1],
            "Accepted compiler receipt is not the pinned extracted member")
    role_reports = {}
    for role, ref in acceptance["reviews"].items():
        require(ref["path"] in copied and sha(copied[ref["path"]]) == ref["sha256"],
                "Accepted role report checksum differs")
        report = decode(copied[ref["path"]])
        require(report["decision"] == "ACCEPTED", "Independent role review remains unaccepted")
        role_reports[role] = report
    compatibility = role_reports["compatibility"]
    require(compatibility["baselineCommit"] == BASE
            and compatibility["closureKind"] == "static-import-closure-plus-fresh-publication-ci"
            and compatibility["publicationCIRequired"] is True
            and compatibility["checks"]["completeClosureReviewed"] is True
            and compatibility["inheritedSourcesSha256"] == inherited
            and compatibility["configurationSha256"] == B.CONFIG,
            "Accepted compatibility does not cover the complete actual static closure/configuration")
    require(role_reports["artifact"]["producer"]["artifactSha256"].removeprefix("sha256:") == PROOF_ZIP_SHA,
            "Accepted artifact review targets another proof archive")
    B.write(work, "acceptance.json", acceptance_raw)
    return evidence, acceptance, acceptance_raw, packet_raw

def run_frozen(B, command, cwd, out, name):
    path = B.safe(out, name)
    with path.open("xb") as stream:
        process = subprocess.Popen(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT,
                                   env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONOPTIMIZE=""),
                                   start_new_session=True)
        try:
            result = process.wait(timeout=600)
        except BaseException:
            try:
                os.killpg(process.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                process.wait(timeout=2)
            except subprocess.TimeoutExpired:
                pass
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait(timeout=5)
            raise
    require(path.stat().st_size <= 2 * 1024**2, "Frozen helper log exceeds bound")
    data = path.read_bytes()
    print("TRINE_PROMOTION_COMMAND=" + json.dumps(
        {"log": name, "exitCode": result, "bytes": len(data), "sha256": sha(data)}, sort_keys=True), flush=True)
    if data:
        print(data.decode("utf-8"), end="", flush=True)
    require(result == 0, "Frozen promotion helper refused: " + name)
    return data

def export_prepared(B, codec, base, stage, records, sources, baseline_before, receipt, identity, acceptance_raw, out):
    paths = B.actual_files(stage)
    require(set(records) <= paths, "Prepared publication removed a baseline file")
    mutable = {"blueprint/milestones.json", "blueprint/atomic/catalogue.json",
               "blueprint/evidence/complete-source-audit.json",
               "blueprint/index.html", "blueprint/dependency_graph.svg"}
    evidence_prefix = "blueprint/evidence/trine-equation-passage-6e3577/"
    hashes = {}
    for name in sorted(paths):
        p = B.safe(stage, name)
        require(p.stat().st_size <= 64 * 1024**2, "Prepared file exceeds bound")
        hashes[name] = sha(p.read_bytes())
    changed_from_baseline = {n for n in paths if n not in records or
                             hashes[n] != baseline_before[n]["sha256"]}
    changes = {row["path"]: row for row in receipt["changedFiles"]}
    require(len(changes) == len(receipt["changedFiles"]) and set(changes) == changed_from_baseline,
            "Frozen helper changed-file receipt differs from the actual prepared tree")
    for name, row in changes.items():
        require(row["beforeSha256"] == (baseline_before[name]["sha256"] if name in records else None)
                and row["afterSha256"] == hashes[name], "Frozen changed-file checksum differs")
    changed = {n for n in paths if n not in records or hashes[n] != records[n]["sha256"]}
    require(1 <= len(changed) <= 128 and set(sources) <= changed, "Wrong publication change inventory")
    require({n for n in changed if n in records} <= mutable, "Unrelated existing file changed")
    for name in changed - set(records):
        require(name in sources or name == evidence_prefix + "acceptance.json"
                or name.startswith(evidence_prefix + "accepted/"), "New file escaped the owned publication scope")
    require({n for n in changed if n.startswith("ci/lean/contributions/")} ==
            {"ci/lean/contributions/trine-equation-passage-20261207-6e3577.json"},
            "More than one contribution manifest changed")
    rows = []
    for name in sorted(changed):
        data = B.safe(stage, name).read_bytes()
        before = B.git(base, "show", BASE + ":" + name) if name in records else b""
        if name in records:
            require(sha(before) == records[name]["sha256"] and
                    blob(before) == records[name]["gitBlobSha"], "Original Git content changed")
            mode = records[name]["mode"]
        else:
            mode = sources[name]["mode"] if name in sources else "100644"
        require(mode == "100644" and not B.safe(stage, name).stat().st_mode & 0o111,
                "Unexpected executable mode in changed publication files")
        row = {"path": name, "mode": mode, "beforeBytes": len(before),
               "beforeSha256": sha(before) if name in records else None,
               "beforeGitBlob": records[name]["gitBlobSha"] if name in records else None,
               "afterBytes": len(data), "afterSha256": sha(data), "afterGitBlob": blob(data)}
        if name in sources:
            require(sha(data) == sources[name]["sha256"] and blob(data) == sources[name]["gitBlobSha"],
                    "Prepared owned source differs")
            row["reuse"] = {"commit": PROOF, "gitBlob": sources[name]["gitBlobSha"]}
        else:
            row["operations"] = codec.transport(before, data)
        rows.append(row)
    export = {"schema": "trine-one-action-promotion-export/v1",
              "codec": "python-splitlines-keepends-and-utf16-spans-v1",
              "action": ACTION, "metadataBaseCommit": BASE, "metadataBaseTree": BASE_TREE,
              "proofSourceCommit": PROOF, "controlHead": identity["headCommit"],
              "inputAcceptanceSha256": sha(acceptance_raw), "files": rows,
              "state": "PREPARED_FOR_REVIEW_NOT_PUBLISHED", "publicationCIRequired": True,
              "no_ref_writes": True, "no_new_compiler_acceptance": True,
              "modeBasis": "Existing Git modes remain authoritative; frozen copyfile staging is not a mode inventory."}
    raw = json.dumps(export, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode("ascii")
    require(len(raw) <= 8 * 1024**2, "Lossless publication export exceeds bound")
    B.write(out, "export.json", raw)
    B.dump(out, "export-manifest.json", {"schema": export["schema"], "bytes": len(raw), "sha256": sha(raw),
           "files": len(rows), "codec": export["codec"], "metadataBaseCommit": BASE,
           "metadataBaseTree": BASE_TREE, "proofSourceCommit": PROOF,
           "inputAcceptanceSha256": sha(acceptance_raw), "publicationCIRequired": True,
           "published": False, "noNewAcceptanceCreated": True})
    parts = [raw[i:i + 16384] for i in range(0, len(raw), 16384)]
    header = {"bytes": len(raw), "sha256": sha(raw), "parts": len(parts), "chunkBytes": 16384}
    print("TRINE_PROMOTION_EXPORT_BEGIN=" + json.dumps(header, sort_keys=True), flush=True)
    for index, part in enumerate(parts):
        print("TRINE_PROMOTION_EXPORT_PART=" + json.dumps(
            {"index": index, "data": base64.b64encode(part).decode("ascii")}, sort_keys=True), flush=True)
    print("TRINE_PROMOTION_EXPORT_END=" + json.dumps(header, sort_keys=True), flush=True)
    return export

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("control", "baseline", "proof", "work", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    names = ("control", "baseline", "proof", "work", "report")
    require(all(not getattr(args, n).is_symlink() for n in names), "Symlink workspace root")
    roots = [getattr(args, n).resolve() for n in names]
    require(len(set(roots)) == 5 and all(not a.is_relative_to(b) for a in roots for b in roots if a != b),
            "Overlapping workspaces")
    control, base, proof, work, out = roots
    require(not work.exists() and not out.exists(), "Preparation/report root already exists")
    pins = validate_pins()
    sys.dont_write_bytecode = True
    work.mkdir()
    library = checked_blob({"gitBlobSha": BASELINE_HELPER_BLOB, "sha256": BASELINE_HELPER_SHA,
                            "bytes": BASELINE_HELPER_BYTES}, 128 * 1024)
    library_path = work / "baseline_library.py"
    library_path.write_bytes(library)
    B = load_module(library_path, "trine_reviewed_baseline_utilities")
    require(B.BASE == BASE and B.BASE_TREE == BASE_TREE and B.PROOF == PROOF,
            "Baseline utility source pins differ")
    identity = control_identity(B, control)
    out.mkdir()
    B.dump(out, "execution-identity.json", identity)
    print("TRINE_PROMOTION_IDENTITY=" + json.dumps(identity, sort_keys=True), flush=True)
    entries, records = verify_checkout(B, base)
    raw, authentication = artifact_zip(pins)
    files, inventory, baseline_identity = baseline_archive(B, raw, work, pins)
    B.dump(out, "baseline-authentication.json", dict(authentication, identity=baseline_identity,
           inventorySha256=pins["inventorySha256"], archiveSha256=pins["artifactSha256"]))
    receipt, material, observation, inherited = restore_baseline(B, base, entries, records, files, pins)
    frozen = work / "frozen"
    frozen.mkdir()
    # These unchanged controls are records-branch artifacts, absent from BASE.
    # Fetch their exact immutable Git blobs into work only; do not alter the baseline.
    frozen_inputs = {
        "promote_one.py": {"gitBlobSha": "05b16a7a8fa78b0e01297d4b0d21ddf215790379",
                           "sha256": PROMOTE_SHA, "bytes": 23729},
        "actions.json": {"gitBlobSha": "c300259a6ca875a3c292035de5f3b106fc5215c4",
                         "sha256": REGISTRY_SHA, "bytes": 21497},
    }
    for leaf, pin in frozen_inputs.items():
        B.write(frozen, leaf, checked_blob(pin, 128 * 1024))
    registry = decode((frozen / "actions.json").read_bytes())
    source, spec, sources = source_snapshot(B, proof, files, registry, work)
    evidence, acceptance, acceptance_raw, packet_raw = accepted_packet(
        B, work, files, observation, inherited, pins)
    B.write(out, "accepted-inputs-manifest.json", packet_raw)
    B.write(out, "acceptance.json", acceptance_raw)
    peer_bytes = B.verified_bytes(base, PEER_CODEC, entries[PEER_CODEC])
    reconstruction_bytes = B.verified_bytes(base, PEER_RECONSTRUCTOR, entries[PEER_RECONSTRUCTOR])
    require(sha(peer_bytes) == PEER_CODEC_SHA and sha(reconstruction_bytes) == PEER_RECONSTRUCTOR_SHA,
            "Reviewed peer transport changed")
    codec = load_module(B.safe(base, PEER_CODEC), "trine_reviewed_peer_transport")
    B.write(out, "root-reconstruction-function-body.js.txt", reconstruction_bytes)
    baseline_before = fingerprint(B, base, (".git",))
    source_before = fingerprint(B, source)
    evidence_before = fingerprint(B, evidence)
    stage = work / "prepared"
    command = [sys.executable, "-B", str(frozen / "promote_one.py"), "--registry", str(frozen / "actions.json"),
               "prepare", "--action", ACTION, "--baseline", str(base), "--expected-main", BASE,
               "--source-dir", str(source), "--evidence-dir", str(evidence),
               "--acceptance", str(work / "acceptance.json"), "--acceptance-sha256", sha(acceptance_raw),
               "--output", str(stage)]
    run_frozen(B, command + ["--check-only"], work, out, "preflight.log")
    require(not stage.exists() and not (work / "prepared.publication-receipt.json").exists(),
            "Check-only unexpectedly staged files")
    require(fingerprint(B, base, (".git",)) == baseline_before, "Preflight mutated baseline")
    run_frozen(B, command, work, out, "prepare.log")
    require(fingerprint(B, base, (".git",)) == baseline_before
            and fingerprint(B, source) == source_before
            and fingerprint(B, evidence) == evidence_before, "Preparation changed immutable inputs")
    require(B.git(base, "rev-parse", "HEAD").decode().strip() == BASE, "Baseline HEAD changed")
    publication_raw = (work / "prepared.publication-receipt.json").read_bytes()
    publication = decode(publication_raw)
    require(publication["schema"] == "trine-one-action-publication/v1"
            and publication["state"] == "PREPARED_FOR_REVIEW_NOT_PUBLISHED"
            and publication["action"] == ACTION and publication["baselineCommit"] == BASE
            and publication["validationSourceCommit"] == publication["reviewedProofSourceCommit"] == PROOF
            and publication["acceptanceSha256"] == sha(acceptance_raw)
            and publication["exitCode"] == 0 and publication["command"] == "python3 blueprint/build.py"
            and publication["immutableBaselineUnchanged"] is True
            and publication["protectedPeerAndFrozenFilesUnchanged"] is True
            and publication["sourcePromotionSha256"] == {n: r["sha256"] for n, r in sources.items()}
            and publication["statusChanges"] == {ACTION: {"before": "open", "after": "proved"}}
            and publication["compatibilityEvidence"] == {
                "closureKind": "static-import-closure-plus-fresh-publication-ci", "publicationCIRequired": True},
            "Frozen publication receipt differs from the accepted one-action scope")
    B.write(out, "publication-receipt.json", publication_raw)
    B.dump(out, "reconstruction-verification.json", {
        "baselineCommit": BASE, "baselineTree": BASE_TREE, "trackedFiles": len(records),
        "baselineReceiptSha256": pins["receiptSha256"], "baselineInventorySha256": pins["inventorySha256"],
        "materializationSha256": receipt["materializationManifestSha256"],
        "publishedManifestSha256": receipt["publishedManifestSha256"],
        "configurationSha256": B.CONFIG, "inheritedSources": len(inherited),
        "baselineRestoredWithoutBuild": True, "baselineAndAcceptedInputsPreserved": True,
        "frozenPromotionHelperSha256": PROMOTE_SHA, "checkOnlyInvocations": 1, "prepareInvocations": 1,
        "preparationBuilderExecutedByUnchangedHelper": True, "compilerExecuted": False,
        "newAcceptanceCreated": False, "publicationCIRequired": True, "gitHubWrites": False})
    export = export_prepared(B, codec, base, stage, records, sources, baseline_before, publication,
                             identity, acceptance_raw, out)
    reports = {n: {"bytes": B.safe(out, n).stat().st_size, "sha256": sha(B.safe(out, n).read_bytes())}
               for n in sorted(B.actual_files(out))}
    require(len(reports) <= 19 and all(r["bytes"] <= 8 * 1024**2 for r in reports.values()),
            "Report file inventory exceeds bound")
    B.dump(out, "report-inventory.json", {
        "schema": "trine-promotion-export-reports/v1", "baselineCommit": BASE,
        "inputAcceptanceSha256": sha(acceptance_raw), "files": reports,
        "state": "PREPARED_FOR_REVIEW_NOT_PUBLISHED", "published": False, "newAcceptanceCreated": False,
        "publicationCIRequired": True, "gitHubWrites": False})
    final_files = B.actual_files(out)
    require(len(final_files) <= 20 and
            sum(B.safe(out, n).stat().st_size for n in final_files) <= 16 * 1024**2,
            "Complete promotion report package exceeds bound")
    print("TRINE_PROMOTION_READY=" + json.dumps(
        {"baselineCommit": BASE, "files": len(export["files"]), "published": False,
         "publicationCIRequired": True, "reportInventorySha256":
             sha(B.safe(out, "report-inventory.json").read_bytes())}, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
