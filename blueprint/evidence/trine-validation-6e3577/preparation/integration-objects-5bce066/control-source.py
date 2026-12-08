#!/usr/bin/env python3
"""Integrate one accepted equation package and create unreferenced Git objects.

This controller does not update refs, branches, pull requests, or merge anything.
It preserves the original fixed-baseline acceptance and requires final publication CI.
"""
from pathlib import Path
import argparse, base64, copy, hashlib, importlib.util, io, json, os, re, signal, stat
import subprocess, sys, time, zipfile
from urllib.error import HTTPError
from urllib.parse import urlsplit
from urllib.request import HTTPRedirectHandler, Request, build_opener

REPO = "gexahedron/unit-vector-flows-lean"
BASE = "0459d9fc1e41b383bf0ac921a631e878813883a6"
BASE_TREE = "60b3a3ea8690f712ead9f8bb0215691579b7b3a9"
PROOF = "e0c3591d69ed3b004d06b60526d035153b4f7655"
CURRENT = "5bce0665227c78b2cd18067efe2625eeaea6447b"
CURRENT_TREE = "2994b924057d3771a43e555eb34bb2a0547e2799"
PR_HEAD = "95d4b5a3dcddd29cc73951606ab36d9adda9fea4"
PR_BRANCH = "codex/publish-trine-equation-20261207-6e3577"
BRANCH = "codex/trine-integrate-objects-20261208-6e3577"
HELPER = "tools/review/trine_integrate_objects_6e3577.py"
WORKFLOW = ".github/workflows/trine-integrate-objects-6e3577.yml"
ACTION = "ordinary-low-dimensional-compactification--trine-equation-passage"
EVIDENCE = "blueprint/evidence/trine-equation-passage-6e3577/"
CLAIMED = tuple("ordinary-low-dimensional-compactification--trine-" + s for s in
                ("equation-passage", "compactness-selection", "index-two-breaking"))
MUTABLE = {"blueprint/milestones.json", "blueprint/atomic/catalogue.json",
           "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
           "blueprint/dependency_graph.svg"}
LIBRARY = {"gitBlobSha": "b0b9821bf9477863feed98d6076ea7b01e51374a",
           "sha256": "a9f17c7cd13006caaa0f52de52a313ad9b27e616af7ee7a895cac911dd687d38",
           "bytes": 31936}
REGISTRY = {"gitBlobSha": "c300259a6ca875a3c292035de5f3b106fc5215c4",
            "sha256": "c73d82eae9a0065f518c8c04ffa752a6e54c6bbf2af8356696ca48145a66091e",
            "bytes": 21497}
PACKET = {"gitBlobSha": "9d1ccc2971c09e9cc1dcf356cd650811e5319f8d",
          "sha256": "2ef091d72f7b3559184eb9c4cce5849b8efb1b4da5d713307dd8b983ab8c3572",
          "bytes": 4584}
ACCEPTANCE_SHA = "a86a5d4c44d3c7b6e1294964fbbde9253b2fd2b0dec921c749d57dbeb0cacafc"
BUILD_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
PREP = {
    "run": 47981005676, "attempt": 1, "job": 147190029848, "artifact": 16133305509,
    "head": "af842f33ccf4778e430e822bde3d44c6e3387abe",
    "control": "a6369e092419d42da2fe0fa3b3a29029b788a046",
    "eventBase": "340872e8fc8f9fd0f0edfa92477011b9a616aaae",
    "branch": "codex/trine-promotion-export-20261208-6e3577",
    "workflow": ".github/workflows/trine-promotion-export-6e3577.yml",
    "workflowBlob": "8a2bbe2cd130f1e227d82c4649e2b9a9c3de20b5",
    "workflowSha256": "6e20c76bf07369c872690b66c80807387a162077ba7748216eb3b0bd8d871a12",
    "helper": "tools/review/trine_promotion_export_6e3577.py",
    "helperBlob": "881797bbc642b809b5d40976e3e46af0c599b353",
    "helperSha256": "3a33168ddf07a2b9022a86de4a068c882b5c1a7efa628d0dc9b6530e0dfcc6d8",
    "artifactName": "trine-6e3577-promotion-export-47981005676-1",
    "artifactBytes": 780817,
    "artifactSha256": "9dd796874a55b8aa8d986adcce31c4e9aa94a4d3173659897ee46c8a395cde02",
    "inventorySha256": "226dfd8ec9018594309d45fb8aa66ee7c7222bc8bf94e80e4059b668d1d06288",
    "exportBytes": 4495769,
    "exportSha256": "ec4822fa3a847f325bfe14dffa2a7fca67d2c4344f679e57b83792cf26ee40a9",
    "receiptSha256": "8f81cd551a1035808950b25216565951bb699702fbd274a6d820fed57da3c135",
}
WRITES_ENABLED = False

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def decode(data):
    def unique(rows):
        result = {}
        for key, value in rows:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=unique)

def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode("utf-8")

class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

def request(url, limit, authenticated=False, payload=None):
    parsed = urlsplit(url)
    require(parsed.scheme == "https" and not parsed.username and not parsed.password
            and not parsed.fragment, "Unsafe network URL")
    headers = {"User-Agent": "trine-reviewed-object-publisher"}
    if authenticated:
        require(parsed.netloc == "api.github.com" and
                parsed.path.startswith("/repos/" + REPO + "/"), "Foreign authenticated request")
        headers.update(Authorization="Bearer " + os.environ["GH_TOKEN"],
                       **{"X-GitHub-Api-Version": "2022-11-28"})
    if payload is not None:
        require(authenticated, "Unauthenticated object POST")
        headers["Content-Type"] = "application/json"
    with build_opener(NoRedirect()).open(
            Request(url, data=payload, headers=headers), timeout=120) as response:
        result = response.read(limit + 1)
    require(len(result) <= limit, "Response exceeds byte bound")
    return result

def api_get(path, limit=2 * 1024**2):
    require(path.startswith("/") and not path.startswith("//") and
            all(p not in (".", "..") for p in urlsplit(path).path.split("/"))
            and not urlsplit(path).fragment and not urlsplit(path).netloc, "Unsafe API path")
    return decode(request("https://api.github.com/repos/" + REPO + path, limit, True))

def api_objects(kind, value):
    require(WRITES_ENABLED and kind in ("blobs", "trees", "commits"),
            "Git-object writes are not enabled")
    payload = json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    require(len(payload) <= 16 * 1024**2, "Git-object request exceeds bound")
    return decode(request("https://api.github.com/repos/" + REPO + "/git/" + kind,
                          8 * 1024**2, True, payload))

def checked_blob(pin, limit=8 * 1024**2):
    require(isinstance(pin, dict) and re.fullmatch("[0-9a-f]{40}", pin.get("gitBlobSha") or "")
            and re.fullmatch("[0-9a-f]{64}", pin.get("sha256") or "")
            and type(pin.get("bytes")) is int and 0 <= pin["bytes"] <= limit,
            "Invalid immutable input pin")
    obj = api_get("/git/blobs/" + pin["gitBlobSha"], 2 * limit + 4096)
    require(obj["sha"] == pin["gitBlobSha"] and obj["encoding"] == "base64", "Wrong Git blob")
    raw = base64.b64decode(obj["content"].replace("\n", ""), validate=True)
    require(len(raw) == obj["size"] == pin["bytes"] and sha(raw) == pin["sha256"]
            and blob(raw) == pin["gitBlobSha"], "Immutable blob contents differ")
    return raw

def contents(path, commit, expected_blob, expected_hash, limit=128 * 1024):
    obj = api_get("/contents/" + path + "?ref=" + commit, 2 * limit + 4096)
    require(obj["path"] == path and obj["sha"] == expected_blob
            and obj["encoding"] == "base64", "Wrong immutable file response")
    raw = base64.b64decode(obj["content"].replace("\n", ""), validate=True)
    require(len(raw) <= limit and blob(raw) == expected_blob and sha(raw) == expected_hash,
            "Immutable control contents differ")
    return raw

def control_identity(B, control):
    event = decode(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    pr = event["pull_request"]
    require(os.environ["GITHUB_EVENT_NAME"] == "pull_request" and
            os.environ["GITHUB_REPOSITORY"] == REPO and pr["draft"] is True and
            pr["head"]["repo"]["full_name"] == pr["base"]["repo"]["full_name"] == REPO
            and pr["head"]["ref"] == BRANCH and pr["base"]["ref"] == "main",
            "Not the owned draft control PR")
    number = event["number"]
    require(type(number) is int and number > 0 and pr["number"] == number, "PR number mismatch")
    event_ref = "refs/pull/" + str(number) + "/merge"
    require(os.environ["GITHUB_REF"] == event_ref and
            os.environ["GITHUB_WORKFLOW_REF"] == REPO + "/" + WORKFLOW + "@" + event_ref,
            "Actual workflow ref differs")
    require(B.git(control, "rev-parse", "HEAD").decode().strip() == pr["head"]["sha"]
            and not B.git(control, "status", "--porcelain", "--untracked-files=all").strip(),
            "Control checkout differs")
    require(B.git(control, "merge-base", CURRENT, "HEAD").decode().strip() == CURRENT,
            "Control does not descend from its fixed current main")
    changes = B.git(control, "diff", "--name-status", CURRENT, "HEAD").decode().splitlines()
    require(len(changes) == 2 and set(changes) == {"A\t" + HELPER, "A\t" + WORKFLOW},
            "Control contains changes outside its two owned files")
    executed = os.environ["GITHUB_WORKFLOW_SHA"]
    require(re.fullmatch("[0-9a-f]{40}", executed), "Invalid actual workflow commit")
    workflow = B.safe(control, WORKFLOW).read_bytes()
    contents(WORKFLOW, executed, blob(workflow), sha(workflow))
    helper = B.safe(control, HELPER).read_bytes()
    require(sha(helper) == os.environ["INTEGRATION_HELPER_SHA256"], "Helper checksum differs")
    return {"repository": REPO, "runId": int(os.environ["GITHUB_RUN_ID"]),
            "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]), "pullRequest": number,
            "headCommit": pr["head"]["sha"], "controlCommit": executed,
            "eventCommit": os.environ["GITHUB_SHA"], "eventBaseCommit": pr["base"]["sha"],
            "eventRef": event_ref, "workflowRef": os.environ["GITHUB_WORKFLOW_REF"],
            "workflowSha256": sha(workflow), "helperSha256": sha(helper),
            "currentMainCommit": CURRENT, "currentMainTree": CURRENT_TREE,
            "acceptedBaselineCommit": BASE, "proofSourceCommit": PROOF,
            "writeScope": "Unreferenced Git blobs, tree and commit only; no refs or PR writes"}

def artifact_bytes():
    run = api_get(f"/actions/runs/{PREP['run']}/attempts/{PREP['attempt']}")
    job = api_get(f"/actions/jobs/{PREP['job']}")
    artifact = api_get(f"/actions/artifacts/{PREP['artifact']}")
    require(run["id"] == PREP["run"] and run["run_attempt"] == PREP["attempt"]
            and run["event"] == "pull_request" and run["head_sha"] == PREP["head"]
            and run["head_branch"] == PREP["branch"] and run["repository"]["full_name"] == REPO
            and run["head_repository"]["full_name"] == REPO and run["status"] == "completed"
            and run["conclusion"] == "success"
            and run["path"].split("@", 1)[0] == PREP["workflow"], "Wrong successful preparation run")
    require(job["id"] == PREP["job"] and job["run_id"] == PREP["run"]
            and job["run_attempt"] == PREP["attempt"] and job["head_sha"] == PREP["head"]
            and job["name"] == "promotion" and job["status"] == "completed"
            and job["conclusion"] == "success", "Wrong successful preparation job")
    steps = {s["name"]: s for s in job["steps"]}
    for name in ("Authenticate accepted inputs, stage one action, and export exact bytes",
                 "Upload bounded publication preparation and exact-byte export"):
        require(name in steps and steps[name]["conclusion"] == "success",
                "Preparation or artifact upload did not pass")
    require(artifact["id"] == PREP["artifact"] and artifact["name"] == PREP["artifactName"]
            and artifact["size_in_bytes"] == PREP["artifactBytes"] and artifact["expired"] is False
            and artifact["digest"] == "sha256:" + PREP["artifactSha256"]
            and artifact["workflow_run"]["id"] == PREP["run"]
            and artifact["workflow_run"]["head_sha"] == PREP["head"],
            "Preparation artifact metadata differs")
    contents(PREP["workflow"], PREP["control"], PREP["workflowBlob"], PREP["workflowSha256"])
    contents(PREP["helper"], PREP["control"], PREP["helperBlob"], PREP["helperSha256"])
    try:
        request(f"https://api.github.com/repos/{REPO}/actions/artifacts/{PREP['artifact']}/zip",
                4096, True)
    except HTTPError as error:
        require(error.code in (302, 303), "Unexpected artifact download response")
        location = error.headers.get("Location", "")
        error.close()
    else:
        raise ValueError("Artifact endpoint did not redirect")
    parsed = urlsplit(location)
    require(parsed.scheme == "https" and not parsed.username and not parsed.password
            and not parsed.fragment and (parsed.hostname or "").endswith(".blob.core.windows.net"),
            "Unexpected signed artifact storage host")
    raw = request(location, PREP["artifactBytes"])
    require(len(raw) == PREP["artifactBytes"] and sha(raw) == PREP["artifactSha256"],
            "Preparation artifact bytes differ")
    return raw, {"run": run, "job": job, "artifact": artifact}

def unpack_artifact(B, raw, work):
    files = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        require(len(infos) <= 128 and len({x.filename for x in infos}) == len(infos),
                "Ambiguous or excessive ZIP entries")
        total = 0
        for info in infos:
            name = info.filename.rstrip("/") if info.is_dir() else info.filename
            B.safe(work, name)
            require(not info.flag_bits & 1, "Encrypted ZIP entry")
            if info.is_dir():
                continue
            require(stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG),
                    "Nonregular ZIP entry")
            total += info.file_size
            require(info.file_size <= 8 * 1024**2 and total <= 16 * 1024**2,
                    "Preparation reports exceed bound")
            data = archive.read(info)
            require(len(data) == info.file_size, "Truncated ZIP member")
            files[name] = data
    require(len(files) <= 20 and "report-inventory.json" in files, "Wrong preparation report inventory")
    inventory_raw = files["report-inventory.json"]
    inventory = decode(inventory_raw)
    require(sha(inventory_raw) == PREP["inventorySha256"]
            and inventory["schema"] == "trine-promotion-export-reports/v1"
            and inventory["baselineCommit"] == BASE
            and inventory["inputAcceptanceSha256"] == ACCEPTANCE_SHA
            and inventory["state"] == "PREPARED_FOR_REVIEW_NOT_PUBLISHED"
            and inventory["published"] is False and inventory["newAcceptanceCreated"] is False
            and inventory["publicationCIRequired"] is True and inventory["gitHubWrites"] is False,
            "Preparation inventory identity differs")
    require(set(files) - {"report-inventory.json"} == set(inventory["files"]),
            "Preparation report inventory is incomplete")
    for name, row in inventory["files"].items():
        require(row["bytes"] == len(files[name]) and row["sha256"] == sha(files[name]),
                "Preparation member differs: " + name)
    identity = decode(files["execution-identity.json"])
    require(identity["repository"] == REPO and identity["runId"] == PREP["run"]
            and identity["runAttempt"] == PREP["attempt"] and identity["headCommit"] == PREP["head"]
            and identity["controlCommit"] == identity["eventCommit"] == PREP["control"]
            and identity["eventBaseCommit"] == PREP["eventBase"]
            and identity["eventRef"] == "refs/pull/109/merge"
            and identity["workflowSha256"] == PREP["workflowSha256"]
            and identity["helperSha256"] == PREP["helperSha256"]
            and identity["baselineCommit"] == BASE and identity["baselineTree"] == BASE_TREE
            and identity["proofSourceCommit"] == PROOF, "Actual preparation identity differs")
    require(sha(files["publication-receipt.json"]) == PREP["receiptSha256"],
            "Frozen preparation receipt differs")
    receipt = decode(files["publication-receipt.json"])
    require(receipt["schema"] == "trine-one-action-publication/v1"
            and receipt["state"] == "PREPARED_FOR_REVIEW_NOT_PUBLISHED"
            and receipt["action"] == ACTION and receipt["baselineCommit"] == BASE
            and receipt["validationSourceCommit"] == receipt["reviewedProofSourceCommit"] == PROOF
            and receipt["acceptanceSha256"] == ACCEPTANCE_SHA
            and receipt["command"] == "python3 blueprint/build.py" and receipt["exitCode"] == 0
            and receipt["immutableBaselineUnchanged"] is True
            and receipt["protectedPeerAndFrozenFilesUnchanged"] is True
            and receipt["statusChanges"] == {ACTION: {"before": "open", "after": "proved"}}
            and receipt["compatibilityEvidence"] == {
                "closureKind": "static-import-closure-plus-fresh-publication-ci",
                "publicationCIRequired": True}, "Frozen preparation did not accept the exact one-action scope")
    return files, inventory, identity, receipt

def reconstruct(before, operations):
    old = before.decode("utf-8")
    lines = old.splitlines(keepends=True)
    old16 = old.encode("utf-16-le")
    out = []
    require(isinstance(operations, list) and len(operations) <= 20000, "Invalid transport operations")
    for op in operations:
        require(isinstance(op, dict) and len(op) == 1, "Ambiguous transport operation")
        if "insert" in op:
            require(isinstance(op["insert"], list) and
                    all(isinstance(s, str) for s in op["insert"]), "Bad transport insertion")
            out.extend(op["insert"])
            continue
        key = "copy" if "copy" in op else "copy16" if "copy16" in op else None
        require(key is not None, "Unknown transport operation")
        row = op[key]
        n = len(lines) if key == "copy" else len(old16) // 2
        require(isinstance(row, list) and len(row) == 2 and
                all(type(i) is int for i in row) and 0 <= row[0] <= row[1] <= n,
                "Invalid transport copy range")
        if key == "copy":
            out.append("".join(lines[row[0]:row[1]]))
        else:
            out.append(old16[2 * row[0]:2 * row[1]].decode("utf-16-le"))
    return "".join(out).encode("utf-8")

def prepared_files(B, old, old_entries, files, registry, packet):
    raw = files["export.json"]
    require(len(raw) == PREP["exportBytes"] and sha(raw) == PREP["exportSha256"],
            "Successful export differs")
    export = decode(raw)
    require(export["schema"] == "trine-one-action-promotion-export/v1"
            and export["codec"] == "python-splitlines-keepends-and-utf16-spans-v1"
            and export["metadataBaseCommit"] == BASE and export["metadataBaseTree"] == BASE_TREE
            and export["proofSourceCommit"] == PROOF and export["controlHead"] == PREP["head"]
            and export["inputAcceptanceSha256"] == ACCEPTANCE_SHA
            and export["state"] == "PREPARED_FOR_REVIEW_NOT_PUBLISHED"
            and export["publicationCIRequired"] is True
            and export["no_ref_writes"] is True and export["no_new_compiler_acceptance"] is True,
            "Wrong successful export scope")
    rows = export["files"]
    require(len(rows) == 27 and len({r["path"] for r in rows}) == 27, "Wrong 27-file package")
    spec = registry["actions"][ACTION]
    originals = set(spec["filesSha256"]) | set(spec["pinnedReviewsGitBlobs"])
    require(len(originals) == 7 and spec["sourceCommit"] == PROOF
            and spec["validationSourceCommits"] == [PROOF], "Frozen source registry differs")
    require(packet["schema"] == "trine-promotion-accepted-inputs/v1"
            and packet["action"] == ACTION and packet["baselineCommit"] == BASE
            and packet["proofSourceCommit"] == PROOF and len(packet["files"]) == 14,
            "Accepted-input manifest scope differs")
    expected_new = originals | {EVIDENCE + "acceptance.json"} | {
        EVIDENCE + "accepted/" + name for name in packet["files"]}
    require(len(expected_new) == 22 and {r["path"] for r in rows} == MUTABLE | expected_new,
            "Export escaped its exact owned paths")
    data = {}
    for row in rows:
        name = row["path"]
        B.safe(old, name)
        require(row["mode"] == "100644" and type(row["afterBytes"]) is int
                and 0 <= row["afterBytes"] <= 8 * 1024**2, "Invalid publication mode/size")
        if name in MUTABLE:
            require(name in old_entries and old_entries[name]["mode"] == "100644"
                    and row["beforeGitBlob"] == old_entries[name]["gitBlobSha"]
                    and "reuse" not in row, "Wrong original metadata identity")
            before = B.verified_bytes(old, name, old_entries[name])
            require(row["beforeSha256"] == sha(before) and row["beforeBytes"] == len(before),
                    "Original metadata bytes differ")
        else:
            require(name not in old_entries and row["beforeGitBlob"] is None
                    and row["beforeSha256"] is None and row["beforeBytes"] == 0,
                    "Prepared addition already exists at original baseline")
            before = b""
        if name in originals:
            require(row.get("reuse") == {"commit": PROOF, "gitBlob": row["afterGitBlob"]}
                    and "operations" not in row, "Original proof file is not reused exactly")
            raw = checked_blob({"gitBlobSha": row["afterGitBlob"],
                                "sha256": row["afterSha256"], "bytes": row["afterBytes"]})
            if name in spec["filesSha256"]:
                require(sha(raw) == spec["filesSha256"][name], "Original proof source changed")
            else:
                require(blob(raw) == spec["pinnedReviewsGitBlobs"][name], "Original source review changed")
        else:
            require("reuse" not in row, "Unexpected reuse outside original sources")
            if name in expected_new:
                require(all(set(op) == {"insert"} for op in row["operations"]),
                        "New evidence has a nonliteral transport operation")
            raw = reconstruct(before, row["operations"])
        require(len(raw) == row["afterBytes"] and sha(raw) == row["afterSha256"]
                and blob(raw) == row["afterGitBlob"], "Prepared export reconstruction differs: " + name)
        data[name] = raw
    require(sum(len(raw) for raw in data.values()) <= 24 * 1024**2, "Prepared package exceeds bound")
    require(sha(data[EVIDENCE + "acceptance.json"]) == ACCEPTANCE_SHA
            and data[EVIDENCE + "acceptance.json"] == files["acceptance.json"],
            "Original accepted envelope changed")
    for name, pin in packet["files"].items():
        raw = data[EVIDENCE + "accepted/" + name]
        require(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
                "Accepted attachment changed: " + name)
        if "gitBlobSha" in pin:
            require(blob(raw) == pin["gitBlobSha"], "Accepted attachment Git blob changed")
    return data, expected_new, spec, export

def without(value, keys):
    return {k: v for k, v in value.items() if k not in keys}

def node_map(data):
    rows = data["nodes"]
    result = {n["id"]: n for n in rows}
    require(len(result) == len(rows), "Duplicate node ID")
    return result

def check_original_delta(B, old, data, additions, spec, receipt):
    original = {name: decode(B.safe(old, name).read_bytes()) for name in
                ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
                 "blueprint/evidence/complete-source-audit.json")}
    prepared = {name: decode(data[name]) for name in original}
    om, pm = original["blueprint/milestones.json"], prepared["blueprint/milestones.json"]
    on, pn = node_map(om), node_map(pm)
    require(on.keys() == pn.keys() and without(om, {"nodes"}) == without(pm, {"nodes"})
            and all(on[k] == pn[k] for k in on if k != ACTION), "Prepared peer milestone changed")
    require(on[ACTION]["status"] == "open" and pn[ACTION]["status"] == "proved"
            and without(on[ACTION], {"status", "files", "evidence"}) ==
                without(pn[ACTION], {"status", "files", "evidence"}),
            "Prepared original equation contract changed")
    for key in ("id", "title", "statement", "assumptions", "needs"):
        require(on[ACTION].get(key) == spec["originalContract"].get(key),
                "Frozen original contract differs")
    oc, pc = original["blueprint/atomic/catalogue.json"], prepared["blueprint/atomic/catalogue.json"]
    require(without(oc, {"nodes"}) == without(pc, {"nodes"}) and
            len(oc["nodes"]) == len(pc["nodes"]) and
            all(a["id"] == b["id"] and (b == pn[ACTION] if a["id"] == ACTION else a == b)
                for a, b in zip(oc["nodes"], pc["nodes"])), "Prepared catalogue delta differs")
    oa = original["blueprint/evidence/complete-source-audit.json"]
    pa = prepared["blueprint/evidence/complete-source-audit.json"]
    require(without(oa, {"activeContracts", "sourceSha256"}) ==
            without(pa, {"activeContracts", "sourceSha256"}), "Prepared unrelated audit metadata changed")
    require(oa["activeContracts"].keys() == pa["activeContracts"].keys() and
            all(oa["activeContracts"][k] == pa["activeContracts"][k]
                for k in oa["activeContracts"] if k != ACTION), "Prepared peer audit changed")
    require(set(pa["sourceSha256"]) == set(oa["sourceSha256"]) | additions and
            all(pa["sourceSha256"][n] == h for n, h in oa["sourceSha256"].items()) and
            all(pa["sourceSha256"][n] == sha(data[n]) for n in additions),
            "Prepared source fingerprint delta differs")
    require(receipt["sourcePromotionSha256"] == {
        n: sha(data[n]) for n in set(spec["filesSha256"]) | set(spec["pinnedReviewsGitBlobs"])},
        "Frozen receipt source inventory differs")
    changed = receipt["changedFiles"]
    require(len(changed) == len(data) and {r["path"] for r in changed} == set(data)
            and all(r["afterSha256"] == sha(data[r["path"]]) for r in changed),
            "Frozen receipt final-file hashes differ from reconstructed package")
    return original, prepared

def snapshot_current(B, current):
    entries = B.tree(current, CURRENT, CURRENT_TREE)
    require(B.actual_files(current, (".git",)) == set(entries)
            and not B.git(current, "status", "--porcelain", "--untracked-files=all").strip(),
            "Current checkout is not the exact clean tracked tree")
    records = {}
    total = 0
    for name, entry in entries.items():
        raw = B.verified_bytes(current, name, entry)
        total += len(raw)
        require(total <= 2 * 1024**3, "Current tracked input bytes exceed bound")
        records[name] = dict(entry, sha256=sha(raw), bytes=len(raw))
    require(records["blueprint/build.py"]["sha256"] == BUILD_SHA, "Normal builder source changed")
    for name, digest in B.CONFIG.items():
        require(records[name]["sha256"] == digest, "Compiler/Lake configuration changed")
    return entries, records

def integrate(B, current, records, data, additions, original, prepared, old_entries):
    fresh = {name: decode(B.safe(current, name).read_bytes()) for name in original}
    cm, om = node_map(fresh["blueprint/milestones.json"]), node_map(original["blueprint/milestones.json"])
    ca, oa = fresh["blueprint/evidence/complete-source-audit.json"], original["blueprint/evidence/complete-source-audit.json"]
    cc, oc = node_map(fresh["blueprint/atomic/catalogue.json"]), node_map(original["blueprint/atomic/catalogue.json"])
    require(all(cm.get(n) == om[n] and cc.get(n) == oc[n] and
                ca["activeContracts"].get(n) == oa["activeContracts"][n] and cm[n]["status"] == "open"
                for n in CLAIMED), "An owned original node or audit changed on current main")
    require(all(cm[dep]["status"] == "proved" for dep in cm[ACTION]["needs"]),
            "Original prerequisite is not proved")
    compat = decode(data[EVIDENCE + "accepted/reviews/equation-compatibility-0459-accepted.json"])
    inherited = compat["inheritedSourcesSha256"]
    require(compat["decision"] == "ACCEPTED" and compat["baselineCommit"] == BASE
            and compat["sourceCommit"] == compat["proofSourceCommit"] == PROOF
            and compat["publicationCIRequired"] is True
            and compat["closureKind"] == "static-import-closure-plus-fresh-publication-ci"
            and compat["checks"]["completeClosureReviewed"] is True
            and len(inherited) == 1319 and compat["configurationSha256"] == B.CONFIG,
            "Accepted fixed-baseline compatibility scope differs")
    for name, digest in inherited.items():
        require(name in records and name in old_entries
                and records[name]["mode"] == old_entries[name]["mode"] == "100644"
                and records[name]["gitBlobSha"] == old_entries[name]["gitBlobSha"]
                and records[name]["sha256"] == digest, "Inherited project source changed: " + name)
    for name in additions:
        require(name not in records and not B.safe(current, name).exists(),
                "Accepted publication path already exists on current main")
    before = copy.deepcopy(fresh)
    target = node_map(prepared["blueprint/milestones.json"])[ACTION]
    for node in fresh["blueprint/milestones.json"]["nodes"]:
        if node["id"] == ACTION:
            for key in ("status", "files", "evidence"):
                node[key] = copy.deepcopy(target[key])
    for node in fresh["blueprint/atomic/catalogue.json"]["nodes"]:
        if node["id"] == ACTION:
            for key in ("status", "files", "evidence"):
                node[key] = copy.deepcopy(target[key])
    ca["activeContracts"][ACTION] = copy.deepcopy(
        prepared["blueprint/evidence/complete-source-audit.json"]["activeContracts"][ACTION])
    for name in sorted(additions):
        require(name not in ca["sourceSha256"], "Current source fingerprint collision")
        ca["sourceSha256"][name] = sha(data[name])
    statuses = {n["status"] for n in fresh["blueprint/milestones.json"]["nodes"]}
    require(statuses <= {"proved", "open", "conditional", "partial"}, "Unknown current node status")
    counts = {s: sum(n["status"] == s for n in fresh["blueprint/milestones.json"]["nodes"])
              for s in ca["statusCounts"]}
    require(statuses <= set(counts), "Current source audit omits a live status")
    ca["statusCounts"] = counts
    for name in sorted(additions):
        B.write(current, name, data[name])
        B.safe(current, name).chmod(0o644)
    for name, value in fresh.items():
        B.safe(current, name).write_bytes(
            (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
    return before, fresh, inherited, counts

def build_and_verify(B, current, out, records, additions, data, before, expected):
    path = B.safe(out, "integration-build.log")
    started = time.monotonic()
    with path.open("xb") as stream:
        process = subprocess.Popen(["python3", "blueprint/build.py"], cwd=current, stdout=stream,
            stderr=subprocess.STDOUT, env=dict(
                {k: v for k, v in os.environ.items() if k not in ("GH_TOKEN", "GITHUB_TOKEN")},
                PYTHONDONTWRITEBYTECODE="1", PYTHONOPTIMIZE=""), start_new_session=True)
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
    require(path.stat().st_size <= 1024**2, "Integration build log exceeds bound")
    log = path.read_bytes()
    print(log.decode("utf-8"), end="", flush=True)
    require(result == 0, "Normal current-main integration build failed")
    require(B.actual_files(current, (".git",)) == set(records) | additions,
            "Integration changed the expected file inventory")
    for name, value in expected.items():
        require(decode(B.safe(current, name).read_bytes()) == value,
                "Normal builder changed semantic input metadata: " + name)
    bm, am = node_map(before["blueprint/milestones.json"]), node_map(expected["blueprint/milestones.json"])
    require(bm.keys() == am.keys() and all(bm[k] == am[k] for k in bm if k != ACTION)
            and without(bm[ACTION], {"status", "files", "evidence"}) ==
                without(am[ACTION], {"status", "files", "evidence"}), "Current peer/original milestone changed")
    bc, ac = before["blueprint/atomic/catalogue.json"], expected["blueprint/atomic/catalogue.json"]
    require(without(bc, {"nodes"}) == without(ac, {"nodes"}) and len(bc["nodes"]) == len(ac["nodes"])
            and all(a["id"] == b["id"] and (b == am[ACTION] if a["id"] == ACTION else a == b)
                    for a, b in zip(bc["nodes"], ac["nodes"])), "Current peer catalogue changed")
    ba, aa = before["blueprint/evidence/complete-source-audit.json"], expected["blueprint/evidence/complete-source-audit.json"]
    require(without(ba, {"activeContracts", "sourceSha256", "statusCounts"}) ==
            without(aa, {"activeContracts", "sourceSha256", "statusCounts"}),
            "Current unrelated audit metadata changed")
    require(ba["activeContracts"].keys() == aa["activeContracts"].keys()
            and all(ba["activeContracts"][n] == aa["activeContracts"][n]
                    for n in ba["activeContracts"] if n != ACTION), "Current peer audit record changed")
    require(set(aa["sourceSha256"]) == set(ba["sourceSha256"]) | additions and
            all(aa["sourceSha256"][n] == h for n, h in ba["sourceSha256"].items()),
            "Current historical source fingerprints changed")
    final = {}
    for name in sorted(set(records) | additions):
        p = B.safe(current, name)
        require(p.stat().st_size <= 64 * 1024**2, "Final tracked file exceeds bound")
        raw = p.read_bytes()
        mode = "100755" if p.stat().st_mode & 0o111 else "100644"
        digest = sha(raw)
        if name in records:
            require(mode == records[name]["mode"], "Existing Git mode changed")
            if name not in MUTABLE:
                require(digest == records[name]["sha256"] and len(raw) == records[name]["bytes"],
                        "Unrelated current bytes changed: " + name)
        else:
            require(mode == "100644" and raw == data[name], "Accepted addition changed")
        if name in additions or digest != records[name]["sha256"]:
            require(name in MUTABLE | additions and mode == "100644", "Unscoped final change")
            final[name] = {"bytes": len(raw), "sha256": digest, "gitBlobSha": blob(raw), "mode": mode}
    require(set(final) == MUTABLE | additions and len(final) == 27, "Final one-action change inventory differs")
    require(B.git(current, "rev-parse", "HEAD").decode().strip() == CURRENT, "Current HEAD changed")
    require({n for n in final if n.startswith("ci/lean/contributions/")} ==
            {"ci/lean/contributions/trine-equation-passage-20261207-6e3577.json"},
            "Contribution manifest scope changed")
    return final, {"command": "python3 blueprint/build.py", "invocations": 1, "exitCode": result,
                   "elapsedSeconds": round(time.monotonic() - started, 3),
                   "logSha256": sha(log), "logBytes": len(log)}

def publish_objects(B, current, entries, final, identity, out):
    global WRITES_ENABLED
    pr = api_get("/pulls/106")
    require(pr["state"] == "open" and pr["draft"] is True
            and pr["head"]["repo"]["full_name"] == pr["base"]["repo"]["full_name"] == REPO
            and pr["head"]["ref"] == PR_BRANCH and pr["head"]["sha"] == PR_HEAD
            and pr["base"]["ref"] == "main", "Publication PR changed before object creation")
    commit = api_get("/git/commits/" + CURRENT)
    require(commit["sha"] == CURRENT and commit["tree"]["sha"] == CURRENT_TREE,
            "Current immutable Git tree differs before object creation")
    WRITES_ENABLED = True
    created = []
    for name, row in sorted(final.items()):
        raw = B.safe(current, name).read_bytes()
        require(len(raw) == row["bytes"] and sha(raw) == row["sha256"]
                and blob(raw) == row["gitBlobSha"], "Final contents changed before object upload")
        response = api_objects("blobs", {"content": raw.decode("utf-8"), "encoding": "utf-8"})
        require(response["sha"] == row["gitBlobSha"], "Created Git blob differs")
        created.append({"path": name, **row})
        print("TRINE_OBJECT_BLOB=" + json.dumps({"path": name, "sha": response["sha"]}, sort_keys=True),
              flush=True)
    response = api_objects("trees", {"base_tree": CURRENT_TREE, "tree": [
        {"path": name, "mode": row["mode"], "type": "blob", "sha": row["gitBlobSha"]}
        for name, row in sorted(final.items())]})
    tree_sha = response["sha"]
    require(re.fullmatch("[0-9a-f]{40}", tree_sha), "Invalid created tree ID")
    tree = api_get("/git/trees/" + tree_sha + "?recursive=1", 8 * 1024**2)
    require(tree["sha"] == tree_sha and tree["truncated"] is False, "Created tree inventory truncated")
    actual = {}
    for row in tree["tree"]:
        if row["type"] == "tree":
            continue
        require(row["type"] == "blob" and row["mode"] in ("100644", "100755")
                and row["path"] not in actual, "Created tree contains a nonregular or duplicate entry")
        actual[row["path"]] = {"gitBlobSha": row["sha"], "mode": row["mode"]}
    want = dict(entries)
    want.update({name: {"gitBlobSha": row["gitBlobSha"], "mode": row["mode"]}
                 for name, row in final.items()})
    require(actual == want, "Created tree changed an unowned path or mode")
    parents = [PR_HEAD, CURRENT]
    made = api_objects("commits", {
        "message": "Prove retained trine equation passage with accepted evidence and current blueprint",
        "tree": tree_sha, "parents": parents})
    commit_sha = made["sha"]
    require(re.fullmatch("[0-9a-f]{40}", commit_sha), "Invalid created commit ID")
    got = api_get("/git/commits/" + commit_sha)
    require(got["sha"] == commit_sha and got["tree"]["sha"] == tree_sha
            and [r["sha"] for r in got["parents"]] == parents, "Created commit identity differs")
    WRITES_ENABLED = False
    after = api_get("/pulls/106")
    require(after["head"]["sha"] == PR_HEAD and after["state"] == "open" and after["draft"] is True,
            "Publication PR changed concurrently; objects remain unreferenced")
    result = {"schema": "trine-unreferenced-publication-objects/v1", "commit": commit_sha,
              "tree": tree_sha, "parents": parents, "metadataBaseCommit": CURRENT,
              "metadataBaseTree": CURRENT_TREE, "acceptedBaselineCommit": BASE,
              "proofSourceCommit": PROOF, "inputAcceptanceSha256": ACCEPTANCE_SHA,
              "sourcePreparationRun": PREP["run"], "sourcePreparationExportSha256": PREP["exportSha256"],
              "files": created, "state": "OBJECTS_CREATED_NOT_PUBLISHED",
              "publicationCIRequired": True, "refWrites": False, "prWrites": False,
              "mergePerformed": False, "newAcceptanceCreated": False,
              "ownControlHead": identity["headCommit"]}
    B.dump(out, "created-objects.json", result)
    return result

def emit(B, out, name):
    raw = B.safe(out, name).read_bytes()
    require(len(raw) <= 128 * 1024, "Inline report exceeds small-output bound")
    print("TRINE_OBJECT_REPORT=" + json.dumps({
        "path": name, "bytes": len(raw), "sha256": sha(raw),
        "base64": base64.b64encode(raw).decode("ascii")}, sort_keys=True), flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("control", "current", "old", "work", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    require(re.fullmatch("[0-9a-f]{40}", CURRENT) and re.fullmatch("[0-9a-f]{40}", CURRENT_TREE),
            "Fresh current-main pins are required")
    names = ("control", "current", "old", "work", "report")
    require(all(not getattr(args, n).is_symlink() for n in names), "Symlink workspace root")
    roots = [getattr(args, n).resolve() for n in names]
    require(len(set(roots)) == 5 and all(not a.is_relative_to(b) for a in roots for b in roots if a != b),
            "Overlapping workspaces")
    control, current, old, work, out = roots
    require(not work.exists() and not out.exists(), "Work/report root already exists")
    sys.dont_write_bytecode = True
    work.mkdir()
    library = checked_blob(LIBRARY, 128 * 1024)
    library_path = work / "verified_baseline_utilities.py"
    library_path.write_bytes(library)
    spec = importlib.util.spec_from_file_location("verified_baseline_utilities", library_path)
    require(spec is not None and spec.loader is not None, "Cannot load verified utility source")
    B = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(B)
    require(B.BASE == BASE and B.BASE_TREE == BASE_TREE and B.PROOF == PROOF,
            "Verified library baseline identities differ")
    identity = control_identity(B, control)
    out.mkdir()
    B.dump(out, "execution-identity.json", identity)
    print("TRINE_OBJECT_IDENTITY=" + json.dumps(identity, sort_keys=True), flush=True)
    old_entries = B.tree(old, BASE, BASE_TREE)
    for name in MUTABLE:
        B.verified_bytes(old, name, old_entries[name])
    entries, records = snapshot_current(B, current)
    B.dump(out, "current-input-inventory.json", {
        "commit": CURRENT, "tree": CURRENT_TREE, "files": records,
        "fileCount": len(records), "bytes": sum(r["bytes"] for r in records.values())})
    raw, authentication = artifact_bytes()
    files, inventory, prep_identity, receipt = unpack_artifact(B, raw, work)
    B.dump(out, "preparation-authentication.json", {
        "run": authentication["run"], "job": authentication["job"],
        "artifact": authentication["artifact"], "identity": prep_identity,
        "inventorySha256": PREP["inventorySha256"], "exportSha256": PREP["exportSha256"]})
    registry = decode(checked_blob(REGISTRY, 128 * 1024))
    packet_raw = checked_blob(PACKET, 128 * 1024)
    packet = decode(packet_raw)
    require(packet_raw == files["accepted-inputs-manifest.json"], "Accepted input packet differs")
    data, additions, action_spec, export = prepared_files(B, old, old_entries, files, registry, packet)
    original, prepared = check_original_delta(B, old, data, additions, action_spec, receipt)
    before, expected, inherited, counts = integrate(B, current, records, data, additions, original, prepared, old_entries)
    final, build = build_and_verify(B, current, out, records, additions, data, before, expected)
    integration = {
        "schema": "trine-current-main-equation-integration/v1",
        "state": "VERIFIED_FOR_GIT_OBJECT_CREATION_NOT_PUBLISHED",
        "action": ACTION, "currentMainCommit": CURRENT, "currentMainTree": CURRENT_TREE,
        "acceptedBaselineCommit": BASE, "proofSourceCommit": PROOF,
        "inputAcceptanceSha256": ACCEPTANCE_SHA, "acceptedInputsSha256": PACKET["sha256"],
        "originalPreparation": PREP, "normalBuilder": build,
        "configurationSha256": B.CONFIG, "inheritedProjectSources": len(inherited),
        "trackedCurrentFiles": len(records), "newFiles": len(additions),
        "changedExistingFiles": sorted(MUTABLE), "finalChanges": final,
        "originalOwnedNodesUnchangedBeforeIntegration": True,
        "originalActionContractPreserved": True,
        "statusChanges": {ACTION: {"before": "open", "after": "proved"}},
        "statusCountsBefore": before["blueprint/evidence/complete-source-audit.json"]["statusCounts"],
        "statusCountsAfter": counts,
        "statusCountCorrection": "Derived from actual final milestones; original prepared artifact remains unchanged.",
        "allOtherCurrentBytesAndGitModesPreserved": True,
        "allPeerNodesCatalogueAuditAndAtomicHistoryPreserved": True,
        "allOriginalAcceptedFilesPreservedVerbatim": True,
        "noNewAcceptanceOrCompilerExecution": True,
        "publicationCIRequired": True, "refWrites": False, "prWrites": False,
    }
    B.dump(out, "integration-verification.json", integration)
    B.write(out, "original-preparation-receipt.json", files["publication-receipt.json"])
    made = publish_objects(B, current, entries, final, identity, out)
    reports = {name: {"bytes": B.safe(out, name).stat().st_size,
                      "sha256": sha(B.safe(out, name).read_bytes())}
               for name in sorted(B.actual_files(out))}
    require(len(reports) <= 12 and sum(row["bytes"] for row in reports.values()) <= 12 * 1024**2,
            "Object publication reports exceed bound")
    B.dump(out, "report-inventory.json", {
        "schema": "trine-object-publication-reports/v1", "files": reports,
        "currentMainCommit": CURRENT, "createdCommit": made["commit"], "createdTree": made["tree"],
        "state": "OBJECTS_CREATED_NOT_PUBLISHED", "refWrites": False, "prWrites": False,
        "publicationCIRequired": True, "newAcceptanceCreated": False})
    for name in ("execution-identity.json", "integration-verification.json",
                 "created-objects.json", "report-inventory.json"):
        emit(B, out, name)
    print("TRINE_OBJECTS_READY=" + json.dumps({
        "commit": made["commit"], "tree": made["tree"], "currentMainCommit": CURRENT,
        "files": len(final), "refWrites": False, "publicationCIRequired": True,
        "reportInventorySha256": sha(B.safe(out, "report-inventory.json").read_bytes())},
        sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
