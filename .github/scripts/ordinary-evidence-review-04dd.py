#!/usr/bin/env python3
"""Read-only inspection of one authenticated, bounded Lean evidence artifact.

No compiler, checkpoint, archive extraction, or repository mutation is invoked.
Inherited project and external foundations remain an explicit evidence boundary.
"""
import base64
import functools
import hashlib
import io
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
OWN_BRANCH = "codex/ordinary-evidence-review-20261207-04dd"
PRODUCER_BRANCH = "codex/native-ordinary-coherent-applications-validation-20261206-04dd"
PRODUCER = "d471a4074c055bb77aab17dddc78c9823566fbca"
PROOF = "2c92468f8d495f3c9d3c7d73e2ec4715d07bcd1c"
PRODUCER_PR = 45
PRODUCER_WORKFLOW_COMMIT = "8697be9fa9f75ee918e0f0e6ae273b6748954f58"
PRODUCER_MERGE_BASE = "af7241572f0b0d5b55cf342ebc2e491cc1b46bcd"
PROVIDER_EVENT_BASE = "fda2e2836ca11bc08b3ba3e8fbfb747f57df47b3"
RUN, ATTEMPT, ARTIFACT = 47729378929, 1, 16026696164
ZIP_BYTES = 24976930
ZIP_SHA = "77a79080ffd8e4bc78a6bda0778dda95c0b2b71a901f0a3087ead08f8f5b7eed"
STEM = "ordinary-coherent-applications-04dd"
PRODUCER_SCRIPTS = ".github/scripts/" + STEM
PRODUCER_WORKFLOW = ".github/workflows/" + STEM + "-validation.yml"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
BASE = "/workspace/scratch/33b22a72589c"
LOGICAL_REPO = BASE + "/unit-vector-flows-lean"
LEAN = "/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
STD3 = {"propext", "Classical.choice", "Quot.sound"}
HASH = re.compile(r"[0-9a-f]{64}")
API = "https://api.github.com/repos/" + REPOSITORY + "/"
MAX_MEMBERS, MAX_MEMBER, MAX_TOTAL = 50000, 256 * 1024**2, 1024**3


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result

    def invalid(value):
        raise ValueError("Non-finite JSON value: " + value)

    return json.loads(raw, object_pairs_hook=pairs, parse_constant=invalid)


def emit(kind, value):
    line = kind + " " + json.dumps(value, sort_keys=True, separators=(",", ":"))
    require(len(line) <= 100000, "Bounded report line exceeded")
    print(line, flush=True)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api_request(path):
    require(not path.startswith(("/", "http")) and ".." not in path, "Unsafe API path")
    return urllib.request.Request(API + path, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "jain-disc-evidence-review-04dd",
    })


def api(path):
    # Authenticated API requests never forward credentials through a redirect.
    opener = urllib.request.build_opener(NoRedirect())
    with opener.open(api_request(path), timeout=60) as response:
        data = response.read(4 * 1024**2 + 1)
    require(len(data) <= 4 * 1024**2, "API response exceeded bound")
    return unique_json(data)


def github_bytes(path, ref):
    record = api("contents/" + urllib.parse.quote(path, safe="/") + "?ref=" + ref)
    require(record["type"] == "file" and record["encoding"] == "base64",
            "Expected an exact GitHub file: " + path)
    raw = base64.b64decode("".join(record["content"].split()), validate=True)
    require(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            == record["sha"], "Git blob identity differs: " + path)
    return raw


def archive_bytes():
    opener = urllib.request.build_opener(NoRedirect())
    try:
        opener.open(api_request("actions/artifacts/" + str(ARTIFACT) + "/zip"), timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code == 302, "Artifact endpoint did not return its expected redirect")
        location = error.headers.get("Location", "")
    else:
        raise ValueError("Expected the GitHub artifact redirect")
    parsed = urllib.parse.urlsplit(location)
    require(parsed.scheme == "https" and parsed.hostname and not parsed.username
            and not parsed.password, "Unsafe artifact transport URL")
    # This separate request contains no GitHub Authorization header.
    with urllib.request.urlopen(location, timeout=120) as response:
        raw = response.read(ZIP_BYTES + 1)
    require(len(raw) == ZIP_BYTES and sha(raw) == ZIP_SHA,
            "Pinned evidence ZIP bytes or SHA256 differ")
    return raw


def guard():
    expected = {"GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
                "RUNNER_OS": "Linux", "GITHUB_REPOSITORY": REPOSITORY,
                "GITHUB_EVENT_NAME": "pull_request", "GITHUB_HEAD_REF": OWN_BRANCH,
                "GITHUB_BASE_REF": "main"}
    require(all(os.environ.get(key) == value for key, value in expected.items()),
            "Only the owned, isolated read-only inspection PR may run")
    event = unique_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    require(event["pull_request"]["head"]["repo"]["full_name"] == REPOSITORY,
            "Unexpected inspection source repository")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(head == event["pull_request"]["head"]["sha"], "Inspection checkout is not exact")


def inspect_zip(raw):
    archive = zipfile.ZipFile(io.BytesIO(raw))
    members = {}
    total = 0
    require(len(archive.infolist()) <= MAX_MEMBERS, "Too many ZIP members")
    for item in archive.infolist():
        name = item.filename
        path = PurePosixPath(name)
        require(name and "\0" not in name and "\\" not in name and not path.is_absolute()
                and all(part not in ("", ".", "..") for part in path.parts)
                and str(path) == name.rstrip("/") and name not in members,
                "Unsafe or duplicate ZIP member")
        mode = stat.S_IFMT(item.external_attr >> 16)
        require(mode in (0, stat.S_IFDIR if item.is_dir() else stat.S_IFREG),
                "Non-regular ZIP member")
        require(not item.flag_bits & 1 and 0 <= item.file_size <= MAX_MEMBER,
                "Encrypted or oversized ZIP member")
        total += item.file_size
        require(total <= MAX_TOTAL, "Uncompressed evidence exceeded bound")
        members[name] = item
    require("manifest.json" in members and not members["manifest.json"].is_dir(),
            "Evidence manifest is missing")
    manifest = unique_json(archive.read("manifest.json"))
    files = {name for name, item in members.items() if not item.is_dir()}
    require(set(manifest["files"]) == files - {"manifest.json"}, "Manifest membership differs")
    for name, row in manifest["files"].items():
        require(set(row) == {"bytes", "sha256"} and type(row["bytes"]) is int
                and row["bytes"] == members[name].file_size
                and isinstance(row["sha256"], str) and HASH.fullmatch(row["sha256"]),
                "Invalid manifest row: " + name)
        require(sha(archive.read(name)) == row["sha256"], "Manifest content differs: " + name)
    require(manifest["schema"] == STEM + "-evidence/v1"
            and manifest["source_commit"] == PROOF and manifest["compiler_sha256"] == COMPILER
            and manifest["run_id"] == str(RUN) and manifest["run_attempt"] == str(ATTEMPT)
            and manifest["candidate_complete"] is True, "Evidence manifest identity differs")
    return archive, manifest, total


def audit_rows(log, spec):
    expected = spec["required_heads"]
    require(isinstance(expected, dict) and len(expected) == 1,
            "Ordinary audit must have exactly one pinned implementation origin")
    owner, required = next(iter(expected.items()))
    require(isinstance(owner, str) and owner and isinstance(required, dict) and required
            and all(isinstance(name, str) and name and kind in {"definition", "theorem"}
                    for name, kind in required.items()), "Invalid ordinary required inventory")
    require(type(spec["summary_kind_counts"]) is bool, "Unpinned ordinary summary schema")
    definition_count = sum(kind == "definition" for kind in required.values())
    theorem_count = sum(kind == "theorem" for kind in required.values())
    require((definition_count, theorem_count, spec["summary_kind_counts"]) in
            {(0, 5, False), (1, 12, True)}, "Ordinary required public-head contract differs")
    markers = {spec["audit_record_prefix"] + " ": "row",
               spec["audit_summary_prefix"] + " ": "summary"}
    require(len(markers) == 2, "Ordinary audit markers collide")
    rows, summaries = {}, []
    for line in log.splitlines():
        found = [(marker, tag) for marker, tag in markers.items() if marker in line]
        if not found:
            continue
        require(len(found) == 1, "Ambiguous audit marker")
        marker, tag = found[0]
        require(line.count(marker) == 1, "Repeated audit marker")
        value = unique_json(line.split(marker, 1)[1])
        if tag == "summary":
            summaries.append(value)
            continue
        require(isinstance(value, dict) and set(value) ==
                {"name", "module", "private", "required_public", "axioms"},
                "Unexpected ordinary audit row fields")
        name = value["name"]
        require(isinstance(name, str) and name and name not in rows and value["module"] == owner,
                "Bad, duplicate, or foreign originating declaration")
        require(type(value["private"]) is bool and type(value["required_public"]) is bool,
                "Audit visibility flags must be booleans")
        axioms = value["axioms"]
        require(isinstance(axioms, list) and all(isinstance(ax, str) for ax in axioms)
                and len(axioms) == len(set(axioms)) and set(axioms) <= STD3,
                "Non-Std3 or duplicate recursive axiom")
        require(value["required_public"] == (name in required)
                and (name not in required or not value["private"]),
                "Required head ownership/export inventory differs")
        rows[name] = value
    require(rows and {name for name, row in rows.items() if row["required_public"]} == set(required)
            and len(summaries) == 1, "Ordinary exhaustive audit is incomplete")
    wanted = {"origins": 1, "declarations": len(rows),
              "private": sum(row["private"] for row in rows.values()),
              "required_public": len(required),
              "distinct_axioms": sorted({a for row in rows.values() for a in row["axioms"]})}
    if spec["summary_kind_counts"]:
        wanted.update(required_definitions=definition_count, required_theorems=theorem_count)
    observed = summaries[0]
    require(isinstance(observed, dict) and set(observed) == set(wanted)
            and all(type(observed[key]) is int for key in wanted if key != "distinct_axioms"),
            "Ordinary aggregate summary schema/counts differ")
    axioms = observed["distinct_axioms"]
    require(isinstance(axioms, list) and all(isinstance(a, str) for a in axioms)
            and len(axioms) == len(set(axioms)) and set(axioms) <= STD3,
            "Invalid aggregate recursive axiom array")
    require({**observed, "distinct_axioms": sorted(axioms)} == wanted,
            "Ordinary aggregate summary differs from all originating rows")
    origin = {"module": owner, **{k: v for k, v in wanted.items() if k != "origins"},
              "required_theorems": theorem_count, "required_definitions": definition_count}
    return {"schema": STEM + "-actual-origin-audit/v1", "origins": [origin],
            "declarations": len(rows), "private": wanted["private"],
            "required_public": len(required), "required_theorems": theorem_count,
            "required_definitions": definition_count,
            "kind_validation": "Exact pinned Lean audit checks exported ownership and defnInfo/thmInfo; log rows do not claim a kind field",
            "allowed_recursive_axioms": sorted(STD3), "audit_module": spec["audit_module"]}


def main():
    guard()
    require(type(RUN) is int and RUN > 0 and type(ARTIFACT) is int and ARTIFACT > 0
            and type(ZIP_BYTES) is int and ZIP_BYTES > 0 and HASH.fullmatch(ZIP_SHA),
            "An authenticated successful producer and artifact pin is required")
    run = api("actions/runs/" + str(RUN))
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["head_sha"] == PRODUCER and run["head_branch"] == PRODUCER_BRANCH
            and run["event"] == "pull_request" and run["path"] == PRODUCER_WORKFLOW
            and run["repository"]["id"] == REPOSITORY_ID
            and run["head_repository"]["id"] == REPOSITORY_ID, "Producer workflow identity differs")
    producer_pr = [entry for entry in run["pull_requests"] if entry["number"] == PRODUCER_PR]
    require(len(producer_pr) == 1 and producer_pr[0]["base"]["ref"] == "main"
            and producer_pr[0]["base"]["sha"] == PROVIDER_EVENT_BASE,
            "Recorded provider event base differs from its separate immutable pin")
    artifact = api("actions/artifacts/" + str(ARTIFACT))
    require(artifact["id"] == ARTIFACT and artifact["expired"] is False
            and artifact["name"] == STEM + "-evidence-" + str(RUN) + "-" + str(ATTEMPT)
            and artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA,
            "Provider artifact identity differs")
    producer = artifact["workflow_run"]
    require(producer["id"] == RUN and producer["head_sha"] == PRODUCER
            and producer["head_branch"] == PRODUCER_BRANCH
            and producer["repository_id"] == REPOSITORY_ID
            and producer["head_repository_id"] == REPOSITORY_ID, "Artifact producer differs")
    archive, manifest, total_bytes = inspect_zip(archive_bytes())
    read = archive.read
    load_json = lambda path: unique_json(read(path))
    file_hash = lambda path: sha(read(path))
    helpers = {"ImportHeaders.lean", "audit_evidence.py", "bootstrap_external.py",
               "ci_common.py", "expected-sources.json", "export_checkpoint.py",
               "fetch_checkpoint.py", "lean_build.py", "package_evidence.py",
               "prepare_ci.py", "run_validation.py", "source_policy.py",
               "stamp_cache.py", "targets.txt", "verify_imports.py", "workflow.yml"}
    require({p.removeprefix("helpers/") for p in manifest["files"] if p.startswith("helpers/")}
            == helpers, "Exported helper inventory differs")
    for name in sorted(helpers):
        path = PRODUCER_WORKFLOW if name == "workflow.yml" else PRODUCER_SCRIPTS + "/" + name
        require(read("helpers/" + name) == github_bytes(path, PRODUCER),
                "Exported helper differs from immutable producer: " + name)
    spec = load_json("helpers/expected-sources.json")
    targets = spec["targets"]
    require(spec["source_commit"] == PROOF and len(targets) == len(set(targets)) == 4,
            "Pinned proof/target set differs")
    require(set(spec["files"]) == {m.replace(".", "/") + ".lean" for m in targets}
            and len(spec["audits"]) == 2, "Owned proof inventory differs")
    for path, digest in {**spec["files"], **spec["configuration_files"]}.items():
        data = github_bytes(path, PROOF)
        require(sha(data) == digest and read("proof-source/" + path) == data,
                "Owned proof/configuration bytes differ: " + path)
    candidate_path = STEM + "-acceptance-candidate.json"
    candidate = load_json(candidate_path)
    require(candidate["schema"] == STEM + "-hosted-candidate/v1"
            and candidate["status"] == "strict-checks-complete-independent-review-required"
            and candidate["proof_source_commit"] == PROOF and candidate["compiler_sha256"] == COMPILER
            and candidate["run_id"] == str(RUN) and candidate["run_attempt"] == str(ATTEMPT)
            and candidate["targets"] == targets and candidate["owned_source_sha256"] == spec["files"]
            and set(candidate["target_receipts"]) == set(targets), "Candidate identity differs")
    for key in ("started_unix", "finished_unix"):
        require(type(candidate[key]) in (int, float) and math.isfinite(candidate[key])
                and candidate[key] > 0, "Invalid candidate time")
    require(candidate["started_unix"] <= candidate["finished_unix"], "Candidate time order differs")
    workflow_commit = candidate["workflow_commit"]
    require(workflow_commit == PRODUCER_WORKFLOW_COMMIT
            and candidate["workflow_sha"] == workflow_commit, "Workflow invocation identity differs")
    commit = api("git/commits/" + workflow_commit)
    require(commit["sha"] == workflow_commit
            and [p["sha"] for p in commit["parents"]] == [PRODUCER_MERGE_BASE, PRODUCER],
            "PR workflow commit does not have its exact ordered merge parents")
    require(github_bytes(PRODUCER_WORKFLOW, workflow_commit) == read("helpers/workflow.yml"),
            "Executed workflow bytes differ from the pinned producer")
    prepare = load_json("ci-prepare.json")
    require(prepare["proof_source_commit"] == PROOF and prepare["workflow_commit"] == workflow_commit
            and prepare["workflow_sha"] == workflow_commit and prepare["files"] == spec["files"]
            and prepare["compiler_sha256"] == COMPILER
            and prepare["toolchain_archive_sha256"] ==
                "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb",
            "Compiler preparation binding differs")
    require(load_json("ci-cache-pin.json") == spec["restore_marker"], "Inherited checkpoint marker differs")
    session = load_json("ci-session.json")
    require(session["run_id"] == str(RUN) and session["run_attempt"] == str(ATTEMPT)
            and session["source_commit"] == PROOF and session["helper_branch"] == PRODUCER_BRANCH
            and session["logical_base"] == BASE, "Private producer session identity differs")
    adoption = load_json("checkpoint-adoption.json")
    pin = spec["checkpoint"]
    require(adoption["schema"] == "jain-" + STEM + "-checkpoint-transport/v1"
            and all(adoption[key] == pin[key] for key in
                    ("archive_sha256", "inventory_sha256", "tar_sha256", "uncompressed_bytes"))
            and adoption["files_verified"] == pin["file_count"]
            and adoption["total_regular_members"] == pin["file_count"] + 1
            and adoption["appended_inventory_sha256"] == pin["inventory_sha256"],
            "Inherited checkpoint transport record differs")
    inherited_provider = adoption["provider"]
    require(inherited_provider["id"] == pin["artifact_id"]
            and inherited_provider["size_in_bytes"] == pin["archive_bytes"]
            and inherited_provider["digest"] == "sha256:" + pin["archive_sha256"]
            and inherited_provider["workflow_run"]["id"] == pin["run_id"]
            and inherited_provider["workflow_run"]["head_sha"] == pin["head_sha"],
            "Retained inherited provider binding differs")
    closure = load_json("current-closure.json")
    parsed = load_json("exact-import-closure.json")
    require(parsed["compiler_sha256"] == COMPILER
            and parsed["parser_sha256"] == file_hash("helpers/ImportHeaders.lean")
            and set(parsed["modules"]) == set(closure), "Actual import evidence differs")
    bootstrap = load_json("ci-bootstrap/provenance.json")
    external = load_json("ci-bootstrap/external-artifacts.json")
    before = load_json("ci-bootstrap/source-config-before.json")
    require(before == load_json("ci-bootstrap/source-config-after.json")
            and bootstrap["status"] == "ready" and bootstrap["all_six_external_parts"] is True
            and bootstrap["sources_and_configurations_unchanged"] is True
            and bootstrap["external_proof_build_fallback"] is False
            and bootstrap["compiler"]["lean_sha256"] == COMPILER
            and bootstrap["root_configs"] == spec["configuration_files"]
            and bootstrap["external_artifact_inventory_sha256"] ==
                file_hash("ci-bootstrap/external-artifacts.json"), "Inherited external foundation differs")
    config = {LOGICAL_REPO + "/" + p: h for p, h in spec["configuration_files"].items()}
    package_manifest = load_json("proof-source/lake-manifest.json")
    require(bootstrap["repository"]["head"] == PROOF
            and bootstrap["ci"]["GITHUB_RUN_ID"] == str(RUN)
            and bootstrap["ci"]["GITHUB_RUN_ATTEMPT"] == str(ATTEMPT)
            and bootstrap["ci"]["GITHUB_SHA"] == workflow_commit
            and set(bootstrap["packages"]) == {p["name"] for p in package_manifest["packages"]}
            and all(bootstrap["packages"][p["name"]]["revision"] ==
                    bootstrap["packages"][p["name"]]["head"] == p["rev"]
                    for p in package_manifest["packages"]), "External package/source identity differs")
    roots = {LOGICAL_REPO} | {LOGICAL_REPO + "/.lake/packages/" + p["name"]
                               for p in package_manifest["packages"]}
    project = {m for m, n in closure.items() if n["root"] == LOGICAL_REPO}
    require(set(external) == set(closure) - project
            and bootstrap["external_module_count"] == len(external), "External closure inventory differs")
    for module, node in closure.items():
        rel = module.replace(".", "/")
        require(node["root"] in roots and node["source"] == node["root"] + "/" + rel + ".lean"
                and node["output"] == node["root"] + "/.lake/build/lib/lean/" + rel + ".olean",
                "Closure path binding differs: " + module)
        record = parsed["modules"][module]
        require(record["source_sha256"] == before[node["source"]], "Parsed source differs: " + module)
        imports = record["imports"]
        require(all(isinstance(row, list) and len(row) == 4 and isinstance(row[0], str)
                    and all(type(v) is bool for v in row[1:]) for row in imports),
                "Actual import record is malformed")
        require([row[0] for row in imports if row[0] in closure] ==
                [m for m in node["imports"] if m in closure], "Actual scheduler imports differ")
        require(all(m in closure or m.split(".")[0] in {"Init", "Lean", "Std", "Lake"}
                    for m in node["imports"] + [row[0] for row in imports]), "Unknown core dependency")
    for path, digest in config.items():
        require(before[path] == digest, "Bootstrap root configuration differs")
    receipts = {m: load_json("receipts/" + m + ".json") for m in project}

    def artifacts(module):
        node = closure[module]
        stem = node["output"][:-len(".olean")]
        paths = {stem + suffix for suffix in PARTS}
        if module in project:
            result = receipts[module]["artifacts"]
        else:
            row = external[module]
            require(row["source_sha256"] == parsed["modules"][module]["source_sha256"]
                    and set(row["artifacts"]) == set(PARTS), "External source/parts differ")
            result = {part["path"]: part["sha256"] for part in row["artifacts"].values()}
        require(set(result) == paths and all(isinstance(h, str) and HASH.fullmatch(h)
                                            for h in result.values()), "Six-part binding differs")
        return result

    for module in closure:
        artifacts(module)
    for module, receipt in receipts.items():
        node = closure[module]
        expected_snapshot = {node["source"]: parsed["modules"][module]["source_sha256"], **config}
        for dependency in node["imports"]:
            if dependency in closure:
                expected_snapshot[closure[dependency]["source"]] = parsed["modules"][dependency]["source_sha256"]
                expected_snapshot.update(artifacts(dependency))
        require(receipt["module"] == module and type(receipt["exit_code"]) is int
                and receipt["exit_code"] == 0 and receipt["stable"] is True
                and receipt["source_and_imports_before"] == receipt["source_and_imports_after"] == expected_snapshot,
                "Project receipt input bindings differ: " + module)
        if "log_sha256" in receipt:
            require(file_hash("logs/" + module + ".log") == receipt["log_sha256"],
                    "Project log differs: " + module)
    policy = load_json("transitive-source-replay-policy.json")
    require(policy["schema"] == "forced-transitive-source-replay-v1"
            and policy["baseline_immutable_source"] == "1cabafaff1e8a0c9833e419511dd08a774218a27"
            and set(policy["seeds"]) == set(policy["changed_project_sources"]) | set(targets),
            "Changed-source replay policy differs")
    sys.setrecursionlimit(30000)
    visiting = set()

    @functools.lru_cache(None)
    def affected(module):
        if module not in closure:
            return False
        require(module not in visiting, "Dependency cycle")
        visiting.add(module)
        result = module in policy["seeds"] or any(affected(d) for d in closure[module]["imports"])
        visiting.remove(module)
        return result

    affected_modules = {m for m in closure if affected(m)}

    def options(module, root):
        if root.endswith("/mathlib") and module.split(".")[0] in {"Mathlib", "Archive", "Counterexamples"}:
            return ["-Dpp.unicode.fun=true", "-DautoImplicit=false", "-DmaxSynthPendingDepth=3",
                    "-Dweak.linter.unreachableTactic=false", "-Dweak.linter.unnecessarySeqFocus=false",
                    "-Dweak.linter.mathlibStandardSet=true", "-Dweak.linter.style.header=true",
                    "-Dweak.linter.checkInitImports=true", "-Dweak.linter.allScriptsDocumented=true",
                    "-Dweak.linter.style.longFile=1500"]
        if root.endswith("/TauCeti") and module.split(".")[0] == "TauCeti":
            return ["-Dweak.linter.mathlibStandardSet=true", "-Dweak.linter.unusedVariables.analyzeTactics=true",
                    "-Dweak.linter.style.longFile=1500", "-Dweak.linter.style.longFileDefValue=1500",
                    "-Dweak.linter.style.header=true", "-DwarningAsError=true"]
        return []

    @functools.lru_cache(None)
    def certificate_hash(module):
        if module not in closure:
            payload = {"builtin": module, "compiler": COMPILER}
        else:
            require(module not in visiting, "Certificate dependency cycle")
            visiting.add(module)
            node = closure[module]
            root = node["root"]
            package_config = {} if root == LOGICAL_REPO else {
                root + "/" + name: before[root + "/" + name]
                for name in ("lakefile.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json")
                if root + "/" + name in before}
            payload = {"module": module, "source": node["source"],
                       "source_sha256": parsed["modules"][module]["source_sha256"],
                       "configuration": config, "packageConfiguration": package_config,
                       "packageOptions": options(module, root), "compiler": COMPILER,
                       "imports": [[d, certificate_hash(d)] for d in node["imports"]]}
            visiting.remove(module)
        return sha(json.dumps(payload, sort_keys=True, separators=(",", ":")).encode())

    def certificate(module):
        seen, pending = set(), [module]
        while pending:
            current = pending.pop()
            if current in closure and current not in seen:
                seen.add(current)
                pending.extend(closure[current]["imports"])
        return {"schema": "recursive-source-dag-sha256-v1", "module": module,
                "sha256": certificate_hash(module), "source_modules": len(seen)}

    replay = candidate["source_replay_validation"]
    require(replay["schema"] == "recursive-source-dag-sha256-v1"
            and replay["policy_sha256"] == file_hash("transitive-source-replay-policy.json")
            and replay["affected_count"] == len(affected_modules)
            and len(replay["validated"]) == len(affected_modules)
            and {row["module"] for row in replay["validated"]} == affected_modules,
            "Candidate replay coverage differs")
    for row in replay["validated"]:
        module = row["module"]
        receipt = receipts[module]
        cert = certificate(module)
        require(row["receipt"] == BASE + "/build/receipts/" + module + ".json"
                and row["receipt_sha256"] == file_hash("receipts/" + module + ".json")
                and row["certificate"] == cert and not receipt.get("verificationKind")
                and receipt["sourceReplay"]["kind"] == "fresh-compiler"
                and receipt["sourceReplay"]["before"] == receipt["sourceReplay"]["after"] == cert,
                "Recursive source replay certificate differs: " + module)
    status = load_json("replay-status.json")
    require(status["failed"] is False and status["total"] == status["done"] == len(closure)
            and status["pending"] == 0 and not status["running"]
            and set(status["strict_roots_done"]) == set(targets)
            and set(status["source_replay_required"]) == set(status["source_replay_done"]) == affected_modules,
            "Final queue status is incomplete")
    root_reports = []
    for module in targets:
        receipt = receipts[module]
        node = closure[module]
        output, source = node["output"], node["source"]
        require(parsed["modules"][module]["source_sha256"] ==
                spec["files"][module.replace(".", "/") + ".lean"],
                "Fresh root receipt is bound to another source: " + module)
        command = [LEAN, "-j1", "-M10000", "-DwarningAsError=true",
                   "-o", output, "-i", output[:-len(".olean")] + ".ilean", source]
        require(receipt["command"] == command and receipt["cwd"] == LOGICAL_REPO
                and receipt["warningAsError"] is True and receipt["all_six_artifacts"] is True
                and receipt["packageOptions"] == [] and receipt["packageConfiguration"] == {}
                and receipt["compilerDistribution"] == {"release": "v4.36.0", "lean_binary_sha256": COMPILER}
                and not receipt.get("verificationKind") and "memoryRetry" not in receipt
                and receipt["sourceReplay"]["strictInvocation"] is True,
                "Fresh strict root recipe differs: " + module)
        ci = receipt["ciExecution"]
        require(ci["GITHUB_RUN_ID"] == str(RUN) and ci["GITHUB_RUN_ATTEMPT"] == str(ATTEMPT)
                and ci["GITHUB_SHA"] == ci["CONSERVATION_CI_WORKFLOW_SHA"] == workflow_commit,
                "Fresh root invocation identity differs")
        require(candidate["started_unix"] <= ci["started_unix_time"] <= ci["finished_unix_time"]
                <= candidate["finished_unix"], "Fresh root times are outside this candidate")
        receipt_hash = file_hash("receipts/" + module + ".json")
        require(receipt_hash == candidate["target_receipts"][module], "Candidate receipt hash differs")
        for path, digest in artifacts(module).items():
            relative = path.removeprefix(LOGICAL_REPO + "/.lake/build/lib/lean/")
            require(file_hash("target-artifacts/" + relative) == digest, "Exported root artifact differs")
        root_reports.append({"module": module, "source_sha256": spec["files"][module.replace(".", "/") + ".lean"],
                             "receipt_sha256": receipt_hash, "seconds": receipt["seconds"],
                             "command": command, "ciExecution": ci, "log_sha256": receipt["log_sha256"],
                             "artifacts": artifacts(module), "sourceReplay": receipt["sourceReplay"]["after"]})
    require(len({entry["audit_module"] for entry in spec["audits"]}) == 2
            and all(len(entry["required_heads"]) == 1 for entry in spec["audits"]),
            "Ordinary audit roots/origins differ")
    expected_owners = {owner for entry in spec["audits"] for owner in entry["required_heads"]}
    require(len(expected_owners) == 2 and set(targets) == expected_owners |
            {entry["audit_module"] for entry in spec["audits"]},
            "Owned implementation/audit coverage differs")
    inspected_audits = [audit_rows(read("logs/" + entry["audit_module"] + ".log").decode("utf-8"), entry)
                        for entry in spec["audits"]]
    require(sum(q["required_public"] for q in inspected_audits) == 18
            and sum(q["required_definitions"] for q in inspected_audits) == 1
            and sum(q["required_theorems"] for q in inspected_audits) == 17,
            "Combined ordinary exported-head contract differs")
    audit_summary = load_json("audit-summary.json")
    require(file_hash("audit-summary.json") == candidate["audit_summary_sha256"]
            and audit_summary == candidate["actual_origin_audit"] == inspected_audits,
            "Candidate ordinary audit summaries differ from independently parsed logs")
    origins = [origin for summary in inspected_audits for origin in summary["origins"]]
    emit("EVIDENCE_IDENTITY", {"run_id": RUN, "run_attempt": ATTEMPT, "artifact_id": ARTIFACT,
         "producer_commit": PRODUCER, "proof_commit": PROOF, "workflow_commit": workflow_commit,
         "workflow_merge_parents": [PRODUCER_MERGE_BASE, PRODUCER],
         "provider_recorded_event_base_sha": PROVIDER_EVENT_BASE,
         "zip_bytes": ZIP_BYTES, "zip_sha256": ZIP_SHA, "manifest_sha256": file_hash("manifest.json"),
         "manifest_files": len(manifest["files"]), "uncompressed_bytes": total_bytes,
         "candidate_sha256": file_hash(candidate_path), "spec_sha256": file_hash("helpers/expected-sources.json"),
         "helper_sha256": {name: file_hash("helpers/" + name) for name in sorted(helpers)}})
    for report in root_reports:
        emit("EVIDENCE_ROOT", report)
    for origin in origins:
        emit("EVIDENCE_ORIGIN", origin)
    emit("EVIDENCE_RESULT", {"status": "PASS", "fresh_strict_roots": len(targets),
         "verified_exported_artifact_parts": 6 * len(targets), "project_receipt_bindings": len(project),
         "closure_modules": len(closure), "source_replay_certificates": len(affected_modules),
         "inherited_external_modules": len(external), "actual_origin_audit": audit_summary,
         "required_heads": {owner: heads for audit in spec["audits"]
                            for owner, heads in audit["required_heads"].items()},
         "scope": "Authenticated evidence, exact published sources, current input/receipt bindings, fresh strict owned roots, exported output bytes, recursive changed-source certificates and complete Std3 actual-origin audit. Inherited project and official external foundations are not independently recompiled by this inspector."})


if __name__ == "__main__":
    main()

