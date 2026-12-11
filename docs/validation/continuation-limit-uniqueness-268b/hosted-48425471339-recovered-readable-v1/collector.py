#!/usr/bin/env python3
"""Create a NEW readable collection from the fixed successful 268b artifact.

No Lean invocation, Git mutation, network call or binary publication occurs.
Original compiled facets are checked in a temporary directory, then discarded.
This does not reproduce the unavailable historical 69-file readable selection.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tempfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
ACTION = "continuation-maps--breaking-limit-uniqueness"
RUN, JOB, ATTEMPT, ARTIFACT = 48425471339, 148737787581, 1, 16346061106
ARTIFACT_NAME = "continuation-limit-uniqueness-268b-48425471339-1"
ZIP_BYTES = 6493383
ZIP_SHA = "555ef2b34d8ddc8343a575c3865795efed30371cf4ad8c10bf80b9dacb8eab66"
MANIFEST_SHA = "d0342c736638d38f470d998eb065ac8e0596021e136f4bc910d0aad775a725b9"
PROOF = "2cd931f3f5cf256e56f3fa093a56f978fc2cfd40"
CONTROLLER = "622ffe1a0541f0d5fb7c3465ed889aee8a64e176"
TREE = "65955e520b8c1b05b77957590c0bc4619d4fee20"
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
REVIEW_BLOB = "d3fc1c0bf7344cc7b161bf156ad4eaf03398adf7"
AUDIT_LOG_SHA = "92095c4952106d6e5f6000722bd962d09958f460376d092333e15c8701d5dad5"
INHERITED_SHA = "0a520fed101f0300d9ef3b5834a60d4a3f59a23550c4c5a721034539c6e83670"
PREFIX = "JainFirst.Unconditional.ContinuationLimitUniqueness."
MODULES = ("Convergence", "Central", "EndAccounting", "EndComparison",
           "Density", "Native", "Paper", "Audit")
OWNED = [PREFIX + name for name in MODULES]
AUDIT = PREFIX + "Audit"
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
SOURCE_SHA = dict(zip(MODULES, (
    "8c90be42404737d19b57bbcef45f503d846301a8ae89a5c2165fd25f6c9ddbe8",
    "83b20b3b48dfb236a264a9cecc0cf054f10516a3b7d2265546c600980a9dae71",
    "caf89904cc642495793d3741bdf73a51779729c55615456aef5fd7b4afc9255b",
    "6e72e548f818ca313cd25a289e9b9167d13dfc0f0943b453fd9a67c174b51734",
    "a4eb1ef8801d6aef15cdb14b5928042a517d8604c3bfed0842b98b1879c009f5",
    "5d5b4deac4bbd6ab3d5c19f516047935da09562c0cb408b2214bad2047d948b4",
    "a60e43b58b62ff47e13e40f60445812a9b7fb5d4b64bcb2c370afb652e1fa2bb",
    "91a72a647744554eac1bf43211bbc47dd2691ff22a17b438fae89243d12dc035",
)))
CONTRIBUTION = "ci/lean/contributions/continuation-limit-uniqueness-20261209-268b.json"
WORKFLOW = ".github/workflows/continuation-limit-uniqueness-268b.yml"
SCANNER = "tools/lean/continuation_limit_uniqueness_audit_268b.py"
BOOTSTRAP = "tools/lean/continuation_class_constancy_577a_bootstrap.py"
RECIPE_SHA = {
    WORKFLOW: "533727e2650454d9562cf1420823f81091e3501e9815e98ce034955392769db8",
    SCANNER: "7118184050d7eeb38a0180cc3b22f3b8855e6b8549a15f5acf57c4fc599af304",
    BOOTSTRAP: "61ada857860fa5d8c14c7b26aa274b4a0bd31b059b35792636da8c1f677ea579",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
RECIPES = [CONTRIBUTION, "lean-toolchain", "lakefile.toml", "lake-manifest.json",
           "tools/lean/ci.py", "tools/lean/lean_gate.py", BOOTSTRAP, SCANNER, WORKFLOW]
SPEC = {"action": ACTION, "roots": OWNED[:-1], "audits": [AUDIT]}
BASELINE_MEMBER = "portable-bootstrap/checkpoint.json"
HEX = re.compile(r"[0-9a-f]{64}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def reject_constant(value):
    raise ValueError("Non-finite JSON constant: " + value)


def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=reject_constant)


def rendered(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode("utf-8")


def safe_name(name):
    require(isinstance(name, str), "Non-string evidence path")
    path = PurePosixPath(name)
    require(bool(name) and not path.is_absolute() and path.as_posix() == name
            and ".." not in path.parts and "\\" not in name
            and not any(ord(c) < 32 for c in name), "Unsafe relative evidence path")
    return path


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def load_module(path, name):
    # Keep the exact original 17-source domain unchanged, including nested imports.
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location(name, path)
    require(spec is not None and spec.loader is not None, "Cannot load pinned checker")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def same_fields(value, expected, label):
    require(isinstance(value, dict), label + ": not an object")
    for key, expected_value in expected.items():
        require(value.get(key) == expected_value, label + ": mismatched " + key)


def provider_records(args):
    raw = {
        "provider/run.json": args.provider_run.read_bytes(),
        "provider/artifacts.json": args.provider_artifacts.read_bytes(),
        "provider/jobs.json": args.provider_jobs.read_bytes(),
    }
    run, artifacts, jobs = [parse(raw[name]) for name in raw]
    same_fields(run, {
        "id": RUN, "run_attempt": ATTEMPT, "head_sha": CONTROLLER,
        "head_branch": "codex/validate-continuation-limit-uniqueness-268b",
        "event": "push", "path": WORKFLOW, "status": "completed", "conclusion": "success",
    }, "Provider run")
    for field in ("repository", "head_repository"):
        same_fields(run.get(field), {"full_name": REPOSITORY, "private": False}, field)
    require(artifacts.get("total_count") == len(artifacts.get("artifacts", [])),
            "Incomplete artifact metadata page")
    matches = [row for row in artifacts["artifacts"] if row.get("id") == ARTIFACT]
    require(len(matches) == 1, "Missing or duplicated original artifact")
    artifact = matches[0]
    same_fields(artifact, {"name": ARTIFACT_NAME, "size_in_bytes": ZIP_BYTES,
                          "digest": "sha256:" + ZIP_SHA, "expired": False}, "Original artifact")
    same_fields(artifact.get("workflow_run"), {
        "id": RUN, "head_sha": CONTROLLER,
        "repository_id": 1477884363, "head_repository_id": 1477884363,
        "head_branch": "codex/validate-continuation-limit-uniqueness-268b",
    }, "Original artifact producer")
    require(jobs.get("total_count") == len(jobs.get("jobs", [])), "Incomplete job metadata page")
    matches = [row for row in jobs["jobs"] if row.get("id") == JOB]
    require(len(matches) == 1, "Missing or duplicated original job")
    same_fields(matches[0], {"name": "scoped-proof-check", "run_id": RUN,
                            "status": "completed", "conclusion": "success"}, "Original job")
    for name in ("Incremental dependencies and fresh owned-root checks",
                 "Check the complete exhaustive audit transcript",
                 "Collect exact source and bounded owned compiler evidence"):
        steps = [row for row in matches[0]["steps"] if row.get("name") == name]
        require(len(steps) == 1 and steps[0].get("conclusion") == "success",
                "Required original job step did not succeed")
    return raw, artifact


def unpack_original(archive, stage):
    require(archive.stat().st_size == ZIP_BYTES, "Original ZIP size differs")
    with archive.open("rb") as stream:
        require(hashlib.file_digest(stream, "sha256").hexdigest() == ZIP_SHA,
                "Original ZIP provider digest differs")
    with zipfile.ZipFile(archive) as bundle:
        members = bundle.infolist()
        names = [member.filename for member in members]
        require(len(names) == 95 and len(set(names)) == len(names),
                "Original ZIP domain must be 94 indexed members plus its manifest")
        require(sum(member.file_size for member in members) < 64 * 1024**2,
                "Unexpected original unpacked size")
        for member in members:
            safe_name(member.filename)
            kind = stat.S_IFMT(member.external_attr >> 16)
            require(not member.is_dir() and kind in (0, stat.S_IFREG), "Nonregular ZIP member")
        marker = bundle.read("manifest.json")
        require(sha(marker) == MANIFEST_SHA, "Original manifest digest differs")
        manifest = parse(marker)
        same_fields(manifest, {
            "schema": "continuation-limit-uniqueness-raw-evidence-268b/v1",
            "source_commit": CONTROLLER, "source_tree": TREE,
            "proof_parent": PROOF, "proof_parent_tree": TREE,
            "build_status": "strict-roots-passed-review-required",
            "build_step_outcome": "success", "audit_scan_outcome": "success",
            "contribution": SPEC, "owned_roots": sorted(OWNED),
            "borrowed_binary_files_included": False,
        }, "Original manifest")
        expected = manifest.get("files")
        require(isinstance(expected, dict) and len(expected) == 94
                and set(names) == set(expected) | {"manifest.json"},
                "Original indexed member domain differs")
        for name, entry in expected.items():
            require(type(entry.get("bytes")) is int and entry["bytes"] >= 0
                    and isinstance(entry.get("sha256"), str) and HEX.fullmatch(entry["sha256"]),
                    "Malformed original member inventory")
            data = bundle.read(name)
            require(len(data) == entry["bytes"] and sha(data) == entry["sha256"],
                    "Original indexed member bytes differ: " + name)
            target = stage.joinpath(*safe_name(name).parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(data)
        (stage / "manifest.json").write_bytes(marker)
    return manifest


def source_binding(repo, target, stage, scanner):
    require(re.fullmatch(r"[0-9a-f]{40}", target), "Target must be a complete Git commit")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == target,
            "Checkout HEAD differs from requested target")
    for commit in (PROOF, CONTROLLER):
        require(git(repo, "rev-parse", commit + "^{tree}").decode().strip() == TREE,
                "Proof/controller tree differs")
    require(git(repo, "rev-parse", CONTROLLER + "^1").decode().strip() == PROOF,
            "Controller first parent differs")
    original = stage / "source"
    source_names = [m.replace(".", "/") + ".lean" for m in OWNED] + RECIPES
    actual = [p.relative_to(original).as_posix() for p in original.rglob("*") if p.is_file()]
    require(set(actual) == set(source_names), "Original source member inventory differs")
    for name in source_names:
        data = (original / name).read_bytes()
        require(git(repo, "show", PROOF + ":" + name) == data,
                "Original source differs from immutable proof: " + name)
        if name in RECIPE_SHA:
            require(sha(data) == RECIPE_SHA[name], "Pinned recipe differs: " + name)
    for name in MODULES:
        path = (PREFIX + name).replace(".", "/") + ".lean"
        require(sha((original / path).read_bytes()) == SOURCE_SHA[name], "Owned source differs")
    require(parse((original / CONTRIBUTION).read_bytes()) == SPEC, "Contribution differs")
    # Strip nested comments/strings. 'import all' does not import a module 'all'.
    pending, source_bytes, edges = list(OWNED), {}, {}
    pattern = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(.+?)\s*$")
    while pending:
        module = pending.pop()
        if module in source_bytes:
            continue
        path = module.replace(".", "/") + ".lean"
        data = git(repo, "show", PROOF + ":" + path)
        source_bytes[module] = data
        imports = []
        for line in scanner.strip_comments_and_strings(data.decode("utf-8")).splitlines():
            match = pattern.fullmatch(line)
            if match:
                tokens = match.group(1).split()
                if tokens and tokens[0] == "all":
                    tokens = tokens[1:]
                require(tokens and all(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", t)
                                       for t in tokens), "Unsupported import header")
                imports.extend(tokens)
        edges[module] = imports
        pending.extend(m for m in imports if m == "JainFirst" or m.startswith("JainFirst."))
    require(len(source_bytes) == 182, "Actual project import closure differs from reviewed 182")
    inputs = {m.replace(".", "/") + ".lean": data for m, data in source_bytes.items()}
    inputs.update({path: (original / path).read_bytes() for path in RECIPES})
    report = []
    for path, data in sorted(inputs.items()):
        before = git(repo, "ls-tree", "-z", PROOF, "--", path)
        after = git(repo, "ls-tree", "-z", target, "--", path)
        require(before == after and before, "Target changes a compiler input: " + path)
        require(git(repo, "show", target + ":" + path) == data,
                "Target input bytes differ: " + path)
        entry = before.decode("utf-8").rstrip("\0").split("\t", 1)
        mode, kind, blob = entry[0].split()
        require(kind == "blob" and mode in ("100644", "100755") and entry[1] == path,
                "Unexpected source input file mode")
        require(git_blob(data) == blob, "Input Git blob digest differs")
        report.append({"path": path, "sha256": sha(data), "bytes": len(data),
                       "git_blob": blob, "mode": mode})
    return {"schema": "continuation-limit-uniqueness-recovery-input-equivalence/v1",
            "proof_commit": PROOF, "target_commit": target, "project_source_count": 182,
            "recipe_count": 9, "files": report, "project_imports": edges, "result": "identical"}


def verify_receipts(stage, manifest, scanner, bootstrap):
    read = lambda name: parse((stage / name).read_bytes())
    plan = read("run/plan.json")
    same_fields(plan, {"action": ACTION, "source_commit": CONTROLLER,
                       "roots": sorted(OWNED), "audits": [AUDIT], "whole_project": False},
                "Original plan")
    require(plan == read("control/plan.json"), "Original plan copies differ")
    expected_source = {PREFIX + name: digest for name, digest in SOURCE_SHA.items()}
    require(plan["source_sha256"] == expected_source, "Plan source inventory differs")
    summary = read("run/summary.json")
    same_fields(summary, {"plan": plan, "exit_code": 0,
                         "status": "strict-roots-passed-review-required"}, "Original summary")
    bootstrap.read_saved_provenance(stage / "portable-bootstrap", summary["identity"], CONTROLLER)
    same_fields(manifest["producer"], {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(RUN),
        "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_SHA": CONTROLLER,
        "GITHUB_WORKFLOW_SHA": CONTROLLER, "GITHUB_EVENT_NAME": "push",
        "GITHUB_REF": "refs/heads/codex/validate-continuation-limit-uniqueness-268b",
    }, "Original producer")
    binding = read("control/limit-uniqueness-source-268b.json")
    same_fields(binding, {"source_commit": CONTROLLER, "source_tree": TREE,
                         "proof_parent": PROOF, "proof_parent_tree": TREE,
                         "contribution": SPEC, "producer": manifest["producer"]},
                "Original source binding")
    run = manifest["selected_run"]
    require(isinstance(run, str) and "/.lean-ci/runs/" in run
            and PurePosixPath(run).is_absolute() and ".." not in PurePosixPath(run).parts,
            "Invalid original strict run path")
    hosted_repo = run.split("/.lean-ci/runs/", 1)[0]
    same_fields(read("control/latest.json"), {"run": run, "status": summary["status"]},
                "Original latest pointer")
    console = read("control/hosted-console-268b.json")
    data = (stage / "control/hosted-console-268b.log").read_bytes()
    same_fields(console, {"exit_code": 0, "bytes": len(data), "sha256": sha(data),
        "command": ["python3", "tools/lean/ci.py", "build", "--plan", ".lean-ci/plan.json",
                    "--fresh", "--jobs", "1", "--memory-mib", "10000"]}, "Original console receipt")
    inherited_data = (stage / "run/strict-inherited.json").read_bytes()
    require(len(inherited_data) == 934700 and sha(inherited_data) == INHERITED_SHA,
            "Complete original inherited inventory differs")
    inherited = parse(inherited_data)
    same_fields(inherited, {"owned_roots": sorted(OWNED), "inputs_stable": True,
                            "acceptance": "dependency-progress-only"}, "Original inherited inputs")
    borrowed = inherited["borrowed"]
    require(isinstance(borrowed, dict) and len(borrowed) == 2262,
            "Original inherited file count differs")
    owned_stems = [PurePosixPath(m.replace(".", "/")) for m in OWNED]
    known = {}
    for path, item in borrowed.items():
        prefix = run + "/strict/"
        require(path.startswith(prefix), "Inherited target outside strict namespace")
        relative = safe_name(path[len(prefix):])
        require(str(relative).startswith("JainFirst/") or str(relative).startswith("JainFirst."),
                "Nonproject inherited target")
        require(not any(relative.parent == stem.parent and relative.name.startswith(stem.name + ".")
                        for stem in owned_stems), "Owned cached basename entered fresh namespace")
        require(item.get("source") == hosted_repo + "/.lake/build/lib/lean/" + str(relative)
                and isinstance(item.get("sha256"), str) and HEX.fullmatch(item["sha256"]),
                "Invalid inherited source/digest")
        known[path] = item["sha256"]
    receipt = read("run/strict-results.json")
    require(receipt.get("audits") == [AUDIT], "Strict audit inventory differs")
    records = receipt.get("records", [])
    require(len(records) == 8 and [row.get("module") for row in records] == OWNED,
            "Fresh dependency order or root inventory differs")
    outputs, external = {}, {}
    for row in records:
        module = row["module"]
        stem = module.replace(".", "/")
        same_fields(row, {"status": "passed", "exit_code": 0, "inputs_stable": True,
                          "compiler_sha256": COMPILER_SHA, "source_sha256": expected_source[module]},
                    "Fresh receipt " + module)
        command = row["compiler_command"]
        require(isinstance(command, list) and len(command) == 9
                and command[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"]
                and command[4:] == ["-o", run + "/strict/" + stem + ".olean",
                                   "-i", run + "/strict/" + stem + ".ilean",
                                   hosted_repo + "/" + stem + ".lean"]
                and row["command"][1:] == command[1:],
                "Unexpected original strict compiler command")
        log = (stage / ("run/logs/" + module + ".log")).read_bytes()
        require(sha(log) == row["log_sha256"], "Original root log digest differs")
        expected_outputs = {"strict/" + stem + suffix for suffix in FACETS}
        require(set(row["outputs_sha256"]) == expected_outputs, "Fresh six-facet domain differs")
        for path, digest in row["imports_sha256"].items():
            require(isinstance(path, str) and isinstance(digest, str) and HEX.fullmatch(digest),
                    "Invalid original imported digest")
            if "/JainFirst/" in path or re.search(r"/JainFirst\.", path):
                require(known.get(path) == digest,
                        "Project import is not inherited or earlier fresh output: " + path)
            else:
                require(path not in external or external[path] == digest,
                        "External import digest changed between fresh roots")
                external[path] = digest
        for path in sorted(expected_outputs):
            data = (stage / "run" / path).read_bytes()
            require(sha(data) == row["outputs_sha256"][path], "Fresh output facet digest differs")
            known[run + "/" + path] = sha(data)
            outputs["run/" + path] = {"bytes": len(data), "sha256": sha(data)}
    require(len(outputs) == 48, "Fresh output count differs")
    audit_data = (stage / ("run/logs/" + AUDIT + ".log")).read_bytes()
    require(len(audit_data) == 93963 and sha(audit_data) == AUDIT_LOG_SHA,
            "Exact original strict Audit transcript differs")
    rows = scanner.read_rows(audit_data.decode("utf-8"))
    audit = scanner.validate_rows(rows)
    same_fields(audit, {"transcript_complete": True, "modules": 7, "required_public": 44,
                       "contract_definitions": 10, "actual_origin_declarations": 77,
                       "private_declarations": 18,
                       "observed_axioms": sorted(scanner.ALLOWED_AXIOMS)}, "Replayed Audit scan")
    inventory = scanner.source_inventory(stage / "source")
    require({r["module"]: r["sha256"] for r in inventory} == expected_source,
            "Replayed audit source inventory differs")
    same_fields(read("control/owned-audit-scan-268b.json"),
                {"status": "transcript-validated", "audit_log_sha256": AUDIT_LOG_SHA, **audit},
                "Original Audit scanner receipt")
    return {"strict_roots": 8, "output_facets": 48, "borrowed_files": len(borrowed),
            "consistent_external_import_paths": len(external), "audit": audit, "outputs": outputs}, rows


def readable(data, label):
    text = data.decode("utf-8")
    require("\0" not in text and all(ord(c) >= 32 or c in "\t\r\n" for c in text),
            "Nonreadable publication text: " + label)
    patterns = (
        r"gh[pousr]_[A-Za-z0-9]{20,}",
        r"github_pat_[A-Za-z0-9_]{30,}",
        r"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----",
        r"(?i)https?://[^\s\"<>]+[?&](?:sig|signature|x-amz-signature|x-goog-signature)=",
        r"(?i)authorization\s*:\s*(?:bearer|token)\s+[A-Za-z0-9._-]{20,}",
    )
    require(not any(re.search(pattern, text) for pattern in patterns),
            "Potential credential or signed transport URL in selected text: " + label)
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--artifact-zip", type=Path, required=True)
    parser.add_argument("--provider-run", type=Path, required=True)
    parser.add_argument("--provider-artifacts", type=Path, required=True)
    parser.add_argument("--provider-jobs", type=Path, required=True)
    parser.add_argument("--independent-review", type=Path, required=True)
    parser.add_argument("--target-commit", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo = args.repo.resolve()
    destination = args.output.absolute()
    require(not destination.exists() and not destination.is_symlink(),
            "New collection output must not already exist")
    require(not any(p.is_symlink() for p in destination.parents),
            "Publication output parent is a symlink")
    provider, artifact = provider_records(args)
    review_bytes = args.independent_review.read_bytes()
    require(git_blob(review_bytes) == REVIEW_BLOB, "Independent NEW acceptance restatement differs")
    review = parse(review_bytes)
    same_fields(review, {"recordIdentity": "NEW-20261209-reviewer-acceptance-v1",
                         "result": "accepted", "action": ACTION,
                         "testedSourceCommit": PROOF, "testedSourceTree": TREE,
                         "controllerCommit": CONTROLLER,
                         "recommendedBlueprintStatus": "conditional"}, "Independent restatement")
    require(review["recovery"]["exactOldAcceptanceBytesRecovered"] is False,
            "Restatement mislabels recovered report bytes")
    with tempfile.TemporaryDirectory(prefix="limit-268b-original-") as temporary:
        stage = Path(temporary)
        original = unpack_original(args.artifact_zip, stage)
        for name, digest in RECIPE_SHA.items():
            require(sha((stage / "source" / name).read_bytes()) == digest,
                    "Pinned checker text differs before import")
        scanner = load_module(stage / "source" / SCANNER, "limit_268b_original_scanner")
        bootstrap = load_module(stage / "source" / BOOTSTRAP, "limit_268b_original_bootstrap")
        equivalence = source_binding(repo, args.target_commit, stage, scanner)
        mechanical, rows = verify_receipts(stage, original, scanner, bootstrap)
        omitted = set(mechanical["outputs"]) | {BASELINE_MEMBER}
        require(len(omitted) == 49 and omitted <= set(original["files"]), "Omission domain differs")
        retained = set(original["files"]) - omitted
        require(len(retained) == 45, "Readable original member count differs")
        publication = {"original-manifest.json": (stage / "manifest.json").read_bytes(),
                       "independent-acceptance-new.json": review_bytes,
                       "collector.py": Path(__file__).read_bytes(),
                       "input-equivalence-new.json": rendered(equivalence),
                       "audit-rows-new.json": rendered(rows),
                       "audit-scan-new.json": rendered(mechanical["audit"]),
                       **provider}
        for name in sorted(retained):
            require(PurePosixPath(name).suffix in
                    {".json", ".py", ".lean", ".log", ".md", ".txt", ".toml", ".yml", ".yaml"}
                    or name == "source/lean-toolchain", "Unexpected readable member extension")
            publication[name] = (stage / name).read_bytes()
        fence = chr(96) * 3
        for owner in OWNED[:-1]:
            public = [row for row in rows["PUBLIC"] if row["module"] == owner]
            contracts = {row["name"]: row["body"] for row in rows["CONTRACT"]}
            content = "# Actual original Audit output: " + owner + "\n\n"
            content += "New readable rendering of the exact original strict Audit JSON rows.\n"
            for row in public:
                content += "\n## " + row["name"] + "\n\n" + fence + "lean\n"
                content += row["type"] + "\n" + fence + "\n"
                if row["name"] in contracts:
                    content += "\nComplete printed body:\n\n" + fence + "lean\n"
                    content += contracts[row["name"]] + "\n" + fence + "\n"
            publication["actual-types-new/" + owner.rsplit(".", 1)[1] + ".md"] = content.encode()
        mechanical.update({
            "schema": "continuation-limit-uniqueness-recovery-mechanical-acceptance/v1",
            "result": "accepted",
            "acceptance_scope": "Reverified original artifact, receipts, Audit and immutable input equivalence; mathematical contract acceptance is the pinned independent restatement.",
            "input_equivalence": {"path": "input-equivalence-new.json",
                                  "sha256": sha(rendered(equivalence)),
                                  "project_sources": 182, "recipes": 9},
            "collection_identity": "NEW-268b-recovery-readable-v1",
            "original_run": RUN, "attempt": ATTEMPT, "original_artifact": ARTIFACT,
            "original_zip_sha256": ZIP_SHA, "original_manifest_sha256": MANIFEST_SHA,
            "proof_commit": PROOF, "controller_commit": CONTROLLER,
            "target_commit": args.target_commit, "original_members": 94,
            "retained_original_members": 45, "omitted_original_members": 49,
            "independent_review_git_blob": REVIEW_BLOB,
            "lean_invocations": 0, "git_mutations": 0,
            "scope": [
                "Original provider ZIP and all 94 indexed members were checked, including all 48 fresh output facets.",
                "Original receipts bind exact immutable sources, commands, compiler digest, logs, inherited inputs and earlier fresh outputs.",
                "The original pinned scanner was replayed on the single exact original strict Audit log.",
                "External compiler/package bytes are not rebuilt or republished; original provider-bound provenance and accepted review remain their evidence.",
                "The new independent restatement records the mathematical acceptance completed before the workspace failure.",
                "This new collection does not reproduce the unavailable old 69-file selection or its manifest.",
                "Conditional graph application, normal blueprint build and branch publication remain separate reviewed actions.",
            ],
        })
        publication["mechanical-acceptance.json"] = rendered(mechanical)
        publication["README.md"] = (
            "# Recovered original hosted evidence: NEW readable collection\n\n"
            "This collection re-verifies original successful run 48425471339, attempt 1, "
            "and original artifact 16346061106. It is newly collected after workspace loss. "
            "It is not the lost 69-file selection, whose historical manifest SHA256 was "
            "6aa156d35e46e2d9562c4f68e75d405ebdeea86b125eaa95a3dfe59c5187a994.\n\n"
            "All original member bytes, eight fresh compiler receipts, 48 output facets and "
            "the complete original Audit were checked without rerunning Lean. Original readable "
             "bytes remain unchanged at their original archive paths. The whole strict-inherited.json is retained. "
            "All 48 binary output facets and the large inherited baseline checkpoint inventory "
            "are deliberately omitted from Git publication; the manifest records their exact "
            "hashes and original public provider reference. No binary is encoded or republished.\n\n"
            "The independent acceptance restatement is a new reviewer-authored report of the "
            "completed pre-loss contract review. The uniqueness implication for the original "
            "supplied continuation readings is accepted. The appropriate graph status is "
            "Conditional with the two original convergence-production prerequisites retained. "
            "This action does not establish existence/extraction of those readings or the full "
            "Jain conjecture. Graph changes and publication still require the normal builder "
            "and independent target-only differential review.\n"
        ).encode()
        disclosure = []
        for name, data in sorted(publication.items()):
            readable(data, name)
            disclosure.append({"path": name, "sha256": sha(data), "bytes": len(data)})
        publication["public-disclosure-scope-new.json"] = rendered({
            "schema": "continuation-limit-uniqueness-readable-disclosure/v1",
            "scope": "Repository sources, original public-run logs/receipts/hash inventories, public provider metadata, and explicitly new verification/review text.",
            "excluded": "Compiled facets, compressed or encoded payloads, signed transport responses, credentials, environment dumps and unrelated workspace data.",
            "credential_or_signed_url_pattern_hits": 0, "files": disclosure,
            "limits": "Pattern checks supplement the source-reviewed fixed selection; they are not a general secret detector.",
        })
        destination.mkdir(parents=True, exist_ok=False)
        index = {}
        for name, data in sorted(publication.items()):
            readable(data, name)
            target = destination.joinpath(*safe_name(name).parts)
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                stream.write(data)
            index[name] = {"sha256": sha(data), "bytes": len(data)}
        manifest = {
            "schema": "continuation-limit-uniqueness-recovered-readable/v1",
            "collection_identity": "NEW-268b-recovery-readable-v1",
            "target_commit": args.target_commit, "original_run": RUN, "attempt": ATTEMPT,
            "original_artifact": artifact, "original_zip_sha256": ZIP_SHA,
            "original_manifest_sha256": MANIFEST_SHA,
            "retained_original_members": {name: original["files"][name] for name in sorted(retained)},
            "omitted_original_members": {
                name: {**original["files"][name],
                       "reason": "compiled output facet" if name in mechanical["outputs"]
                                 else "large inherited baseline checkpoint inventory",
                       "provider_artifact": ARTIFACT,
                       "provider_api_url": "https://api.github.com/repos/" + REPOSITORY
                                          + "/actions/artifacts/" + str(ARTIFACT)}
                for name in sorted(omitted)},
            "legacy_unavailable_selection": {
                "manifest_sha256": "6aa156d35e46e2d9562c4f68e75d405ebdeea86b125eaa95a3dfe59c5187a994",
                "files": 69, "bytes": 2135180, "status": "historical-not-reproduced"},
            "binary_or_encoded_payloads_included": False,
            "files": index, "file_count_including_manifest": len(index) + 1,
        }
        data = rendered(manifest)
        readable(data, "manifest.json")
        (destination / "manifest.json").write_bytes(data)
        print(json.dumps({"result": "reverified-and-collected", "output": str(destination),
                          "manifest_sha256": sha(data), "files": len(index) + 1,
                          "bytes": sum(item["bytes"] for item in index.values()) + len(data),
                          "lean_invocations": 0}))
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, KeyError, OSError, UnicodeError, zipfile.BadZipFile,
            subprocess.CalledProcessError) as error:
        print("268b recovery rejected: " + str(error), file=sys.stderr)
        raise SystemExit(1)
