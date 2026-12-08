#!/usr/bin/env python3
"""Independent reader for one immutable contribution's standard Lean CI evidence.

This program never imports or executes repository/checkpoint code, and never
restores a cache. `pin` records reviewed source/control bytes from Git. `observe`
checks a completed GitHub job and the fresh (not incremental) audit transcript.
`checkpoint` additionally streams an authenticated common checkpoint, hashes
every entry, and retains only its small run directory. Mathematical/original-
contract acceptance is always a separate human/agent review.
"""

import argparse
import contextlib
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
import tempfile


SCHEMA = "jain-independent-common-ci-v1"
CHECKPOINT_SCHEMA = "jain-lean-checkpoint-v1"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OUTPUT_PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
CONTROLS = (".github/workflows/lean-ci.yml", "tools/lean/ci.py", "tools/lean/lean_gate.py")
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9]*)+")
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_pairs(xs):
    result = {}
    for key, value in xs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_pairs)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return parse(Path(path).read_bytes())


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def safe(name):
    p = PurePosixPath(name)
    require(name and "\\" not in name and "\0" not in name and
            not p.is_absolute() and ".." not in p.parts and str(p) == name,
            f"Unsafe archive or repository path: {name!r}")
    return name


def source_path(module):
    require(MODULE.fullmatch(module), f"Invalid owned module name: {module!r}")
    return module.replace(".", "/") + ".lean"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def source_bytes(repo, commit, path):
    require(HEX40.fullmatch(commit), "Source must be a full immutable commit SHA")
    return git(repo, "show", commit + ":" + safe(path))


def normalize_log(raw):
    text = raw.decode("utf-8-sig")
    text = re.sub(r"\x1b\[[0-9;]*m", "", text)
    return "\n".join(re.sub(r"^\d{4}-\d\d-\d\dT[0-9:.]+Z ", "", line)
                     for line in text.splitlines())


def json_objects(text):
    decoder = json.JSONDecoder(object_pairs_hook=unique_pairs)
    result = []
    for match in re.finditer(r"(?m)^\s*\{", text):
        try:
            value, _ = decoder.raw_decode(text[match.start():].lstrip())
        except (json.JSONDecodeError, ValueError):
            continue
        if isinstance(value, dict):
            result.append(value)
    return result


def audit_rows(text, marker):
    rows = {kind: [] for kind in ("AXIOMS", "ORIGIN", "SUMMARY", "TOTAL", "PUBLIC")}
    for line in text.splitlines():
        if marker + "_" not in line:
            continue
        tail = line.split(marker + "_", 1)[1]
        kind, sep, payload = tail.partition(" ")
        require(sep and kind in rows, f"Unknown/malformed audit marker: {tail[:100]}")
        rows[kind].append(parse(payload))
    return rows


def check_audit(text, policy):
    rows = audit_rows(text, policy["marker"])
    declarations = rows["AXIOMS"]
    require(declarations, "No freshly executed recursive-axiom audit rows")
    by_name = {r["name"]: r for r in declarations}
    require(len(by_name) == len(declarations), "Duplicate audited declaration")
    expected_origins = set(policy["origins"])
    require(len(expected_origins) == len(policy["origins"]), "Duplicate policy origin")
    require({r["module"] for r in declarations} == expected_origins,
            "Actual audit origin domain differs from reviewed policy")
    for row in declarations:
        require(isinstance(row["axioms"], list) and set(row["axioms"]) <= ALLOWED_AXIOMS,
                f"Unexpected recursive axiom in {row['name']}")
        require(row["kind"] != "axiom", f"Owned axiom declaration: {row['name']}")
        require(type(row["private"]) is bool and type(row["required_public"]) is bool,
                "Malformed visibility markers")
    actual_public = {r["name"]: {"module": r["module"], "kind": r["kind"]}
                     for r in declarations if r["required_public"]}
    require(actual_public == policy["required_public"], "Required public heads/kinds/origins differ")
    for name in actual_public:
        row = by_name[name]
        require(not row["private"] and row.get("exported", True) is True,
                f"Required head is not public/exported: {name}")
    origins = {r["module"]: r for r in rows["ORIGIN"]}
    require(set(origins) == expected_origins and len(origins) == len(rows["ORIGIN"]),
            "Missing or duplicated origin summaries")
    for owner, origin in origins.items():
        local = [r for r in declarations if r["module"] == owner]
        require(origin["declarations"] == len(local) and
                origin["private"] == sum(r["private"] for r in local) and
                origin["required_public"] == sum(r["required_public"] for r in local),
                f"Origin count mismatch: {owner}")
    summaries = rows["SUMMARY"] + rows["TOTAL"]
    require(len(summaries) == 1, "Expected one complete fresh audit summary")
    summary = summaries[0]
    require(summary.get("origins", summary.get("modules")) == len(expected_origins) and
            summary["declarations"] == len(declarations) and
            summary["private"] == sum(r["private"] for r in declarations) and
            summary["required_public"] == len(actual_public), "Global audit count mismatch")
    observed_axioms = sorted({a for r in declarations for a in r["axioms"]})
    if "distinct_axioms" in summary:
        require(set(summary["distinct_axioms"]) == set(observed_axioms) and
                len(summary["distinct_axioms"]) == len(observed_axioms), "Axiom summary mismatch")
    if "allowed_axioms" in summary:
        require(set(summary["allowed_axioms"]) == ALLOWED_AXIOMS, "Axiom allowlist changed")
    if rows["PUBLIC"]:
        public = {r["name"]: r for r in rows["PUBLIC"]}
        require(set(public) == set(actual_public) and len(public) == len(rows["PUBLIC"]),
                "PUBLIC rows do not match complete required-head domain")
        for name, row in public.items():
            require(row["module"] == by_name[name]["module"] and
                    row["kind"] == by_name[name]["kind"], "PUBLIC/AXIOMS disagreement")
    return {"declarations": len(declarations), "private": sum(r["private"] for r in declarations),
            "required_public": actual_public, "origins": origins,
            "recursive_axioms": observed_axioms,
            "canonical_rows_sha256": sha((json.dumps(rows, sort_keys=True) + "\n").encode())}


def check_consumer(text, consumer, audit):
    printed = {}
    for name, raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        require(name not in printed, "Duplicate consumer axiom transcript")
        axioms = {x.strip() for x in raw.split(",") if x.strip()}
        require(axioms <= ALLOWED_AXIOMS, f"Unexpected consumer axiom: {name}")
        printed[name] = sorted(axioms)
    audited = {name for name, row in audit["required_public"].items()
               if row == {"module": consumer["module"], "kind": "theorem"}}
    needed = set(consumer["heads"])
    require(needed and needed <= set(printed) | audited,
            "Consumer conclusions lack fresh recursive-axiom checks")
    return {"module": consumer["module"], "heads": sorted(needed),
            "printed_axioms": printed, "audited_heads": sorted(needed & audited)}


def pin(args):
    policy = read(args.policy)
    commit = git(args.repo, "rev-parse", args.commit + "^{commit}").decode().strip()
    manifest_raw = source_bytes(args.repo, commit, args.manifest)
    manifest = parse(manifest_raw)
    require(set(manifest) == {"action", "roots", "audits"}, "Unexpected manifest structure")
    require(manifest["audits"], "Fresh manifest needs explicit audits")
    roots = manifest["roots"] + manifest["audits"]
    require(len(roots) == len(set(roots)), "Manifest roots overlap or repeat")
    require(policy["audit"]["module"] in manifest["audits"], "Audit module absent from manifest audits")
    require(policy["consumer"]["module"] in roots, "Consumer is not a fresh owned root")
    require(set(policy["audit"]["origins"]) <= set(roots), "Audited origin is not freshly owned")
    require(set(manifest["roots"]) <= set(policy["audit"]["origins"]),
            "Every implementation root must be in the exhaustive actual-origin audit")
    paths = [source_path(m) for m in roots] + [args.manifest] + list(CONFIGS + CONTROLS)
    files = {path: {"sha256": sha(source_bytes(args.repo, commit, path)),
                    "git_blob": git(args.repo, "rev-parse", commit + ":" + path).decode().strip()}
             for path in paths}
    result = {"schema": SCHEMA, "repository": "gexahedron/unit-vector-flows-lean",
              "source_commit": commit, "manifest_path": args.manifest, "manifest": manifest,
              "files": files, "policy": policy, "compiler_sha256": COMPILER,
              "memory_mib": args.memory_mib, "checker_sha256": sha(Path(__file__).read_bytes()),
              "decision": "PINNED_FOR_INDEPENDENT_EXECUTION_REVIEW"}
    save(args.output, result)
    print(json.dumps({"status": result["decision"], "roots": len(roots), "source_commit": commit}))


def verify_sources(repo, pin, execution_commit):
    require(HEX40.fullmatch(execution_commit), "No immutable tested source commit")
    for path, want in pin["files"].items():
        raw = source_bytes(repo, execution_commit, path)
        require(sha(raw) == want["sha256"], f"Tested source/control differs from reviewed pin: {path}")


def fresh_blocks(log, roots):
    # Incremental compilation can print an identical audit before --fresh.
    # Only output bracketed by the strict, private-output compiler commands counts.
    blocks, order, commands = {}, [], {}
    current = None
    for line in log.splitlines():
        if line.startswith("+ "):
            current = None
            command = shlex.split(line[2:])
            if command and "/strict/" in line and "-o" in command and command[-1].endswith(".lean"):
                matches = [m for m in roots if command[-1].endswith("/" + source_path(m))]
                require(len(matches) == 1, "Unrecognized/ambiguous fresh owned compiler command")
                current = matches[0]
                require(current not in blocks, f"Repeated fresh compile in one job: {current}")
                blocks[current], commands[current] = [], command
                order.append(current)
        elif current is not None:
            if line.startswith("##[endgroup]"):
                current = None
            else:
                blocks[current].append(line)
    require(set(blocks) == set(roots), "A manifest-owned root has no fresh compiler command")
    return {m: "\n".join(lines) for m, lines in blocks.items()}, commands, order


def command_shape(command, module, memory, run_tag=None):
    require(len(command) == 9, f"Unexpected compiler argument count for {module}")
    require(command[1:4] == ["-DwarningAsError=true", "-j1", f"-M{memory}"] and
            command[4] == "-o" and command[6] == "-i", f"Strict compiler flags changed: {module}")
    relative = source_path(module)[:-5]
    require(command[5].endswith("/strict/" + relative + ".olean") and
            command[7] == command[5][:-6] + ".ilean" and
            command[-1].endswith("/" + relative + ".lean"), f"Unexpected compiler paths: {module}")
    if run_tag is not None:
        require(f"/.lean-ci/runs/{run_tag}/strict/" in command[5], "Compiler output has wrong run identity")


def observe(args, pin):
    run, job = read(args.run), read(args.job)
    require(run["id"] == args.run_id and run["run_attempt"] == args.attempt,
            "Run/attempt metadata mismatch")
    require(run["status"] == "completed" and run["conclusion"] == "success", "Run did not succeed")
    require(run["path"] == ".github/workflows/lean-ci.yml" and
            run["head_repository"]["full_name"] == pin["repository"], "Wrong producer workflow/repository")
    require(run["head_sha"] == pin["source_commit"], "Run does not test the pinned proof head")
    require(job["id"] == args.job_id and job["run_id"] == args.run_id and
            job["status"] == "completed" and job["conclusion"] == "success", "Job identity or conclusion mismatch")
    steps = {s["name"]: s for s in job["steps"]}
    for name in ("Install the pinned Lean toolchain", "Plan this contribution",
                 "Incremental build and scoped fresh checks", "Package a portable checkpoint and complete logs",
                 "Upload checkpoint"):
        require(name in steps and steps[name]["conclusion"] == "success", f"Required step did not pass: {name}")
    raw_log = Path(args.log).read_bytes()
    log = normalize_log(raw_log)
    objects = json_objects(log)
    plans = [o for o in objects if o.get("schema") == CHECKPOINT_SCHEMA and "source_sha256" in o]
    require(len(plans) == 1, "Expected one complete logged common-CI plan")
    plan = plans[0]
    manifest = pin["manifest"]
    roots = manifest["roots"] + manifest["audits"]
    expected_source = {m: pin["files"][source_path(m)]["sha256"] for m in roots}
    require(plan["action"] == manifest["action"] and set(plan["roots"]) == set(roots) and
            len(plan["roots"]) == len(roots) and plan["audits"] == manifest["audits"] and
            plan["source_sha256"] == expected_source and plan["whole_project"] is False,
            "Logged plan differs from the pinned contribution")
    execution_commit = plan["source_commit"]
    verify_sources(args.repo, pin, execution_commit)
    parents = re.findall(r"(?m)^parent ([0-9a-f]{40})$",
                         git(args.repo, "cat-file", "-p", execution_commit).decode())
    if run["event"] == "pull_request":
        require(execution_commit == pin["source_commit"] or
                len(parents) == 2 and parents[1] == pin["source_commit"], "Tested PR merge is unrelated to proof head")
    else:
        require(run["event"] in ("push", "workflow_dispatch") and execution_commit == pin["source_commit"],
                "Unexpected producer event or tested source")
    blocks, commands, order = fresh_blocks(log, roots)
    for module, command in commands.items():
        command_shape(command, module, pin["memory_mib"])
    audit = check_audit(blocks[pin["policy"]["audit"]["module"]], pin["policy"]["audit"])
    consumer = check_consumer(blocks[pin["policy"]["consumer"]["module"]], pin["policy"]["consumer"], audit)
    packs = [o for o in objects if set(o) == {"archive", "sha256", "bytes", "files"} and
             o["archive"].endswith("/.lean-ci/checkpoint.tar.gz")]
    require(len(packs) == 1 and HEX64.fullmatch(packs[0]["sha256"]), "No unique completed checkpoint pack record")
    result = {"schema": SCHEMA, "decision": "OBSERVED_STANDARD_CI_SUCCESS",
              "source_commit": pin["source_commit"], "tested_commit": execution_commit,
              "run_id": args.run_id, "run_attempt": args.attempt, "job_id": args.job_id,
              "log_sha256": sha(raw_log), "plan": plan, "fresh_commands": commands,
              "fresh_order": order, "audit": audit, "consumer": consumer, "pack": packs[0],
              "checker_sha256": sha(Path(__file__).read_bytes()),
              "limits": ["Checkpoint and compiled output bytes have not been independently read in observe mode.",
                         "Original mathematical contract acceptance is separate.",
                         "No later main compatibility or whole-conjecture conclusion is asserted."]}
    return result


class HashReader:
    def __init__(self, base):
        self.base, self.hash, self.size = base, hashlib.sha256(), 0

    def read(self, n=-1):
        block = self.base.read(n)
        self.hash.update(block)
        self.size += len(block)
        return block


def checkpoint(args, pin, observation):
    require(args.archive is not None, "Checkpoint mode requires --archive FILE or --archive -")
    output_parent = Path(args.output).resolve().parent
    output_parent.mkdir(parents=True, exist_ok=True)
    # An untrusted archive never chooses a source path or runs a helper. Every
    # member, including cache-only bytes that are discarded, is hashed first.
    with tempfile.TemporaryDirectory(prefix="checkpoint-review-", dir=output_parent) as temp:
        retained = Path(temp)
        seen, hashes, total, kept_total = set(), {}, 0, 0
        metadata = None
        with contextlib.ExitStack() as stack:
            stream = sys.stdin.buffer if args.archive == "-" else stack.enter_context(open(args.archive, "rb"))
            reader = HashReader(stream)
            with tarfile.open(fileobj=reader, mode="r|gz") as archive:
                for member in archive:
                    name = safe(member.name)
                    require(member.isfile() and name not in seen, "Nonregular or duplicate archive member")
                    require(0 <= member.size <= 2 * 1024**3, "Oversize individual checkpoint member")
                    seen.add(name)
                    total += member.size
                    require(total <= 64 * 1024**3, "Expanded checkpoint exceeds common-tool limit")
                    if metadata is None:
                        require(name == "checkpoint.json" and member.size <= 64 * 1024**2,
                                "Checkpoint inventory must be first")
                        raw = archive.extractfile(member).read()
                        metadata = parse(raw)
                        require(metadata["schema"] == CHECKPOINT_SCHEMA, "Wrong checkpoint schema")
                        require(metadata["source_commit"] == observation["tested_commit"], "Checkpoint source mismatch")
                        producer = metadata["producer"]
                        require(producer["GITHUB_REPOSITORY"] == pin["repository"] and
                                str(producer["GITHUB_RUN_ID"]) == str(args.run_id) and
                                str(producer["GITHUB_RUN_ATTEMPT"]) == str(args.attempt) and
                                producer["GITHUB_SHA"] == observation["tested_commit"], "Checkpoint producer mismatch")
                        require(producer["GITHUB_EVENT_NAME"] == read(args.run)["event"],
                                "Checkpoint producer event mismatch")
                        workflow_commit = producer["GITHUB_WORKFLOW_SHA"]
                        for control in CONTROLS:
                            require(sha(source_bytes(args.repo, workflow_commit, control)) ==
                                    pin["files"][control]["sha256"],
                                    f"Executed workflow/control differs from pinned source: {control}")
                        require(metadata["acceptance"] == "cache-and-progress-only", "Unexpected producer acceptance label")
                        identity = metadata["identity"]
                        require(identity["compiler_sha256"] == pin["compiler_sha256"] and
                                identity["platform"] == "Linux" and identity["architecture"] == "x86_64",
                                "Wrong compiler/platform identity")
                        require(identity["configuration"] == {p: pin["files"][p]["sha256"] for p in CONFIGS},
                                "Checkpoint package/compiler configurations differ")
                        abi = sha(json.dumps(identity, sort_keys=True).encode())[:32]
                        expected = metadata["files_sha256"]
                        require(isinstance(expected, dict) and "checkpoint.json" not in expected, "Invalid file inventory")
                        for path, digest in expected.items():
                            safe(path)
                            require(HEX64.fullmatch(digest) and
                                    (path.startswith(f"cache/{abi}/") or path.startswith("runs/")),
                                    "Invalid inventory path/hash")
                        (retained / name).write_bytes(raw)
                        hashes[name] = sha(raw)
                        continue
                    require(name in expected, "Uninventoried checkpoint member")
                    keep = name.startswith("runs/")
                    kept_total += member.size if keep else 0
                    require(kept_total <= 512 * 1024**2, "Run evidence exceeds bounded local retention")
                    if keep:
                        dest = retained / name
                        dest.parent.mkdir(parents=True, exist_ok=True)
                        target = stack.enter_context(dest.open("xb"))
                    else:
                        target = None
                    digest, count = hashlib.sha256(), 0
                    with archive.extractfile(member) as body:
                        while block := body.read(1024 * 1024):
                            digest.update(block)
                            count += len(block)
                            if target:
                                target.write(block)
                    if target:
                        target.close()
                    require(count == member.size and digest.hexdigest() == expected[name],
                            f"Actual checkpoint bytes differ from inventory: {name}")
                    if keep:
                        hashes[name] = digest.hexdigest()
            while reader.read(1024 * 1024):
                pass
        require(metadata is not None and seen == set(expected) | {"checkpoint.json"}, "Incomplete checkpoint inventory")
        pack = observation["pack"]
        require(reader.hash.hexdigest() == pack["sha256"] and reader.size == pack["bytes"] and
                len(expected) == pack["files"], "Actual archive does not match authenticated CI pack output")
        runs = list((retained / "runs").iterdir())
        require(len(runs) == 1 and runs[0].is_dir(), "Common checkpoint must contain exactly its latest run")
        run = runs[0]
        plan = read(run / "plan.json")
        summary, results, inherited = (read(run / p) for p in
                                       ("summary.json", "strict-results.json", "strict-inherited.json"))
        require(plan == observation["plan"] and summary["plan"] == plan and
                summary["identity"] == metadata["identity"] and
                summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0,
                "Raw common-CI summary/plan did not certify fresh success")
        require(inherited["owned_roots"] == plan["roots"] and inherited["inputs_stable"] is True,
                "Inherited namespace receipt is absent or unstable")
        owned_stems = [source_path(m)[:-5] for m in plan["roots"]]
        for alias, item in inherited["borrowed"].items():
            require(f"/.lean-ci/runs/{run.name}/strict/" in alias and
                    "/.lake/build/lib/lean/" in item["source"] and HEX64.fullmatch(item["sha256"]),
                    "Invalid borrowed namespace path or digest")
            require(not any(("/" + stem + ".") in alias for stem in owned_stems),
                    "An owned output was borrowed from cache instead of freshly compiled")
        require(results["audits"] == pin["manifest"]["audits"] and
                results["acceptance"] == "compiler-results-only-independent-audit-review-required",
                "Raw strict receipt audit contract differs")
        records = results["records"]
        require([r["module"] for r in records] == observation["fresh_order"], "Raw fresh order differs from executed log")
        completed_outputs, checked = {}, {}
        for row in records:
            module = row["module"]
            require(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True,
                    f"Unsuccessful raw strict compiler receipt: {module}")
            require(row["compiler_sha256"] == pin["compiler_sha256"] and
                    row["source_sha256"] == plan["source_sha256"][module], "Compiler/source receipt mismatch")
            require(row["command"] == observation["fresh_commands"][module] and
                    row["command"][1:] == row["compiler_command"][1:], "Raw command differs from executed command")
            command_shape(row["compiler_command"], module, pin["memory_mib"], run.name)
            relative = source_path(module)[:-5]
            want_outputs = {"strict/" + relative + part for part in OUTPUT_PARTS}
            require(set(row["outputs_sha256"]) == want_outputs, f"Missing or extra owned output parts: {module}")
            for path, digest in row["outputs_sha256"].items():
                require(hashes["runs/" + run.name + "/" + path] == digest, f"Owned output hash mismatch: {path}")
            log_path = run / "logs" / (module + ".log")
            raw_log = log_path.read_bytes()
            require(sha(raw_log) == row["log_sha256"], "Fresh raw compiler log mismatch")
            for alias, digest in row["imports_sha256"].items():
                is_owned = any(("/" + stem + ".") in alias for stem in owned_stems)
                require(not is_owned or f"/.lean-ci/runs/{run.name}/strict/" in alias,
                        "Owned import resolved outside the fresh namespace")
                if "/strict/" in alias:
                    local = "strict/" + alias.split("/strict/", 1)[1]
                    if local in completed_outputs:
                        require(completed_outputs[local] == digest, "Owned import is not the previous fresh output")
                    else:
                        require(alias in inherited["borrowed"] and
                                inherited["borrowed"][alias]["sha256"] == digest,
                                "Unaccounted fresh-namespace import")
            completed_outputs.update(row["outputs_sha256"])
            checked[module] = {"source_sha256": row["source_sha256"], "log_sha256": row["log_sha256"],
                               "outputs_sha256": row["outputs_sha256"], "direct_inputs": len(row["imports_sha256"])}
        actual_strict_files = {p[len("runs/" + run.name + "/"):] for p in hashes
                               if p.startswith("runs/" + run.name + "/strict/")}
        require(actual_strict_files == set(completed_outputs),
                "Extra or missing physical files in the fresh owned namespace")
        raw_audit = (run / "logs" / (pin["policy"]["audit"]["module"] + ".log")).read_text()
        actual_audit = check_audit(raw_audit, pin["policy"]["audit"])
        require(actual_audit == observation["audit"], "Raw audit differs from fresh hosted audit transcript")
        consumer_text = (run / "logs" / (pin["policy"]["consumer"]["module"] + ".log")).read_text()
        require(check_consumer(consumer_text, pin["policy"]["consumer"], actual_audit) == observation["consumer"],
                "Raw Consumer evidence differs from hosted transcript")
        result = dict(observation)
        result.update(decision="OWNED_ARTIFACT_BYTES_AND_EXECUTED_AUDIT_VERIFIED",
                      actual_archive_sha256=reader.hash.hexdigest(), actual_archive_bytes=reader.size,
                      checked_archive_files=len(seen), checked_uncompressed_bytes=total,
                      retained_run_bytes=kept_total, owned_roots=checked,
                      retained_files_sha256=hashes,
                      inherited_namespace_receipt_sha256=sha((run / "strict-inherited.json").read_bytes()),
                      limits=["Mathematical/original-contract review remains a separate requirement.",
                              "Inherited project dependencies retain the common Lake cache trust model; this does not replay their proofs or independently reconstruct their transitive source closure.",
                              "Every actual checkpoint member was hash-checked; only the raw owned run was retained.",
                              "No later main compatibility or whole-conjecture conclusion is asserted."])
        destination = output_parent / ("run-evidence-" + str(args.run_id) + "-" + str(args.attempt))
        require(not destination.exists(), "Refusing to overwrite an existing retained evidence directory")
        shutil.move(str(retained), str(destination))
        result["retained_evidence_directory"] = str(destination)
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    p = commands.add_parser("pin")
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--commit", required=True)
    p.add_argument("--manifest", required=True)
    p.add_argument("--policy", type=Path, required=True)
    p.add_argument("--memory-mib", type=int, default=10000)
    p.add_argument("--output", type=Path, required=True)
    for name in ("observe", "checkpoint"):
        p = commands.add_parser(name)
        p.add_argument("--repo", type=Path, required=True)
        p.add_argument("--pin", type=Path, required=True)
        p.add_argument("--run", type=Path, required=True)
        p.add_argument("--job", type=Path, required=True)
        p.add_argument("--log", type=Path, required=True)
        p.add_argument("--run-id", type=int, required=True)
        p.add_argument("--attempt", type=int, required=True)
        p.add_argument("--job-id", type=int, required=True)
        p.add_argument("--output", type=Path, required=True)
        if name == "checkpoint":
            p.add_argument("--archive", required=True)
    args = parser.parse_args()
    if args.mode == "pin":
        pin(args)
    else:
        frozen = read(args.pin)
        require(frozen["schema"] == SCHEMA, "Wrong independent policy schema")
        require(frozen["checker_sha256"] == sha(Path(__file__).read_bytes()), "Checker changed after policy pinning")
        observation = observe(args, frozen)
        result = checkpoint(args, frozen, observation) if args.mode == "checkpoint" else observation
        save(args.output, result)
        print(json.dumps({"decision": result["decision"], "source_commit": result["source_commit"],
                          "tested_commit": result["tested_commit"], "run_id": args.run_id,
                          "fresh_roots": len(result["fresh_order"]), "audit_declarations": result["audit"]["declarations"]}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, tarfile.TarError, subprocess.CalledProcessError) as error:
        print(f"INDEPENDENT_REVIEW_REJECTED: {error}", file=sys.stderr)
        sys.exit(1)
