#!/usr/bin/env python3
"""Independent acceptance of the bounded continuation-class CI evidence.

No producer Python is imported or executed, no compiler is launched, and no
archive is extracted. Inputs must include the original GitHub artifact ZIP and
separately obtained official workflow-run/artifact metadata. The trusted local
Git object database supplies exact source bytes. The separately authored
mathematical review is bound to the compiled sources, not treated as a build.

Example:
  python3 review_evidence.py --repo REPO --artifact ARTIFACT.zip \
    --run-json RUN.json --artifact-json ARTIFACT.json --commit SHA \
    --base BASE --run-id ID --attempt 1 --review mathematical-review.md \
    --output independent-acceptance.json
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import zipfile

ACTION = "transverse-test-image--continuation-class-local-constancy"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-class-local-constancy-20261209-577a"
WORKFLOW = ".github/workflows/continuation-class-constancy-577a.yml"
EVIDENCE = "blueprint/evidence/continuation-class-constancy-577a/"
CONTRIBUTION = "ci/lean/contributions/continuation-class-constancy-20261209-577a.json"
OLD = "JainFirst.Unconditional.ContinuationNativeClassLocalConstancy."
NEW = "JainFirst.Unconditional.ContinuationClassLocalConstancy."
ORIGINS = [OLD + x for x in (
    "Radial", "Class", "RegularWitnessRegion", "RegularWitnessClass",
    "RegularWitnessReadback", "RegularWitnessMoving",
)] + [NEW + x for x in ("Topology", "Main", "Consumer")]
AUDIT = NEW + "Audit"
ROOTS = sorted(ORIGINS + [AUDIT])
COMPANIONS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
TOOLS = ("tools/lean/ci.py", "tools/lean/lean_gate.py",
         "tools/lean/continuation_class_constancy_577a_evidence.py", WORKFLOW)
BOOTSTRAP = "tools/lean/continuation_class_constancy_577a_bootstrap.py"
PORTABLE_FILES = ("run.json", "artifacts.json", "artifact.json", "checkpoint.json",
                  "download.log", "restore-command.json", "restore.log", "receipt.json")
BASELINE_RUN = 48169698680
BASELINE_SOURCE = "8dff0128950400292d98f16e584be93e058ac31e"
BASELINE_ARTIFACT = 16223281123
BASELINE_ZIP_SHA = "c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
BASELINE_ARCHIVE_SHA = "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
BASELINE_ABI = "46bc52e7df9951794fac271d46a5013a"
BASELINE_COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
UNCHANGED = dict(zip(ORIGINS[:6], (
    "65c2d78b8aa76afb70139b6ee78d032819546a4d3b322e2929594c0c186d99b1",
    "489d9b797a053a12aa5ef326ce329c12a6beac9f914d4801b82a997cb18e4f69",
    "469ba9b6a0140abf1b2895bc3fa9159378190de37c22a7eb2cbb679700bd9aba",
    "ea666fdaa3ee5e37f118dbbcc82e4d563fe502e4fedf4c302a276b5ebdbe11f2",
    "b33764cad59b44e1c1b505ea15cb4257fed7625490d2b6f32445120e3cea8c21",
    "d843d4e38202734dc2772924972568bc5ecb5770c9ef3b84238ace41394bf0a4",
)))
HEAD_GROUPS = (
    ("radial_mem_region", "exists_radial_native_homotopy"),
    ("signedSquareClass_eq_of_regional_native_readout",),
    ("exists_native_neighborhood_of_retained_regular_witness",),
    ("exists_native_signedClass_neighborhood_of_regularAt",),
    ("exists_native_polygonClass_neighborhood_of_regularAt",
     "exists_native_coefficientView_class_neighborhood_of_regularAt"),
    ("exists_retainedK_coefficientClass_neighborhood_of_regularAt",),
    ("nativeTopology", "NativeClassLocallyConstant",
     "nativeClassLocallyConstant_of_neighborhoods", "locallyConstant_of_continuous_native_readout",
     "nativeClassLocallyConstant_restrict", "nativeClassLocallyConstant_indexOne",
     "fixedPair_polygonClass_locallyConstant"),
    ("PaperClassLocallyConstant", "paperClassLocallyConstant_of_same_regularMember",
     "same_selected_parameter_has_localConstant_classes"),
    ("HasRetainedIndexOneWitness", "original_fixedPair_indexOne_fibre",
     "exists_original_regular_parameter_with_class_constancy",
     "original_selected_moving_indexOne_fibre", "original_selected_moving_full_readback"),
)
DEFINITIONS = {"nativeTopology", "NativeClassLocallyConstant",
               "PaperClassLocallyConstant", "HasRetainedIndexOneWitness"}
HEADS = {((OLD if i < 6 else NEW + ("Consumer." if i == 8 else "")) + name):
         {"module": module, "kind": "definition" if name in DEFINITIONS else "theorem"}
         for i, (module, names) in enumerate(zip(ORIGINS, HEAD_GROUPS)) for name in names}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def js(data):
    return json.loads(data, object_pairs_hook=no_duplicate_keys)


def read_json(path):
    return js(path.read_bytes())


def module_path(module):
    return module.replace(".", "/") + ".lean"


def safe_path(name, absolute=False):
    p = PurePosixPath(name)
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name
            and p.is_absolute() == absolute and str(p) == name and ".." not in p.parts,
            f"Unsafe or noncanonical path: {name!r}")
    return p


def hash_string(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def frozen(repo, commit, path):
    return git(repo, "show", f"{commit}:{path}")


def official_metadata(args):
    run, artifact = read_json(args.run_json), read_json(args.artifact_json)
    expected_name = f"continuation-class-constancy-577a-{args.run_id}-{args.attempt}"
    if "artifacts" in artifact:
        matches = [a for a in artifact["artifacts"] if a.get("name") == expected_name]
        require(len(matches) == 1, "Official artifact list does not identify exactly one packet")
        artifact = matches[0]
    require(run["id"] == args.run_id and run["run_attempt"] == args.attempt,
            "Official run/attempt differs from the independently supplied identity")
    require(run["head_sha"] == args.commit and run["head_branch"] == BRANCH
            and run["repository"]["full_name"] == REPOSITORY
            and run["event"] == "push" and run["path"].split("@", 1)[0] == WORKFLOW,
            "Official run does not identify this exact source/branch/workflow/repository")
    require(run["status"] == "completed" and run["conclusion"] == "success",
            "Official workflow run has not completed successfully")
    require(artifact["name"] == expected_name and artifact.get("expired") is False
            and artifact["workflow_run"]["id"] == args.run_id
            and artifact["workflow_run"]["head_sha"] == args.commit
            and artifact["workflow_run"]["head_branch"] == BRANCH,
            "Official artifact provenance does not match the requested run/source")
    require(artifact["size_in_bytes"] == args.artifact.stat().st_size,
            "Downloaded artifact size differs from official metadata")
    require(hash_string(artifact.get("digest", "").removeprefix("sha256:"))
            and artifact["digest"] == "sha256:" + sha(args.artifact.read_bytes()),
            "Official artifact SHA-256 is missing or does not match the original ZIP")
    return run, artifact


def packet(args):
    require(args.artifact.stat().st_size <= 132 * 1024**2, "Artifact ZIP exceeds bounded size")
    with zipfile.ZipFile(args.artifact) as z:
        infos = z.infolist()
        require(len(infos) == 3 and {i.filename for i in infos} ==
                {"evidence.tar.gz", "evidence.sha256", "manifest.json"},
                "Outer ZIP must contain exactly the three original evidence files")
        for i in infos:
            safe_path(i.filename)
            mode = i.external_attr >> 16
            require(not i.is_dir() and not (i.flag_bits & 1)
                    and stat.S_IFMT(mode) in (0, stat.S_IFREG), "Nonregular/encrypted ZIP entry")
        require(sum(i.file_size for i in infos) <= 132 * 1024**2, "Oversize expanded ZIP")
        compressed, sidecar, outer_manifest = (z.read(n) for n in
            ("evidence.tar.gz", "evidence.sha256", "manifest.json"))
    require(len(compressed) <= 128 * 1024**2, "Inner archive exceeds transfer budget")
    require(sidecar.decode().strip() == sha(compressed) + "  evidence.tar.gz",
            "Archive checksum sidecar does not match complete compressed bytes")
    contents, observed, total = {}, {}, 0
    with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as tar:
        for member in tar:
            safe_path(member.name)
            require(member.isfile() and member.name not in observed, "Duplicate/nonregular tar member")
            require(member.size >= 0, "Negative member size")
            total += member.size
            require(total <= 2049 * 1024**2 and len(observed) < 200, "Tar exceeds bounded inventory")
            stream = tar.extractfile(member)
            require(stream is not None, "Missing tar member data")
            h, size, chunks = hashlib.sha256(), 0, []
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                h.update(block)
                size += len(block)
                if not member.name.startswith("run/strict/"):
                    chunks.append(block)
            require(size == member.size, "Truncated tar member")
            observed[member.name] = {"sha256": h.hexdigest(), "bytes": size}
            if chunks or size == 0:
                contents[member.name] = b"".join(chunks)
        # Tar iteration stops at its first end marker. Do not silently accept a
        # second hidden archive or payload after that marker.
        tail = tar.fileobj.read(10241)
        require(len(tail) <= 10240 and not any(tail) and tar.fileobj.read(1) == b"",
                "Unexpected payload after the tar end marker")
    require(contents.get("manifest.json") == outer_manifest, "Inner and outer manifests differ")
    manifest = js(outer_manifest)
    observed.pop("manifest.json")
    require(observed == manifest["files"], "Manifest is not the complete exact tar inventory")
    require(manifest["uncompressed_bytes"] == sum(v["bytes"] for v in observed.values())
            <= 2048 * 1024**2, "Incorrect uncompressed byte total")
    expected_sources = {"source/" + module_path(m) for m in ROOTS} | {
        "source/" + p for p in (*CONFIGS, *TOOLS, CONTRIBUTION)}
    has_bootstrap = subprocess.run(["git", "cat-file", "-e", f"{args.commit}:{BOOTSTRAP}"],
        cwd=args.repo, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
    require(has_bootstrap == ("portable_restore" in manifest),
            "Portable-evidence variant does not match the independently fixed Git source")
    if has_bootstrap:
        expected_sources.add("source/" + BOOTSTRAP)
        require(type(manifest["portable_restore"].get("used")) is bool,
                "Portable restore must state whether it was used")
    expected_outputs = {"run/strict/" + m.replace(".", "/") + ext
                        for m in ROOTS for ext in COMPANIONS}
    expected_run = {"run/" + x for x in
                    ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")}
    expected_run |= {"run/logs/" + x for x in
                     ("incremental.log", "fresh-driver.log", *(m + ".log" for m in ROOTS))}
    if manifest.get("portable_restore", {}).get("used"):
        expected_run |= {"portable-bootstrap/" + p for p in PORTABLE_FILES}
    require(set(observed) == expected_sources | expected_outputs | expected_run,
            "Packet has missing or extra source, receipt, log, or owned-output files")
    return manifest, contents, observed, sha(compressed)


def review_sources(args, manifest, data, inventory):
    require(manifest["schema"] == "continuation-class-constancy-scoped-evidence-577a/v1"
            and manifest["action"] == ACTION and manifest["owned_roots"] == ROOTS
            and manifest["audit_roots"] == [AUDIT] and manifest["source_commit"] == args.commit,
            "Wrong evidence schema, action, root scope or frozen source")
    producer = manifest["producer"]
    expected = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(args.run_id),
                "GITHUB_RUN_ATTEMPT": str(args.attempt), "GITHUB_SHA": args.commit,
                "GITHUB_WORKFLOW_SHA": args.commit, "GITHUB_EVENT_NAME": "push",
                "GITHUB_REF": "refs/heads/" + BRANCH, "CHECKED_BASE_SHA": args.base}
    require(all(producer.get(k) == v for k, v in expected.items()), "Producer provenance mismatch")
    for name in inventory:
        if name.startswith("source/"):
            require(data[name] == frozen(args.repo, args.commit, name[7:]),
                    f"Transported source is not exact Git source: {name}")
    git(args.repo, "merge-base", "--is-ancestor", args.base, args.commit)
    spec = js(data["source/" + CONTRIBUTION])
    require(spec == {"action": ACTION, "roots": ORIGINS, "audits": [AUDIT]},
            "Frozen contribution manifest differs from reviewed exact scope")
    for module, expected_hash in UNCHANGED.items():
        p = module_path(module)
        require(inventory["source/" + p]["sha256"] == expected_hash
                == sha(frozen(args.repo, args.base, p)), "Previously tracked source was modified: " + p)
    original = js(frozen(args.repo, args.commit, EVIDENCE + "original-action.json"))
    baseline = js(frozen(args.repo, args.base, "blueprint/milestones.json"))["nodes"]
    current = js(frozen(args.repo, args.commit, "blueprint/milestones.json"))["nodes"]
    base_rows, current_rows = ([n for n in nodes if n.get("id") == ACTION]
                              for nodes in (baseline, current))
    require(len(base_rows) == len(current_rows) == 1 and original == base_rows[0],
            "Original action snapshot does not match the independently fixed baseline")
    require(all(current_rows[0][k] == original[k] for k in ("id", "statement", "assumptions")),
            "Original action statement or assumptions were changed")
    public = js(frozen(args.repo, args.commit, EVIDENCE + "public-heads.json"))
    require(len(public) == 23 and {r["name"]: {k: r[k] for k in ("module", "kind")}
            for r in public} == HEADS, "Public-head inventory differs from independent expected inventory")
    review_bytes = args.review.read_bytes()
    review = review_bytes.decode()
    reviewed = dict(re.findall(r"\| `([^`]+\.lean)` \| `([0-9a-f]{64})` \|", review))
    require(reviewed == {module_path(m): inventory["source/" + module_path(m)]["sha256"]
                         for m in ORIGINS}, "Independent mathematical review does not bind all nine sources")
    require(original["statement"] in review and original["assumptions"] in review
            and "PASS for the original mathematical contract" in review
            and inventory["source/" + module_path(AUDIT)]["sha256"] in review,
            "Missing full original-contract review or exact audit-source fingerprint")
    return {"review_sha256": sha(review_bytes), "review_path": str(args.review.resolve()),
            "original_action_sha256": sha(frozen(args.repo, args.commit, EVIDENCE + "original-action.json")),
            "source_sha256": reviewed}


def receipts(args, manifest, data, inventory):
    plan, summary, inherited, strict = (js(data["run/" + p]) for p in
        ("plan.json", "summary.json", "strict-inherited.json", "strict-results.json"))
    identity = manifest["identity"]
    source_hashes = {m: inventory["source/" + module_path(m)]["sha256"] for m in ROOTS}
    require(plan["schema"] == summary["schema"] == identity["schema"] == "jain-lean-checkpoint-v1"
            and plan["source_commit"] == args.commit and plan["roots"] == ROOTS
            and plan["audits"] == [AUDIT] and plan["action"] == ACTION
            and plan["base"] == plan["comparison_base"] == args.base
            and plan["whole_project"] is False and plan["source_sha256"] == source_hashes,
            "Incorrect plan identity/scope/source hashes")
    changed = git(args.repo, "diff", "--no-renames", "--name-only", args.base, args.commit, "--").decode().splitlines()
    require(plan["changed_paths"] == changed, "Planned changed paths differ from exact source commit")
    require(summary["plan"] == plan and summary["identity"] == identity and summary["exit_code"] == 0
            and summary["status"] == manifest["build_status"] == "strict-roots-passed-review-required",
            "Build summary is inconsistent or unsuccessful")
    require(identity["platform"] == "Linux" and identity["architecture"] == "x86_64"
            and hash_string(identity["compiler_sha256"])
            and "version 4.36.0" in identity["compiler_version"]
            and data["source/lean-toolchain"].decode().strip() == "leanprover/lean4:v4.36.0"
            and identity["configuration"] == {p: inventory["source/" + p]["sha256"] for p in CONFIGS},
            "Compiler/toolchain/configuration identity mismatch")
    abi = sha(json.dumps(identity, sort_keys=True).encode())[:32]
    cache = manifest["cache_provenance"]
    require(cache["abi_key"] == abi and cache["planned_actions_cache_key"] ==
            f"lean-v1-{abi}-{args.commit}-{args.attempt}-constancy577a"
            and (not cache["restored_actions_cache_key"] or
                 cache["restored_actions_cache_key"].startswith(f"lean-v1-{abi}-")),
            "Incompatible or incorrectly identified dependency-cache restore")
    require(manifest["strict_results_present"] is True and manifest["borrowed_inventory_present"] is True
            and manifest["borrowed_dependency_files_included"] is False
            and cache["portable_checkpoint_included"] is False
            and inherited["owned_roots"] == ROOTS and inherited["inputs_stable"] is True
            and strict["audits"] == [AUDIT], "Missing/stale inherited-input or strict-root inventory")
    records = strict["records"]
    require(len(records) == 10 and {r["module"] for r in records} == set(ROOTS),
            "Missing/duplicated fresh compiler receipts")
    by_module, remote_repo, remote_run, compiler, owned_reuse = {}, None, None, None, []
    driver = data["run/logs/fresh-driver.log"].decode()
    for r in records:
        m = r["module"]
        require(r["status"] == "passed" and r["exit_code"] == 0 and r["inputs_stable"] is True
                and r["source_sha256"] == source_hashes[m]
                and r["compiler_sha256"] == identity["compiler_sha256"], "Invalid fresh receipt: " + m)
        cmd, invoked = r["compiler_command"], r["command"]
        require(len(cmd) == len(invoked) == 9 and cmd[1:4] ==
                ["-DwarningAsError=true", "-j1", "-M10000"] and cmd[4] == "-o" and cmd[6] == "-i"
                and invoked[1:] == cmd[1:], "Compiler command has unexpected flags: " + m)
        relative, stem = module_path(m), "strict/" + m.replace(".", "/")
        require(cmd[8].endswith("/" + relative) and cmd[5].endswith("/" + stem + ".olean"),
                "Compiler source/output path does not identify exact owned root")
        rr, rn = cmd[8][:-len(relative)].rstrip("/"), cmd[5][:-len(stem + ".olean")].rstrip("/")
        safe_path(rr, absolute=True)
        safe_path(rn, absolute=True)
        if remote_repo is None:
            remote_repo, remote_run, compiler = rr, rn, cmd[0]
        require((rr, rn, cmd[0]) == (remote_repo, remote_run, compiler)
                and re.fullmatch(re.escape(rr) + r"/\.lean-ci/runs/[0-9]+", rn)
                and cmd[7] == rn + "/" + stem + ".ilean"
                and invoked[0] == rr + "/.lean-ci/toolchains/" + abi + "/bin/lean"
                and compiler.endswith("/leanprover--lean4---v4.36.0/bin/lean"),
                "Inconsistent compiler/gate/fresh output namespace")
        require(driver.count("+ " + " ".join(invoked) + "\n") == 1,
                "Fresh-driver log omits or duplicates exact compiler invocation")
        logfile = data["run/logs/" + m + ".log"]
        require(sha(logfile) == r["log_sha256"] and logfile.decode() in driver,
                "Missing, changed or disconnected complete compiler log: " + m)
        require(not re.search(r"(?m)(?:^|\s)(?:error|warning):", logfile.decode()),
                "Fresh compiler log contains a diagnostic: " + m)
        outputs = {stem + ext: inventory["run/" + stem + ext]["sha256"] for ext in COMPANIONS}
        require(r["outputs_sha256"] == outputs and all(inventory["run/" + p]["bytes"] > 0 for p in outputs),
                "Owned output companion inventory/hash mismatch: " + m)
        inputs = r["imports_sha256"]
        require(inputs and all(hash_string(h) for h in inputs.values()), "Empty or invalid import hashes")
        for p in inputs:
            safe_path(p, absolute=True)
        direct = set(re.findall(r"(?m)^(?:public )?import (?:all )?([A-Za-z0-9_.]+)\s*$",
                                data["source/" + relative].decode())) & set(ROOTS)
        seen_owned = set()
        for imported in ROOTS:
            fresh_stem = rn + "/strict/" + imported.replace(".", "/")
            used = {p: h for p, h in inputs.items() if p.startswith(fresh_stem + ".")}
            if used:
                require(imported in by_module, "Owned import was used before its fresh successful receipt")
                want = {rn + "/" + p: h for p, h in by_module[imported]["outputs_sha256"].items()}
                require(used == want, "Owned import did not reuse all six exact fresh output companions")
                seen_owned.add(imported)
                owned_reuse.append({"consumer": m, "import": imported, "companions": 6})
            require(not any(p.endswith("/" + imported.replace(".", "/") + ext)
                            and p != fresh_stem + ext for p in inputs for ext in COMPANIONS),
                    "Owned import escaped into cached or alternate namespace")
        require(direct <= seen_owned, "A direct owned import is absent from actual compiler input hashes")
        require(summary["started_unix"] <= r["started_unix"] <= summary["finished_unix"]
                and r["elapsed_seconds"] >= 0
                and r["started_unix"] + r["elapsed_seconds"] <= summary["finished_unix"] + 0.01,
                "Receipt timestamps lie outside the actual build")
        for imported in seen_owned:
            prior = by_module[imported]
            require(prior["started_unix"] + prior["elapsed_seconds"] <= r["started_unix"] + 0.01,
                    "Owned compiler reuse is not ordered after the imported fresh check")
        by_module[m] = r
    borrowed = inherited["borrowed"]
    require(borrowed, "Expected nonempty inherited dependency inventory")
    for path, entry in borrowed.items():
        safe_path(path, absolute=True)
        require(path.startswith(remote_run + "/strict/") and hash_string(entry["sha256"]),
                "Malformed inherited dependency")
        relative = path.removeprefix(remote_run + "/strict/")
        require(entry["source"] == remote_repo + "/.lake/build/lib/lean/" + relative,
                "Inherited dependency does not identify its original cached source")
        require(not any(relative.startswith(m.replace(".", "/") + ".") for m in ROOTS),
                "Owned root was inherited from cache")
    for r in records:
        for path, digest in r["imports_sha256"].items():
            if path.startswith(remote_run + "/strict/") and path not in {
                    remote_run + "/" + p for v in by_module.values() for p in v["outputs_sha256"]}:
                require(path in borrowed and borrowed[path]["sha256"] == digest,
                        "Actual borrowed input disagrees with complete inherited inventory")
    return {"fresh_roots": len(records), "fresh_output_companions": 10 * len(COMPANIONS),
            "remote_repository_path": remote_repo,
            "compiler_sha256": identity["compiler_sha256"], "compiler_version": identity["compiler_version"],
            "owned_import_reuses": owned_reuse, "borrowed_inventory_entries": len(borrowed),
            "actual_import_hash_entries": sum(len(r["imports_sha256"]) for r in records), "abi_key": abi}


def portable_restore(args, manifest, data, compiler):
    """Verify cache provenance without pretending to rehash its absent 3.6GB payload."""
    if "portable_restore" not in manifest:
        return {"used": False, "reason": "original-source-without-portable-bootstrap"}
    block = manifest["portable_restore"]
    cache_key = manifest["cache_provenance"]["restored_actions_cache_key"]
    if block["used"] is False:
        require(cache_key and block == {"used": False, "reason": "matched-actions-cache",
                "actions_cache_matched_key": cache_key, "cache_binary_files_included": False},
                "Unused portable bootstrap does not have a real matched compatible Actions cache")
        return block
    require(not cache_key and args.baseline_run_json and args.baseline_artifact_json,
            "Portable restore requires a cache miss and separately obtained official baseline metadata")
    prefix = "portable-bootstrap/"
    run, listing, artifact, marker, command, receipt = (js(data[prefix + p]) for p in
        ("run.json", "artifacts.json", "artifact.json", "checkpoint.json", "restore-command.json", "receipt.json"))
    authority_run, authority_artifact = read_json(args.baseline_run_json), read_json(args.baseline_artifact_json)
    expected_run = {"id": BASELINE_RUN, "run_attempt": 1, "head_sha": BASELINE_SOURCE,
                    "head_branch": "main", "event": "push", "path": ".github/workflows/lean-ci.yml",
                    "status": "completed", "conclusion": "success"}
    for candidate in (run, authority_run):
        require(all(candidate.get(k) == v for k, v in expected_run.items())
                and all(candidate.get(k, {}).get("full_name") == REPOSITORY
                        for k in ("repository", "head_repository")),
                "Portable checkpoint run disagrees with independently pinned official authority")
    expected_artifact = {"id": BASELINE_ARTIFACT, "name": "lean-checkpoint-1", "expired": False,
                         "size_in_bytes": 3599096777, "digest": "sha256:" + BASELINE_ZIP_SHA}
    expected_producer = {"id": BASELINE_RUN, "head_sha": BASELINE_SOURCE, "head_branch": "main",
                         "repository_id": 1477884363, "head_repository_id": 1477884363}
    for candidate in (artifact, authority_artifact):
        require(all(candidate.get(k) == v for k, v in expected_artifact.items())
                and all(candidate.get("workflow_run", {}).get(k) == v for k, v in expected_producer.items()),
                "Portable checkpoint artifact disagrees with independently pinned official authority")
    matches = [a for a in listing["artifacts"] if a.get("name") == "lean-checkpoint-1"]
    require(listing["total_count"] == len(listing["artifacts"]) and matches == [artifact],
            "Baseline artifact listing is incomplete, ambiguous or inconsistent")
    identity = manifest["identity"]
    expected_marker_producer = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(BASELINE_RUN),
        "GITHUB_RUN_ATTEMPT": "1", "GITHUB_WORKFLOW_SHA": BASELINE_SOURCE,
        "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": BASELINE_SOURCE}
    require(compiler["abi_key"] == BASELINE_ABI and identity["compiler_sha256"] == BASELINE_COMPILER
            and marker["schema"] == "jain-lean-checkpoint-v1" and marker["identity"] == identity
            and marker["source_commit"] == BASELINE_SOURCE and marker["producer"] == expected_marker_producer
            and marker["acceptance"] == "cache-and-progress-only"
            and len(data[prefix + "checkpoint.json"]) <= 64 * 1024**2,
            "Original checkpoint marker is not the fixed source/producer/compatible ABI")
    inventory = marker["files_sha256"]
    require(len(inventory) == 101476 and all(hash_string(h) for h in inventory.values()),
            "Original checkpoint inventory differs from the fixed producer's record")
    for path in inventory:
        parts = safe_path(path).parts
        require(path.startswith("cache/" + BASELINE_ABI + "/") or
                (len(parts) >= 3 and parts[0] == "runs" and parts[1].isdigit()),
                "Original checkpoint marker contains an unsafe or incompatible inventory path")
    checkpoint_hash = sha(data[prefix + "checkpoint.json"])
    expected_receipt = {"schema": "continuation-class-constancy-portable-restore-577a/v1",
        "status": "restored", "repository": REPOSITORY, "run_id": BASELINE_RUN, "run_attempt": 1,
        "source_commit": BASELINE_SOURCE, "workflow_path": ".github/workflows/lean-ci.yml",
        "artifact_id": BASELINE_ARTIFACT, "artifact_name": "lean-checkpoint-1",
        "artifact_digest": "sha256:" + BASELINE_ZIP_SHA, "artifact_bytes": 3599096777,
        "archive_sha256": BASELINE_ARCHIVE_SHA, "archive_bytes": 3599096419, "checkpoint_files": 101476,
        "checkpoint_sha256": checkpoint_hash, "identity": identity, "abi_key": BASELINE_ABI,
        "actions_cache_matched_key": "", "consumer_source_commit": args.commit,
        "restore_exit_code": 0, "restore_log_sha256": sha(data[prefix + "restore.log"]),
        "restore_command_sha256": sha(data[prefix + "restore-command.json"]),
        "download_exit_code": 0, "download_log_sha256": sha(data[prefix + "download.log"]),
        "acceptance": "dependency-cache-only-all-owned-roots-still-require-fresh-checks"}
    require(all(receipt.get(k) == v for k, v in expected_receipt.items()),
            "Portable restore receipt does not bind actual source/commands/logs/marker")
    argv, repo = command["argv"], compiler["remote_repository_path"]
    require(len(argv) == 10 and argv[1:7] ==
            [repo + "/tools/lean/ci.py", "--repo", repo, "--state", repo + "/.lean-ci", "restore"]
            and argv[8:] == ["--sha256", BASELINE_ARCHIVE_SHA] and command["cwd"] == repo
            and command["exit_code"] == 0 and command["log_sha256"] == expected_receipt["restore_log_sha256"],
            "Portable cache was not restored by the unchanged common checker at the fixed checksum")
    executable, archive = safe_path(argv[0], absolute=True), safe_path(argv[7], absolute=True)
    require(re.fullmatch(r"python(?:3(?:\.\d+)?)?", executable.name)
            and archive.name == "checkpoint.tar.gz" and str(archive.parent.parent) == repo + "/.lean-ci"
            and archive.parent.name.startswith("portable-download-577a-")
            and receipt["download_argv"] == ["gh", "run", "download", str(BASELINE_RUN), "--repo", REPOSITORY,
                "--name", "lean-checkpoint-1", "--dir", str(archive.parent)],
            "Portable restore/download paths or actual download command are inconsistent")
    require(data[prefix + "restore.log"].decode().strip() ==
            "Restored 101476 cache/progress files; proof acceptance remains separate.",
            "Portable restore log does not report the complete successful common-checker restore")
    expected_block = {"used": True, "provenance_prefix": prefix, "receipt_file": prefix + "receipt.json",
        "receipt_sha256": sha(data[prefix + "receipt.json"]), "producer_repository": REPOSITORY,
        "producer_run_id": BASELINE_RUN, "producer_run_attempt": 1, "producer_source_commit": BASELINE_SOURCE,
        "producer_workflow_path": ".github/workflows/lean-ci.yml", "artifact_id": BASELINE_ARTIFACT,
        "artifact_name": "lean-checkpoint-1", "archive_sha256": BASELINE_ARCHIVE_SHA,
        "checkpoint_sha256": checkpoint_hash, "abi_key": BASELINE_ABI, "restore_exit_code": 0,
        "cache_binary_files_included": False}
    require(block == expected_block, "Portable manifest block disagrees with independently checked provenance")
    return {**expected_block, "official_run_metadata_sha256": sha(args.baseline_run_json.read_bytes()),
            "official_artifact_metadata_sha256": sha(args.baseline_artifact_json.read_bytes()),
            "original_checkpoint_inventory_entries": len(inventory),
            "payload_authentication": "Exact inner archive digest/size checked by the reviewed hosted helper; "
                "unchanged ci.py restore checked full archive inventory and ABI. The omitted payload "
                "was not locally rehashed by this small-packet reviewer."}


def closed_expression(raw):
    """Validate the complete Lean Expr repr without a token list or syntax tree.

    Lean 4.36 List.repr prints each comma-delimited universe at precedence zero:
    a list element may therefore be a bare constructor application. Typed frames
    retain those delimiters and every constructor argument. The global ban on
    free/metavariable tokens also applies inside balanced opaque metadata.
    """
    token_re = re.compile(r'\s+|"(?:\\.|[^"\\])*"|[()\[\]{},]|`(?:«[^»]*»|[^\s()\[\]{},«])+|[^\s()\[\]{},]+')
    token_limit, byte_limit, frame_limit = 64_000_000, 256 * 1024**2, 100_000
    digest, raw_bytes = hashlib.sha256(), 0
    for offset in range(0, len(raw), 1024**2):
        block = raw[offset:offset + 1024**2].encode()
        raw_bytes += len(block)
        require(raw_bytes <= byte_limit, "Excessive complete raw type bytes")
        digest.update(block)

    position, token_count = 0, 0
    forbidden = {"Lean.Expr.mvar", "Lean.Expr.fvar", "Lean.Level.mvar"}

    def lex():
        nonlocal position, token_count
        for match in token_re.finditer(raw):
            if match.start() != position:
                raise ValueError("Unparseable raw type expression")
            position = match.end()
            value = match.group()
            if value.isspace():
                continue
            token_count += 1
            if token_count >= token_limit:
                raise ValueError("Excessive complete raw type tokens")
            if value in forbidden:
                raise ValueError("Metavariable/free variable in exported type")
            yield value
        require(position == len(raw), "Unparseable raw type expression")

    tokens = iter(lex())
    lookahead = next(tokens, None)

    def take():
        nonlocal lookahead
        require(lookahead is not None, "Truncated raw expression")
        value = lookahead
        lookahead = next(tokens, None)
        return value

    def expect(value):
        require(take() == value, "Malformed raw expression delimiter: " + value)

    def opened():
        count = 0
        while lookahead == "(":
            take()
            count += 1
            require(count <= frame_limit, "Excessive representation nesting")
        return count

    pairs = {"(": ")", "[": "]", "{": "}"}
    binder_kinds = {"Lean.BinderInfo.default", "Lean.BinderInfo.implicit",
                   "Lean.BinderInfo.strictImplicit", "Lean.BinderInfo.instImplicit"}
    expr_kinds = {"bvar", "sort", "const", "app", "lam", "forallE",
                  "letE", "lit", "mdata", "proj"}
    level_kinds = {"Lean.Level.succ", "Lean.Level.max", "Lean.Level.imax", "Lean.Level.param"}
    # Each frame describes the next required part, in reverse execution order.
    # Context is an Expr binder depth, a Level bare-application flag, or a delimiter.
    frames = [("expr", (0, True))]
    nodes, maximum, maximum_frames = 0, 0, 1
    while frames:
        require(len(frames) <= frame_limit, "Excessive pending syntax frames")
        maximum_frames = max(maximum_frames, len(frames))
        task, context = frames.pop()
        if task == "close":
            for _ in range(context):
                expect(")")
        elif task in ("natural", "bvar"):
            value = take()
            require(value.isdigit(), "Malformed natural-number argument")
            if task == "bvar":
                require(int(value) < context, "Loose de Bruijn variable in exported type")
        elif task == "string":
            value = take()
            require(re.fullmatch(r'"(?:\\.|[^"\\])*"', value) is not None,
                    "Malformed string argument")
        elif task == "binder":
            wrappers = opened()
            require(take() in binder_kinds, "Malformed binder metadata")
            if wrappers:
                frames.append(("close", wrappers))
        elif task == "boolean":
            require(take() in ("true", "false"), "Malformed let-expression metadata")
        elif task == "name":
            wrappers = opened()
            value = take()
            if wrappers:
                frames.append(("close", wrappers))
            if value == "Lean.Name.anonymous":
                pass
            elif value.startswith("`"):
                require(len(value) > 1 and value.count("«") == value.count("»"),
                        "Invalid Lean name in raw type")
            else:
                require(wrappers > 0 and value in ("Lean.Name.mkStr", "Lean.Name.mkNum"),
                        "Malformed Lean name")
                frames.extend([("natural" if value.endswith(".mkNum") else "string", None),
                               ("name", None)])
        elif task == "level":
            wrappers = opened()
            value = take()
            if wrappers:
                frames.append(("close", wrappers))
            if value != "Lean.Level.zero":
                require((context or wrappers > 0) and value in level_kinds,
                        "Malformed/open universe level")
                if value == "Lean.Level.param":
                    frames.append(("name", None))
                else:
                    frames.append(("level", False))
                    if value in ("Lean.Level.max", "Lean.Level.imax"):
                        frames.append(("level", False))
        elif task == "levels":
            expect("[")
            if lookahead == "]":
                take()
            else:
                frames.extend([("levels_rest", None), ("level", True)])
        elif task == "levels_rest":
            if lookahead == ",":
                take()
                frames.extend([("levels_rest", None), ("level", True)])
            else:
                expect("]")
        elif task == "literal":
            wrappers = opened()
            require(wrappers > 0, "Malformed literal constructor")
            value = take()
            require(value in ("Lean.Literal.natVal", "Lean.Literal.strVal"),
                    "Malformed literal constructor")
            frames.extend([("close", wrappers),
                           ("natural" if value.endswith(".natVal") else "string", None)])
        elif task == "metadata":
            # Metadata is not an Expr child; preserve its complete balanced text.
            # take()/lex() still visits and checks every token inside it.
            value = take()
            if value in pairs:
                pending = [pairs[value]]
                while pending:
                    value = take()
                    if value in pairs:
                        pending.append(pairs[value])
                        require(len(pending) + len(frames) <= frame_limit,
                                "Excessive metadata nesting")
                    elif value in (")", "]", "}"):
                        require(value == pending.pop(), "Unbalanced metadata representation")
            else:
                require(value not in (")", "]", "}", ","), "Malformed metadata argument")
        elif task == "expr":
            depth, bare = context
            wrappers = opened()
            require(bare or wrappers > 0, "Expected a grouped Expr argument")
            value = take()
            require(value.startswith("Lean.Expr."), "Expected a complete Lean.Expr constructor")
            kind = value.removeprefix("Lean.Expr.")
            require(kind in expr_kinds, "Unknown/open/malformed Expr: " + kind)
            nodes += 1
            maximum = max(maximum, depth)
            if wrappers:
                frames.append(("close", wrappers))
            child = ("expr", (depth, False))
            body = ("expr", (depth + 1, False))
            if kind == "bvar":
                frames.append(("bvar", depth))
            elif kind == "sort":
                frames.append(("level", False))
            elif kind == "const":
                frames.extend([("levels", None), ("name", None)])
            elif kind == "app":
                frames.extend([child, child])
            elif kind in ("lam", "forallE"):
                frames.extend([("binder", None), body, child, ("name", None)])
            elif kind == "letE":
                frames.extend([("boolean", None), body, child, child, ("name", None)])
            elif kind == "lit":
                frames.append(("literal", None))
            elif kind == "mdata":
                frames.extend([child, ("metadata", None)])
            elif kind == "proj":
                frames.extend([child, ("natural", None), ("name", None)])
        else:
            raise ValueError("Unknown internal syntax-validation frame")
    require(lookahead is None, "Trailing data after complete raw type expression")
    return {"nodes": nodes, "maximum_binder_depth": maximum, "sha256": digest.hexdigest(),
            "tokens": token_count, "raw_bytes": raw_bytes, "maximum_pending_frames": maximum_frames}

def audit_rows(data):
    rows = {kind: [] for kind in ("PUBLIC", "AXIOMS", "ORIGIN", "TOTAL")}
    for line in data["run/logs/" + AUDIT + ".log"].decode().splitlines():
        match = re.search(r"CONTINUATION_CLASS_CONSTANCY_(PUBLIC|AXIOMS|ORIGIN|TOTAL) (\{.*\})\s*$", line)
        if match:
            rows[match[1]].append(js(match[2]))
        elif "CONTINUATION_CLASS_CONSTANCY_" in line:
            raise ValueError("Truncated or unrecognized structured audit record")
    require(len(rows["PUBLIC"]) == 23 and len(rows["ORIGIN"]) == 9 and len(rows["TOTAL"]) == 1,
            "Incomplete/duplicate audit record categories")
    declarations = {r["name"]: r for r in rows["AXIOMS"]}
    public = {r["name"]: r for r in rows["PUBLIC"]}
    origins = {r["module"]: r for r in rows["ORIGIN"]}
    require(len(declarations) == len(rows["AXIOMS"]) and len(public) == 23
            and set(public) == set(HEADS) and set(origins) == set(ORIGINS),
            "Duplicate/incorrect actual-origin or public declaration inventory")
    for name, row in declarations.items():
        require(row["module"] in ORIGINS and row["kind"] in
                {"axiom", "definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
                and type(row["private"]) is type(row["exported"]) is type(row["required_public"]) is bool
                and row["required_public"] == (name in HEADS)
                and len(row["axioms"]) == len(set(row["axioms"])) and set(row["axioms"]) <= AXIOMS,
                "Invalid originating declaration or nonstandard recursive axiom: " + name)
    type_reports = {}
    for name, expected in HEADS.items():
        p, d = public[name], declarations.get(name)
        require(d is not None and all(p[k] == d[k] == expected[k] for k in ("module", "kind"))
                and d["private"] is False and d["exported"] is True
                and p["type_fingerprint"] == d["type_fingerprint"]
                and type(p["type_fingerprint"]) is int and p["type_fingerprint"] >= 0
                and p["type"].strip() and p["raw_type"].strip()
                and len(p["level_parameters"]) == len(set(p["level_parameters"])),
                "Public kind, visibility, origin or full type mismatch: " + name)
        type_reports[name] = {"module": p["module"], "kind": p["kind"],
                              "printed_type_sha256": sha(p["type"].encode()),
                              "closed_raw_type": closed_expression(p["raw_type"])}

    def counts(selected):
        required = [r for r in selected if r["required_public"]]
        kinds = Counter(r["kind"] for r in required)
        return {"declarations": len(selected), "private": sum(r["private"] for r in selected),
                "exported": sum(r["exported"] for r in selected), "required_public": len(required),
                "required_theorems": kinds["theorem"], "required_definitions": kinds["definition"],
                "required_inductives": kinds["inductive"],
                "distinct_axioms": sorted(set().union(*(set(r["axioms"]) for r in selected)))}

    def summary_matches(reported, computed):
        # Lean's Name.quickLt ordering is not assumed to be Python string order.
        return (all(reported[k] == v for k, v in computed.items() if k != "distinct_axioms")
                and len(reported["distinct_axioms"]) == len(computed["distinct_axioms"])
                and set(reported["distinct_axioms"]) == set(computed["distinct_axioms"]))

    independently_counted = {}
    for module, row in origins.items():
        computed = counts([r for r in declarations.values() if r["module"] == module])
        require(computed["declarations"] > 0 and summary_matches(row, computed),
                "Origin summary does not match independently counted declaration rows")
        independently_counted[module] = computed
    total = counts(list(declarations.values()))
    reported = rows["TOTAL"][0]
    require(summary_matches(reported, total) and reported["modules"] == 9
            and set(reported["allowed_axioms"]) == AXIOMS and len(reported["allowed_axioms"]) == 3
            and set(total["distinct_axioms"]) == AXIOMS and total["required_public"] == 23
            and total["required_theorems"] == 19 and total["required_definitions"] == 4,
            "Total audit does not match independent counts and exact Std3/public scope")
    return {"origins": independently_counted, "totals": total, "public_types": type_reports}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("repo", "artifact", "run-json", "artifact-json", "review", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("commit", "base"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--baseline-run-json", type=Path)
    parser.add_argument("--baseline-artifact-json", type=Path)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--attempt", type=int, required=True)
    args = parser.parse_args()
    require(all(re.fullmatch(r"[0-9a-f]{40}", x) for x in (args.commit, args.base))
            and args.run_id > 0 and args.attempt > 0, "Invalid external source/run identity")
    sys.setrecursionlimit(20000)
    run, artifact = official_metadata(args)
    manifest, data, inventory, archive_sha = packet(args)
    review = review_sources(args, manifest, data, inventory)
    compiler = receipts(args, manifest, data, inventory)
    portable = portable_restore(args, manifest, data, compiler)
    audit = audit_rows(data)
    result = {
        "schema": "continuation-class-constancy-independent-acceptance-577a/v1", "status": "accepted",
        "source_commit": args.commit, "integration_base": args.base, "action": ACTION,
        "official_run": {"id": args.run_id, "attempt": args.attempt, "url": run["html_url"],
                         "metadata_sha256": sha(args.run_json.read_bytes())},
        "artifact": {"id": artifact["id"], "name": artifact["name"],
                     "zip_sha256": sha(args.artifact.read_bytes()), "archive_sha256": archive_sha,
                     "metadata_sha256": sha(args.artifact_json.read_bytes()),
                     "complete_inventory_files": len(inventory),
                     "uncompressed_bytes": manifest["uncompressed_bytes"]},
        "independent_checker_sha256": sha(Path(__file__).read_bytes()),
        "mathematical_review": review, "compiler_evidence": compiler,
        "portable_dependency_restore": portable, "exhaustive_audit": audit,
        "limits": ["GitHub execution and exact tracked CI/compiler installation remain trusted infrastructure.",
                   "No borrowed dependency binaries are transported or independently recompiled here.",
                   "The full original-contract review is a separate mathematical judgment bound by source hashes."]}
    require(not args.output.exists(), "Refusing to overwrite an existing independent acceptance report")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": "accepted", "source_commit": args.commit,
                      "run_id": args.run_id, "attempt": args.attempt,
                      "fresh_roots": 10, "origin_modules": 9,
                      **audit["totals"], "report": str(args.output.resolve())}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError,
            zipfile.BadZipFile, tarfile.TarError, RecursionError) as error:
        print(json.dumps({"status": "rejected", "reason": str(error)}), file=sys.stderr)
        sys.exit(1)
