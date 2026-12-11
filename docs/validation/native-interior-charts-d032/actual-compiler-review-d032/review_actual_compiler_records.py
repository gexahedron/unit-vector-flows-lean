#!/usr/bin/env python3
"""Independently inspect actual D032 hosted compiler records and physical outputs.

This program executes no Lean or transported producer code. Its inputs are the
exact authenticated provider packet, its captured authority JSON, and the pinned
checker's actual result. Borrowed binaries remain explicitly untransported.
"""
import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tarfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
RUN, ATTEMPT = 48373133683, 1
HEAD = "e0c40ba3bd9495f53750c074550e77c5d20307a0"
CHECKER = "854926a14f6b19f3de366e3bb27b51a4b60ab620ba6636eb9c6505d0d4579ca9"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SPEC = "ci/lean/contributions/native-interior-charts-d032.json"
ACTION = "ordinary-low-dimensional-compactification--boundary-interior-charts"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
MAX_ZIP, MAX_TAR, MAX_DATA, MAX_JSON = 136 << 20, 128 << 20, 384 << 20, 8 << 20


def must(condition, why):
    if not condition:
        raise ValueError(why)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        must(key not in result, "Repeated JSON key: " + key)
        result[key] = value
    return result


def bad_constant(value):
    raise ValueError("Nonfinite JSON: " + value)


def js(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_constant=bad_constant)


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def finite(value):
    return type(value) in (int, float) and math.isfinite(value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ("repo", "artifact", "run-json", "artifact-json", "checker-report", "output"):
        parser.add_argument("--" + flag, required=True, type=Path)
    args = parser.parse_args()
    must(not args.output.exists(), "Refusing an existing independent review")
    run_raw, art_raw = args.run_json.read_bytes(), args.artifact_json.read_bytes()
    run, artifact = js(run_raw), js(art_raw)
    checked_raw = args.checker_report.read_bytes()
    checked = js(checked_raw)
    must(checked["schema"] == "native-interior-scoped-evidence-verification-d032/v1"
         and checked["status"] == "evidence-verified-review-required"
         and checked["mathematical_acceptance"] is False
         and checked["independent_checker_sha256"] == CHECKER,
         "The exact pinned checker has not verified this packet")
    must(run["id"] == RUN and run["run_attempt"] == ATTEMPT
         and run["head_sha"] == HEAD and run["event"] == "pull_request"
         and run["path"] == ".github/workflows/native-interior-scoped-check-d032.yml"
         and run["status"] == "completed" and run["conclusion"] == "success"
         and run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPO,
         "Provider run is not the fixed successful PR execution")
    must(artifact["name"] == f"native-interior-scoped-check-d032-{RUN}-{ATTEMPT}"
         and artifact["expired"] is False and artifact["workflow_run"]["id"] == RUN
         and artifact["workflow_run"]["head_sha"] == HEAD,
         "Artifact belongs to another execution")
    zip_sha = file_sha(args.artifact)
    must(0 < args.artifact.stat().st_size == artifact["size_in_bytes"] <= MAX_ZIP
         and artifact["digest"] == "sha256:" + zip_sha,
         "Physical original ZIP differs from provider authority")
    must(checked["official_run"] == {"id": RUN, "attempt": ATTEMPT, "metadata_sha256": sha(run_raw)}
         and checked["artifact"]["id"] == artifact["id"]
         and checked["artifact"]["metadata_sha256"] == sha(art_raw)
         and checked["artifact"]["zip_sha256"] == zip_sha,
         "Checker result describes different authority or packet bytes")

    spec_raw = git(args.repo, "show", HEAD + ":" + SPEC)
    spec = js(spec_raw)
    roots = sorted(spec["roots"] + spec["audits"])
    must(spec["action"] == ACTION and len(roots) == len(set(roots)) == 19
         and len(spec["roots"]) == 18 and len(spec["audits"]) == 1,
         "Frozen contribution scope differs")
    owned_paths = {module: module.replace(".", "/") + ".lean" for module in roots}
    source_bytes = {module: git(args.repo, "show", HEAD + ":" + path)
                    for module, path in owned_paths.items()}
    source_hashes = {module: sha(raw) for module, raw in source_bytes.items()}
    wanted = {"run/plan.json", "run/summary.json", "run/strict-results.json", "run/strict-inherited.json",
              "run/logs/fresh-driver.log", "source/" + SPEC}
    wanted.update("source/" + path for path in owned_paths.values())
    wanted.update("run/logs/" + module + ".log" for module in roots)
    retained, physical = {}, {}
    with zipfile.ZipFile(args.artifact) as archive:
        items = archive.infolist()
        must(len(items) == 3 and {item.filename for item in items} ==
             {"manifest.json", "evidence.tar.gz", "evidence.sha256"}, "Unexpected ZIP inventory")
        for item in items:
            must(not item.is_dir() and not item.flag_bits & 1
                 and stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG), "Nonregular ZIP member")
        must(archive.getinfo("manifest.json").file_size <= MAX_JSON
             and archive.getinfo("evidence.sha256").file_size <= 256
             and archive.getinfo("evidence.tar.gz").file_size <= MAX_TAR, "ZIP member exceeds bound")
        manifest_raw = archive.read("manifest.json")
        manifest = js(manifest_raw)
        fields = archive.read("evidence.sha256").decode("ascii").split()
        must(len(fields) == 2 and fields[1] == "evidence.tar.gz"
             and re.fullmatch(r"[0-9a-f]{64}", fields[0]), "Malformed inner checksum")
        with archive.open("evidence.tar.gz") as stream:
            must(hashlib.file_digest(stream, "sha256").hexdigest() == fields[0], "Inner gzip hash differs")
        total, inner_manifest = 0, None
        with archive.open("evidence.tar.gz") as compressed, tarfile.open(fileobj=compressed, mode="r|gz") as tar:
            for item in tar:
                path = PurePosixPath(item.name)
                must(item.isfile() and not path.is_absolute() and ".." not in path.parts
                     and item.name == path.as_posix() and item.name not in physical,
                     "Unsafe, nonregular or repeated tar member")
                total += item.size
                must(item.size >= 0 and total <= MAX_DATA + MAX_JSON, "Expanded packet exceeds bound")
                stream = tar.extractfile(item)
                must(stream is not None, "Missing regular tar stream")
                digest, size, chunks = hashlib.sha256(), 0, []
                keep = item.name in wanted or item.name == "manifest.json"
                with stream:
                    while True:
                        block = stream.read(1 << 20)
                        if not block:
                            break
                        size += len(block)
                        digest.update(block)
                        if keep:
                            chunks.append(block)
                must(size == item.size, "Truncated tar member")
                physical[item.name] = {"bytes": size, "sha256": digest.hexdigest()}
                if keep:
                    raw = b"".join(chunks)
                    if item.name == "manifest.json":
                        inner_manifest = raw
                    else:
                        retained[item.name] = raw
        must(inner_manifest == manifest_raw and set(physical) == set(manifest["files"]) | {"manifest.json"}
             and all(physical[name] == row for name, row in manifest["files"].items())
             and manifest["uncompressed_bytes"] == total - len(manifest_raw),
             "Actual tar bytes differ from the complete authenticated manifest")
        must(set(retained) == wanted, "Missing actual compiler/source records")

    source = manifest["source_commit"]
    must(re.fullmatch(r"[0-9a-f]{40}", source) and source != HEAD, "Invalid integration identity")
    parents = git(args.repo, "rev-list", "--parents", "-n", "1", source).decode().split()
    must(len(parents) == 3 and parents[0] == source and parents[2] == HEAD
         and manifest["producer"]["CHECKED_BASE_SHA"] == parents[1]
         and checked["proof_head"] == HEAD and checked["source_commit"] == source
         and checked["integration_base"] == parents[1], "Actual PR parents or checked integration differ")
    must(retained["source/" + SPEC] == spec_raw, "Transported contribution differs from frozen source")
    for module, path in owned_paths.items():
        must(retained["source/" + path] == source_bytes[module]
             == git(args.repo, "show", source + ":" + path), "Transported owned source differs: " + module)
    plan, summary, strict, inherited = (js(retained["run/" + name]) for name in
        ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json"))
    must(plan["source_commit"] == source and plan["base"] == plan["comparison_base"] == parents[1]
         and plan["roots"] == roots and plan["audits"] == spec["audits"]
         and plan["source_sha256"] == source_hashes and summary["plan"] == plan
         and summary["exit_code"] == 0
         and summary["status"] == manifest["build_status"] == "strict-roots-passed-review-required",
         "Actual plan/summary is inconsistent or unsuccessful")
    must(inherited["owned_roots"] == roots and inherited["inputs_stable"] is True
         and inherited["acceptance"] == "dependency-progress-only"
         and manifest["borrowed_dependency_files_included"] is False
         and strict["audits"] == spec["audits"]
         and strict["acceptance"] == "compiler-results-only-independent-audit-review-required",
         "Fresh or inherited provenance is incomplete or weakened")
    records = strict["records"]
    must(len(records) == 19 and {row["module"] for row in records} == set(roots), "Missing or repeated fresh receipts")
    rows, completed, all_fresh, edges = [], {}, {}, []
    remote_repo = remote_run = None
    previous_end = None
    for position, row in enumerate(records):
        module = row["module"]
        must(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True
             and row["source_sha256"] == source_hashes[module] and row["compiler_sha256"] == COMPILER,
             "Failed, unstable or differently sourced receipt: " + module)
        command, invoked = row["compiler_command"], row["command"]
        must(len(command) == len(invoked) == 9 and command[1:4] ==
             ["-DwarningAsError=true", "-j1", "-M6000"] and command[4] == "-o"
             and command[6] == "-i" and invoked[1:] == command[1:], "Different actual strict invocation")
        stem = "strict/" + module.replace(".", "/")
        must(command[5].endswith("/" + stem + ".olean") and command[8].endswith("/" + owned_paths[module]),
             "Compiler source/output identifies another module")
        this_run = command[5][:-len("/" + stem + ".olean")]
        this_repo = command[8][:-len("/" + owned_paths[module])]
        if remote_run is None:
            remote_run, remote_repo = this_run, this_repo
        must(this_run == remote_run and this_repo == remote_repo
             and re.fullmatch(re.escape(remote_repo) + r"/\.lean-ci/runs/[0-9]+", remote_run)
             and command[7] == remote_run + "/" + stem + ".ilean", "Mixed fresh namespaces")
        actual = {stem + suffix: physical["run/" + stem + suffix]["sha256"] for suffix in SUFFIXES}
        must(row["outputs_sha256"] == actual and all(physical["run/" + name]["bytes"] > 0 for name in actual),
             "Fresh physical output six-tuple differs: " + module)
        log = retained["run/logs/" + module + ".log"]
        driver = retained["run/logs/fresh-driver.log"].decode()
        must(sha(log) == row["log_sha256"] and driver.count("+ " + " ".join(invoked) + "\n") == 1
             and log.decode() in driver, "Actual log/driver does not bind this invocation")
        must(not re.search(r"(?m)(?:^|\s)(?:error|warning):", log.decode()), "Compiler diagnostic in passed root")
        begin, duration = row["started_unix"], row["elapsed_seconds"]
        must(finite(begin) and finite(duration) and duration >= 0
             and summary["started_unix"] <= begin <= begin + duration <= summary["finished_unix"] + .01
             and (previous_end is None or previous_end <= begin + .01), "Fresh receipts are not actually serial")
        previous_end = begin + duration
        direct = set(re.findall(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)",
                                source_bytes[module].decode())) & set(roots)
        seen = set()
        for dependency in roots:
            prefix = remote_run + "/strict/" + dependency.replace(".", "/")
            used = {name: value for name, value in row["imports_sha256"].items() if name.startswith(prefix + ".")}
            must(not any(name.endswith("/" + dependency.replace(".", "/") + suffix)
                         and name != prefix + suffix for name in row["imports_sha256"] for suffix in SUFFIXES),
                 "Alternate cached owned input namespace")
            if used:
                must(dependency in completed, "Owned import precedes its fresh compilation")
                expected = {remote_run + "/" + name: value for name, value in completed[dependency]["outputs_sha256"].items()}
                must(used == expected, "Owned import is not the preceding actual six-tuple")
                seen.add(dependency)
                edges.append({"consumer": module, "import": dependency, "companions": 6})
        must(direct <= seen, "Direct owned import lacks its actual fresh tuple")
        all_fresh.update({remote_run + "/" + name: value for name, value in actual.items()})
        completed[module] = row
        rows.append({"position": position, "module": module, "status": row["status"], "exit_code": row["exit_code"],
                     "source_sha256": row["source_sha256"], "elapsed_seconds": duration, "started_unix": begin,
                     "direct_owned_imports": sorted(direct), "actual_owned_imports": sorted(seen),
                     "actual_import_hash_entries": len(row["imports_sha256"]), "outputs_sha256": actual,
                     "log_bytes": len(log), "log_sha256": row["log_sha256"]})
    must(len(all_fresh) == 114 and set(name for name in physical if name.startswith("run/strict/")) ==
         {"run/" + name.removeprefix(remote_run + "/") for name in all_fresh}, "Unexpected fresh output inventory")
    borrowed = inherited["borrowed"]
    for name, entry in borrowed.items():
        must(name.startswith(remote_run + "/strict/") and re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]),
             "Malformed original inherited binding")
        relative = name.removeprefix(remote_run + "/strict/")
        must(entry["source"] == remote_repo + "/.lake/build/lib/lean/" + relative
             and not any(relative.startswith(module.replace(".", "/") + ".") for module in roots),
             "Owned cache substitution or inconsistent inherited source")
    counts, every_input = Counter(), {}
    for row in records:
        for name, value in row["imports_sha256"].items():
            must(re.fullmatch(r"[0-9a-f]{64}", value), "Invalid actual input hash")
            must(name not in every_input or every_input[name] == value, "Input bytes changed between fresh roots")
            every_input[name] = value
            if name in all_fresh:
                must(value == all_fresh[name], "Fresh owned input changed")
                counts["fresh_owned"] += 1
            elif name.startswith(remote_run + "/strict/"):
                must(name in borrowed and borrowed[name]["sha256"] == value, "Project input is absent/different in inherited inventory")
                counts["borrowed_project"] += 1
            else:
                must("/JainFirst/" not in name and not any(name.endswith("/JainFirst" + suffix) for suffix in SUFFIXES),
                     "Project input escaped the fresh namespace")
                counts["external"] += 1
    actual_project = counts["fresh_owned"] + counts["borrowed_project"]
    compiler_review = checked["compiler_evidence"]
    must(compiler_review["fresh_roots"] == 19 and compiler_review["fresh_output_companions"] == 114
         and compiler_review["owned_import_reuses"] == edges
         and compiler_review["borrowed_inventory_entries"] == len(borrowed)
         and compiler_review["actual_project_import_hash_bindings"] == actual_project
         and compiler_review["actual_external_import_hash_bindings"] == counts["external"]
         and compiler_review["actual_import_hash_entries"] == sum(counts.values()),
         "Independent actual receipt/input counts differ from the checker result")
    result = {
        "schema": "native-interior-actual-compiler-independent-review-d032/v1",
        "status": "actual-compiler-receipts-and-output-bytes-verified-review-required",
        "mathematical_acceptance": False,
        "reviewer_sha256": file_sha(Path(__file__)), "checker_sha256": CHECKER,
        "checker_report_sha256": sha(checked_raw),
        "provider": {"repository": REPO, "run_id": RUN, "attempt": ATTEMPT, "artifact_id": artifact["id"],
                     "run_json_sha256": sha(run_raw), "artifact_json_sha256": sha(art_raw)},
        "proof_head": HEAD, "source_commit": source, "integration_base": parents[1],
        "artifact": {"zip_bytes": args.artifact.stat().st_size, "zip_sha256": zip_sha,
                     "inner_tar_sha256": fields[0], "manifest_sha256": sha(manifest_raw),
                     "physical_regular_members_rehashed": len(physical)},
        "compiler_sha256": COMPILER, "fresh_roots": 19, "fresh_output_companions": 114,
        "records_in_actual_serial_order": rows, "owned_import_reuses": edges,
        "borrowed_inventory_entries": len(borrowed), "input_bindings": dict(counts),
        "unique_actual_inputs": len(every_input), "cross_root_input_hash_conflicts": 0,
        "actual_input_map_sha256": sha(json.dumps(every_input, sort_keys=True, separators=(",", ":")).encode()),
        "original_strict_results_sha256": sha(retained["run/strict-results.json"]),
        "original_inherited_inventory_sha256": sha(retained["run/strict-inherited.json"]),
        "lean_invocations": 0,
        "limits": [
            "This independently reviews actual transported compiler receipts and physical owned outputs; original-contract and mathematical acceptance remain separate.",
            "Borrowed dependency binaries are absent from this packet. Their exact original stable source/destination hashes are cross-bound, not recompiled or independently rehashed as physical binaries here.",
            "External imported bytes retain their original per-root stable receipts and cross-root consistency; the packet does not contain every external binary.",
            "The official provider execution and pinned compiler/common gates remain trusted infrastructure. No transported executable was run.",
        ],
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("xb") as output:
        output.write((json.dumps(result, indent=2, sort_keys=True) + "\n").encode())
    print(json.dumps({"status": result["status"], "fresh_roots": 19, "outputs": 114,
                      "owned_edges": len(edges), "input_bindings": dict(counts), "report_sha256": file_sha(args.output)}))


if __name__ == "__main__":
    main()
