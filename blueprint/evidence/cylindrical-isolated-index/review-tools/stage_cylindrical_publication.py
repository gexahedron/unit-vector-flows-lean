#!/usr/bin/env python3
"""Stage an explicitly approved completed hosted bundle; never infer acceptance.

Outside-repository preparation only. Requires a root-authored acceptance record
and its independently supplied exact hash. Starts no compiler and runs no other
recipe. Original candidate/receipt/provenance/ZIP bytes remain unchanged.
See cylindrical-publication-staging-recipe.md for the required approval schema.
"""
from __future__ import annotations

import argparse
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess


SUPPORT = "cylindrical-isolated-index"
HOSTED_REFS = ("rawCandidate", "archive", "manifest", "providerMetadata",
               "jobsMetadata", "jobLog", "sourceClosure", "projectSourceCheck")
PAPER = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def is_hash(value: object, size: int = 64) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(size) + "}", value) is not None


def encoded(value: object) -> bytes:
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def plain_path(path: Path) -> Path:
    path = path.absolute()
    require(".." not in path.parts, "Parent traversal is forbidden: " + str(path))
    for part in (path, *path.parents):
        require(not part.is_symlink(), "Symlink is forbidden: " + str(part))
    return path


def relative(name: str) -> str:
    require(isinstance(name, str) and name and "\\" not in name and "\x00" not in name,
            "Invalid relative locator")
    p = PurePosixPath(name)
    require(not p.is_absolute() and p.as_posix() == name
            and all(part not in {".", ".."} for part in p.parts), "Unsafe locator: " + name)
    return name


def stamp(path: Path) -> tuple[int, ...]:
    plain_path(path)
    s = path.lstat()
    require(stat.S_ISREG(s.st_mode), "Expected a regular file: " + str(path))
    return s.st_dev, s.st_ino, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns


def read_file(path: Path, reads: dict[Path, tuple[int, ...]], *, content: bool = False):
    path = plain_path(path)
    before = stamp(path)
    if path in reads:
        require(reads[path] == before, "Previously read file changed: " + str(path))
    with path.open("rb") as stream:
        value = stream.read() if content else hashlib.file_digest(stream, "sha256").hexdigest()
    require(stamp(path) == before, "File changed during read: " + str(path))
    reads[path] = before
    return value if content else {"sha256": value, "bytes": before[3]}


def snapshot(root: Path) -> tuple[list[str], dict[str, tuple[int, ...]]]:
    require(plain_path(root).is_dir(), "Missing bundle directory")
    directories, files = [], {}
    for folder, dirs, names in os.walk(root, followlinks=False):
        dirs.sort()
        names.sort()
        for name in dirs:
            p = plain_path(Path(folder) / name)
            require(p.is_dir(), "Expected directory: " + str(p))
            directories.append(p.relative_to(root).as_posix())
        for name in names:
            p = Path(folder) / name
            files[relative(p.relative_to(root).as_posix())] = stamp(p)
    return directories, files


def locators(candidate: dict) -> list[tuple[dict, str, str]]:
    verification = candidate["verification"]
    require(verification["receiptFormat"] == "cylindrical-native-zero-hosted/v1",
            "Only the explicit reviewed hosted format is supported")
    receipts, roots = verification["strictReceipts"], verification["expectedStrictRoots"]
    require(len(receipts) == len(roots) == len(set(roots)) == 13
            and set(receipts) == set(roots) and verification["freshRootCount"] == 13,
            "Expected exactly thirteen original hosted receipts")
    result = [(receipts[module], "path", "sha256") for module in sorted(receipts)]
    hosted = verification["hosted"]
    result.extend((hosted[key], "path", "sha256") for key in HOSTED_REFS)
    external = hosted["externalFoundation"]
    result.extend([(external, "provenancePath", "provenanceSha256"),
                   (external, "inventoryPath", "inventorySha256"),
                   (candidate["audit"], "inventory", "inventorySha256")])
    require(len(result) == 24, "The reviewed locator schema changed")
    return result


def git(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(repo), *args], stderr=subprocess.PIPE)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--bundle", required=True, type=Path)
    parser.add_argument("--root-acceptance", required=True, type=Path)
    parser.add_argument("--root-acceptance-sha256", required=True)
    parser.add_argument("--referee", required=True, type=Path)
    parser.add_argument("--referee-sha256", required=True)
    parser.add_argument("--integrated-main", required=True)
    parser.add_argument("--stage", required=True, type=Path)
    args = parser.parse_args()
    repo, bundle, stage = map(plain_path, (args.repo, args.bundle, args.stage))
    require(not stage.exists() and stage.parent.is_dir(), "Stage must be a new directory under an existing parent")
    require(not stage.is_relative_to(repo) and not stage.is_relative_to(bundle)
            and not bundle.is_relative_to(stage), "Stage must be outside the repository and input bundle")
    reads: dict[Path, tuple[int, ...]] = {}
    before = snapshot(bundle)
    require("publication-files.json" not in before[1] and "publication-files.json" not in before[0]
            and not any(p == "coordinator" or p.startswith("coordinator/") for p in before[0] + list(before[1])),
            "Input occupies reserved publication support paths")
    candidate_raw = read_file(bundle / "candidate.json", reads, content=True)
    candidate = json.loads(candidate_raw)
    require(candidate["schema"] == "gexahedron.cylindrical-isolated-index-candidate/v1"
            and candidate["status"] == "pending-independent-acceptance", "Input is not the original pending candidate")
    require(candidate["pendingCoordinatorBindings"] == ["independent final acceptance", "latest integrated main",
            "final source/paper referee hash", "durable publication/archive bindings"], "Coordinator-binding schema changed")
    approval_raw = read_file(args.root_acceptance, reads, content=True)
    approval = json.loads(approval_raw)
    require(is_hash(args.root_acceptance_sha256) and digest(approval_raw) == args.root_acceptance_sha256,
            "Root acceptance record differs from its explicit approval hash")
    require(approval["schema"] == "gexahedron.cylindrical-publication-root-acceptance/v1"
            and approval["status"] == "approved" and approval["reviewer"] == "/root"
            and approval["candidateSha256"] == digest(candidate_raw), "No explicit root approval of these candidate bytes")
    referee_raw = read_file(args.referee, reads, content=True)
    require(is_hash(args.referee_sha256) and digest(referee_raw) == args.referee_sha256
            and approval["sourceRefereeSha256"] == args.referee_sha256, "Final referee approval/hash mismatch")
    require(datetime.date.fromisoformat(approval["date"]).isoformat() == approval["date"], "Invalid approval date")
    source = candidate["source"]
    proof, integrated, merge = source["proofCommit"], approval["integratedMain"], approval["integrationCommit"]
    require(all(is_hash(v, 40) for v in (proof, integrated, merge, approval["integrationTree"]))
            and approval["proofCommit"] == proof and integrated == args.integrated_main, "Integration identities differ")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == merge
            and git(repo, "rev-parse", merge + "^{tree}").decode().strip() == approval["integrationTree"],
            "Current immutable integration commit/tree differs")
    git(repo, "merge-base", "--is-ancestor", proof, merge)
    git(repo, "merge-base", "--is-ancestor", integrated, merge)

    files = {name: read_file(bundle / name, reads) for name in before[1]}
    for record, path_key, hash_key in locators(candidate):
        name, expected = relative(record[path_key]), record[hash_key]
        require(name in files and is_hash(expected) and files[name]["sha256"] == expected,
                "Referenced support bytes differ: " + name)
        if "bytes" in record:
            require(record["bytes"] == files[name]["bytes"], "Referenced support size differs: " + name)
    hosted = candidate["verification"]["hosted"]
    for name, expected in hosted["reviewedHelperFiles"].items():
        key = "reviewed-helper/" + relative(name)
        require(key in files and is_hash(expected) and files[key]["sha256"] == expected, "Reviewed helper bytes differ: " + key)
    for module, entry in candidate["verification"]["strictReceipts"].items():
        require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", module) is not None, "Unsafe module name")
        receipt = json.loads(read_file(bundle / relative(entry["path"]), reads, content=True))
        log = "raw-hosted/logs/" + module + ".log"
        require(log in files and files[log]["sha256"] == receipt["log_sha256"], "Original owned log differs: " + module)

    checked = json.loads(read_file(bundle / relative(hosted["projectSourceCheck"]["path"]), reads, content=True))
    require(checked["schema"] == "gexahedron.hosted-project-source-check/v1"
            and checked["actualHostedProofCommit"] == proof, "Project-source inventory belongs to another proof")
    configs = checked["rootConfigurationSha256"]
    require(set(configs) == {"lean-toolchain", "lake-manifest.json", "lakefile.toml"}
            and configs == candidate["verification"]["configurationSha256"], "Root configuration inventories differ")
    project = checked["projectSourceSha256"]
    require(len(source["ownedSourceSha256"]) == 13
            and all(project.get(k) == v for k, v in source["ownedSourceSha256"].items()), "Owned sources absent from actual project inventory")
    bound = {**project, **configs, PAPER: source["paperSourceSha256"]}
    require(len(bound) == len(project) + len(configs) + 1, "Source/configuration path collision")
    changed = set(git(repo, "diff", "--name-only", "--no-renames", "-z", proof, merge).decode().split("\x00"))
    require(not changed.intersection(bound), "A validated project/configuration/paper path changed at integration")
    for name, expected in bound.items():
        require(is_hash(expected) and read_file(repo / relative(name), reads)["sha256"] == expected,
                "Current integrated source/configuration/paper bytes differ: " + name)
    require(snapshot(bundle) == before, "Bundle changed during preflight")

    # All checks above are read-only. A later copy failure leaves no accepted wrapper.
    stage.mkdir()
    evidence = stage / "blueprint/evidence"
    support = evidence / SUPPORT
    support.mkdir(parents=True)
    for name in before[0]:
        (support / name).mkdir(parents=True, exist_ok=True)
    for name, expected in files.items():
        destination = support / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        with (bundle / name).open("rb") as src, destination.open("xb") as dst:
            while chunk := src.read(8 * 1024 * 1024):
                dst.write(chunk)
        require(read_file(destination, reads) == expected, "Staged support differs: " + name)
    coordinator = support / "coordinator"
    coordinator.mkdir()
    approval_name = "coordinator/root-acceptance.json"
    (support / approval_name).write_bytes(approval_raw)
    files[approval_name] = read_file(support / approval_name, reads)
    require(files[approval_name] == {"sha256": digest(approval_raw), "bytes": len(approval_raw)},
            "Copied root approval differs")
    inventory = {"schema": "gexahedron.cylindrical-publication-files/v1",
                 "referenceBase": "this-file-directory", "originalPendingCandidateSha256": digest(candidate_raw),
                 "files": files,
                 "exclusions": ["publication-files.json", "outer accepted certificate", "outer integration record"]}
    inventory_raw = encoded(inventory)
    (support / "publication-files.json").write_bytes(inventory_raw)
    referee_name = SUPPORT + "-referee.md"
    (evidence / referee_name).write_bytes(referee_raw)

    wrapper = copy.deepcopy(candidate)
    for record, path_key, _ in locators(wrapper):
        record[path_key] = SUPPORT + "/" + record[path_key]
    wrapper.update(schema="gexahedron.cylindrical-isolated-index-accepted/v1",
                   status="accepted-exact-source", date=approval["date"])
    del wrapper["pendingCoordinatorBindings"]
    wrapper["source"].update(integratedMain=integrated, integrationCommit=merge,
                            integrationTree=approval["integrationTree"])
    wrapper["review"] = {"sourceReferee": referee_name, "sourceRefereeSha256": args.referee_sha256,
                         "rootAcceptance": {"path": SUPPORT + "/" + approval_name, "sha256": digest(approval_raw)}}
    wrapper["publication"] = {"referenceBase": "certificate-directory", "reboundCandidateLocators": 24,
                              "originalPendingCandidate": {"path": SUPPORT + "/candidate.json", "sha256": digest(candidate_raw)},
                              "supportInventory": {"path": SUPPORT + "/publication-files.json", "sha256": digest(inventory_raw)}}
    restored = copy.deepcopy(wrapper)
    for record, path_key, _ in locators(restored):
        record[path_key] = record[path_key].removeprefix(SUPPORT + "/")
    for key in ("schema", "status", "date", "pendingCoordinatorBindings"):
        restored[key] = candidate[key]
    for key in ("integratedMain", "integrationCommit", "integrationTree"):
        require(key not in candidate["source"], "Unexpected pre-existing integration binding")
        del restored["source"][key]
    for key in ("review", "publication"):
        require(key not in candidate, "Unexpected pre-existing coordinator field")
        del restored[key]
    require(restored == candidate, "Undeclared candidate change during rebasing")
    for record, path_key, hash_key in locators(wrapper):
        require(read_file(evidence / relative(record[path_key]), reads)["sha256"] == record[hash_key],
                "Rebound reference is not resolvable")
    for name, expected in [(referee_name, args.referee_sha256),
                           (SUPPORT + "/publication-files.json", digest(inventory_raw))]:
        require(read_file(evidence / name, reads)["sha256"] == expected, "New coordinator reference differs: " + name)
    require(set(snapshot(support)[1]) == set(files) | {"publication-files.json"},
            "Staged support has an unrecorded or missing file")
    require(snapshot(bundle) == before, "Original bundle changed during staging")
    for path, previous in reads.items():
        require(stamp(path) == previous, "Input or staged support changed: " + str(path))
    require(git(repo, "rev-parse", "HEAD").decode().strip() == merge, "Integration checkout changed")
    wrapper_raw = encoded(wrapper)
    certificate = evidence / (SUPPORT + ".json")
    with certificate.open("xb") as stream:
        stream.write(wrapper_raw)
    require(read_file(certificate, reads) == {"sha256": digest(wrapper_raw), "bytes": len(wrapper_raw)},
            "Written accepted wrapper differs")
    print(json.dumps({"certificate": str(certificate), "certificateSha256": digest(wrapper_raw),
                      "referee": str(evidence / referee_name), "refereeSha256": args.referee_sha256,
                      "originalPendingCandidateSha256": digest(candidate_raw),
                      "supportInventorySha256": digest(inventory_raw), "supportFiles": len(files),
                      "reboundLocators": 24, "integratedMain": integrated, "integrationCommit": merge,
                      "additionalCompilersStarted": 0, "trackedFilesWritten": 0}, indent=2))


if __name__ == "__main__":
    main()
