#!/usr/bin/env python3
"""Materialize exact builder inputs in a separate Git checkout; never run a build."""

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys


def require(test, message):
    if not test:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def clean_environment():
    env = dict(os.environ)
    for name in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY",
                 "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_COMMON_DIR"):
        env.pop(name, None)
    env.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1")
    return env


ENV = clean_environment()


def git(repo, *args, data=None):
    result = subprocess.run(["git", "-C", str(repo), *args], input=data,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=ENV)
    require(result.returncode == 0,
            "Git operation failed: " + " ".join(args[:2]) + ": " +
            result.stderr.decode(errors="replace")[:1500])
    return result.stdout


def safe_name(name):
    require(isinstance(name, str) and name and "\0" not in name, "Invalid path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and ".git" not in path.parts,
            "Unsafe repository path: " + name)
    require(str(path) == name, "Noncanonical repository path: " + name)
    return name


def tree(repo, revision):
    result = {}
    for record in git(repo, "ls-tree", "-rz", "--full-tree", revision).split(b"\0"):
        if not record:
            continue
        header, raw_name = record.split(b"\t", 1)
        mode, kind, sha = header.decode().split()
        name = safe_name(raw_name.decode())
        require(name not in result, "Duplicate tree path: " + name)
        result[name] = {"mode": mode, "type": kind, "blob": sha}
    return result


class BlobReader:
    def __init__(self, repo):
        self.proc = subprocess.Popen(["git", "-C", str(repo), "cat-file", "--batch"],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.DEVNULL, env=ENV)

    def read(self, sha):
        self.proc.stdin.write((sha + "\n").encode())
        self.proc.stdin.flush()
        header = self.proc.stdout.readline().decode().strip().split()
        require(len(header) == 3 and header[0] == sha and header[1] == "blob",
                "Required blob is unavailable: " + sha)
        size = int(header[2])
        require(size <= 32 * 1024 * 1024, "Unexpected blob larger than 32 MiB: " + sha)
        data = self.proc.stdout.read(size)
        require(len(data) == size and self.proc.stdout.read(1) == b"\n", "Truncated blob")
        require(git_blob(data) == sha, "Git blob identity mismatch: " + sha)
        return data

    def close(self):
        self.proc.stdin.close()
        self.proc.stdout.close()
        require(self.proc.wait() == 0, "Blob reader failed")


def snapshot(original):
    raw = (original / ".git/index").read_bytes()
    return {"HEAD": git(original, "rev-parse", "HEAD").decode().strip(),
            "index_sha256": digest(raw), "index_bytes": len(raw)}


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--fetch-proof", action="store_true",
                        help="Fetch only the pinned proof commit metadata into this separate Git directory")
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    require(manifest["schema"] == "relative-universal-isolated-builder-preparation-v1", "Unknown manifest")
    require(manifest["proof_acceptance"] is False and manifest["run_build"] is False,
            "This preparer cannot grant acceptance or run a build")
    require(digest(Path(__file__).read_bytes()) == manifest["preparer_sha256"], "Preparer source mismatch")
    original = args.original.resolve(strict=True)
    repo = args.repository.absolute()
    require(not repo.is_symlink(), "Checkout cannot be a symlink")
    require(repo.is_relative_to(Path("/tmp/relative-universal-f0de")), "Checkout must be in the owned /tmp directory")
    require(not repo.is_relative_to(original) and not original.is_relative_to(repo), "Checkout must be separate")
    repo.mkdir(parents=True, exist_ok=True)
    require(repo.resolve() == repo, "Checkout parents cannot contain symlinks")
    gitdir = repo / ".git"
    before = snapshot(original)
    if not gitdir.exists():
        require(not any(repo.iterdir()), "Refuse to initialize a nonempty checkout")
        subprocess.run(["git", "init", "--quiet", str(repo)], check=True, env=ENV)
    require(gitdir.is_dir() and not gitdir.is_symlink(), "Separate physical Git directory required")
    alternate = str(original / ".git/objects") + "\n"
    altfile = gitdir / "objects/info/alternates"
    if altfile.exists():
        require(altfile.read_text() == alternate, "Unexpected alternate object directory")
    else:
        altfile.write_text(alternate)
    for key, value in (("gc.auto", "0"), ("maintenance.auto", "false"),
                       ("core.autocrlf", "false"), ("advice.detachedHead", "false")):
        git(repo, "config", key, value)
    if args.fetch_proof:
        url = git(original, "config", "--get", "remote.origin.url").decode().strip()
        # The URL is passed directly as one subprocess argument and is never printed.
        git(repo, "fetch", "--no-tags", "--no-write-fetch-head", "--filter=blob:none",
            "--depth=1", "--negotiation-tip=" + manifest["proof_parent"], url, manifest["proof"])
    # All subsequent reads are offline. Missing objects are reported, never fetched implicitly.
    git(repo, "config", "remote.origin.promisor", "false")
    for key in ("main", "proof"):
        actual = git(repo, "rev-parse", manifest[key] + "^{tree}").decode().strip()
        require(actual == manifest[key + "_tree"], "Pinned tree mismatch: " + key)
    commit = git(repo, "cat-file", "-p", manifest["proof"]).decode()
    parents = [line[7:] for line in commit.splitlines() if line.startswith("parent ")]
    require(parents == [manifest["proof_parent"]], "Unexpected proof commit parent")
    base = tree(repo, manifest["main"])
    proof = tree(repo, manifest["proof"])
    fork = tree(repo, manifest["last_merged_main"])
    changed = sorted(name for name in set(fork) | set(proof) if fork.get(name) != proof.get(name))
    require(len(changed) == manifest["expected_owned_paths"], "Owned path count changed")
    overlay = []
    combined = dict(base)
    for name in changed:
        allowed = name in manifest["allowed_owned_paths"] or any(
            name.startswith(prefix) for prefix in manifest["allowed_owned_prefixes"])
        require(allowed and name in proof, "Unexpected owned change or deletion: " + name)
        entry = proof[name]
        require(entry["type"] == "blob" and entry["mode"] in ("100644", "100755"), "Nonregular owned file")
        require(base.get(name) in (None, fork.get(name), entry), "Concurrent main conflict: " + name)
        combined[name] = entry
        overlay.append({"path": name, "base": base.get(name), "proof": entry})

    reader = BlobReader(repo)
    required = {}
    def add(name, reason, sha256=None):
        safe_name(name)
        require(name in combined, "Required path absent from combined tree: " + name)
        entry = combined[name]
        require(entry["type"] == "blob" and entry["mode"] in ("100644", "100755"),
                "Required input is not a regular Git blob: " + name)
        row = required.setdefault(name, {"path": name, **entry, "reasons": [], "required_sha256": None})
        if reason not in row["reasons"]:
            row["reasons"].append(reason)
        if sha256 is not None:
            require(row["required_sha256"] in (None, sha256), "Conflicting source fingerprints: " + name)
            row["required_sha256"] = sha256
    def doc(name):
        add(name, "builder-metadata")
        return json.loads(reader.read(combined[name]["blob"]))
    for name in manifest["static_paths"]:
        add(name, "builder-static-input")
    require(digest(reader.read(combined["blueprint/build.py"]["blob"])) == manifest["builder_sha256"],
            "Builder source changed; re-review the input derivation")
    live = doc("blueprint/milestones.json")
    atomic = doc("blueprint/atomic/manifest.json")
    for name, sha in atomic["preserved"].items():
        add("blueprint/" + name, "atomic-preservation", sha)
    pruning = doc("blueprint/pruning/manifest.json")
    for name, sha in pruning["before"].items():
        add("blueprint/pruning/" + name, "pruning-preservation", sha)
    for name, reason in (("blueprint/atomic/before-milestones.json", "original-bundled-source"),
                         ("blueprint/archived.json", "archived-source"),
                         ("blueprint/atomic/catalogue.json", "atomic-action-source"),
                         ("blueprint/milestones.json", "active-source")):
        data = doc(name)
        for node in data["nodes"]:
            for source in node["files"]:
                add(source, reason)
        if name == "blueprint/atomic/catalogue.json":
            for packet in data.get("sourceEvidence", {}).values():
                for record in packet.get("records", []):
                    add(record["path"], "atomic-source-evidence",
                        record["sourceSha256"] if packet.get("current") else None)
    audit_name = "blueprint/" + live["meta"]["sourceAudit"]
    audit = doc(audit_name)
    for name, sha in audit["sourceSha256"].items():
        add(name, "complete-source-audit", sha)
    refs = doc("blueprint/math-references.json")
    for source in refs["sources"].values():
        if source.get("path"):
            add(source["path"], "mathematical-source", source["sha256"])
        if source.get("tex"):
            add(source["tex"], "mathematical-tex-source", source["texSha256"])
    for name in changed:
        add(name, "owned-proof-overlay")
    require(set(manifest["owned_lean_paths"]) <= set(changed), "Missing owned implementation or Audit root")
    target = next(node for node in live["nodes"] if node["id"] == manifest["target_action"])
    require(target["status"] == "open", "Preparation requires unchanged main Open status")
    reader.close()

    hashes = sorted({row["blob"] for row in required.values()})
    check = git(repo, "cat-file", "--batch-check=%(objectname) %(objecttype) %(objectsize)",
                data=("\n".join(hashes) + "\n").encode()).decode().splitlines()
    sizes = {}
    missing = []
    for line in check:
        parts = line.split()
        if len(parts) == 2 and parts[1] == "missing":
            missing.append(parts[0])
        else:
            require(len(parts) == 3 and parts[1] == "blob", "Invalid object preflight result")
            sizes[parts[0]] = int(parts[2])
    # Existing worktree bytes may seed ONLY this repository after exact object verification.
    recovered = []
    unresolved = []
    for sha in missing:
        names = sorted(name for name, row in required.items() if row["blob"] == sha)
        found = False
        for name in names:
            path = original / name
            if path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(original):
                data = path.read_bytes()
                if git_blob(data) == sha:
                    actual = git(repo, "hash-object", "-w", "--stdin", data=data).decode().strip()
                    require(actual == sha, "Seeded blob mismatch")
                    sizes[sha] = len(data)
                    recovered.append({"blob": sha, "path": name, "bytes": len(data)})
                    found = True
                    break
        if not found:
            unresolved.append({"blob": sha, "paths": names})
    output = repo.parent
    if unresolved:
        write_json(output / "missing-objects.json", {"objects": unresolved, "recovered_exact_worktree_blobs": recovered})
        require(False, f"{len(unresolved)} exact blobs unavailable; see missing-objects.json. No broad or implicit fetch performed.")
    total = sum(sizes[row["blob"]] for row in required.values())
    require(total <= manifest["max_materialized_bytes"], "Unexpected total input size")
    require(max(sizes.values()) <= manifest["max_single_blob_bytes"], "Unexpected large history blob")
    additional = sum(sizes[row["blob"]] for name, row in required.items() if not (repo / name).exists())
    require(shutil.disk_usage(repo).free >= additional + 64 * 1024 * 1024, "Insufficient bounded disk headroom")
    reader = BlobReader(repo)
    rows = []
    replaced = []
    previous_tree = None
    for name, row in sorted(required.items()):
        data = reader.read(row["blob"])
        sha256 = digest(data)
        require(row["required_sha256"] in (None, sha256), "Recorded fingerprint mismatch: " + name)
        path = repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        require(path.parent.resolve().is_relative_to(repo) and not path.is_symlink(), "Escaping input path")
        if path.exists():
            require(path.is_file(), "Input path is not a regular file: " + name)
            existing = path.read_bytes()
            if existing != data:
                refresh = manifest.get("refresh_from")
                require(refresh is not None, "Refuse to overwrite mismatching file: " + name)
                if previous_tree is None:
                    actual_previous = git(repo, "rev-parse", refresh["commit"] + "^{tree}").decode().strip()
                    require(actual_previous == refresh["tree"], "Previous staging tree mismatch")
                    previous_tree = tree(repo, refresh["commit"])
                require(name in previous_tree and git_blob(existing) == previous_tree[name]["blob"],
                        "Existing file differs from the pinned previous staging tree: " + name)
                require(name not in changed, "A main refresh cannot alter an owned proof file: " + name)
                replaced.append({"path": name, "old_blob": previous_tree[name]["blob"],
                                 "new_blob": row["blob"], "old_sha256": digest(existing),
                                 "new_sha256": sha256})
                path.write_bytes(data)
        else:
            path.write_bytes(data)
        path.chmod(0o755 if row["mode"] == "100755" else 0o644)
        require(path.resolve().is_relative_to(repo) and digest(path.read_bytes()) == sha256,
                "Materialized input readback mismatch: " + name)
        rows.append({**row, "bytes": len(data), "sha256": sha256,
                     "origin": "owned-proof" if name in changed else "main"})
    reader.close()
    git(repo, "read-tree", manifest["main"])
    index_data = b"".join((entry["proof"]["mode"] + " " + entry["proof"]["blob"] + "\t" +
                            entry["path"] + "\0").encode() for entry in overlay)
    git(repo, "update-index", "-z", "--index-info", data=index_data)
    # Unrelated main files remain represented by their authenticated tree IDs;
    # they are not builder inputs and must not trigger an unbounded blob fetch.
    combined_tree = git(repo, "write-tree", "--missing-ok").decode().strip()
    require(tree(repo, combined_tree) == combined, "Full combined tree differs from main plus exact owned overlay")
    commit_env = dict(ENV, GIT_AUTHOR_NAME="Isolated integration preparation",
                      GIT_AUTHOR_EMAIL="integration-preparation@example.invalid",
                      GIT_COMMITTER_NAME="Isolated integration preparation",
                      GIT_COMMITTER_EMAIL="integration-preparation@example.invalid",
                      GIT_AUTHOR_DATE="2026-12-10T00:00:00+00:00",
                      GIT_COMMITTER_DATE="2026-12-10T00:00:00+00:00")
    message = ("Inactive integration preparation; main blueprint status unchanged.\n\nMain: " +
               manifest["main"] + "\nProof source: " + manifest["proof"] + "\nNo build or proof acceptance.\n")
    commit = subprocess.check_output(["git", "-C", str(repo), "commit-tree", combined_tree,
                                      "-p", manifest["proof"], "-p", manifest["main"]],
                                     input=message.encode(), env=commit_env).decode().strip()
    (gitdir / "HEAD").write_text(commit + "\n")
    skipped = sorted(set(combined) - set(required))
    if skipped:
        git(repo, "update-index", "--skip-worktree", "-z", "--stdin",
            data=("\0".join(skipped) + "\0").encode())
    git(repo, "update-index", "--no-skip-worktree", "-z", "--stdin",
        data=("\0".join(sorted(required)) + "\0").encode())
    require(git(repo, "write-tree", "--missing-ok").decode().strip() == combined_tree, "Index content changed unexpectedly")
    after = snapshot(original)
    require(before == after, "Original HEAD/index changed during preparation; investigate concurrent activity")
    previous_path = original / manifest["previous_input_plan"]
    previous = json.loads(previous_path.read_text())
    old_names = {row["path"] for row in previous["inputs"]}
    current_names = set(required)
    previous_core = {row["path"] for row in previous["inputs"] if row["origin"] == "latest-main"}
    current_core = {row["path"] for row in rows if row["origin"] == "main" and
                    row["path"] not in manifest["preparation_extra_paths"]}
    write_json(output / "all-required-builder-inputs.json", {"main": manifest["main"],
               "proof": manifest["proof"], "inputs": rows})
    write_json(output / "owned-overlay.json", {"last_merged_main": manifest["last_merged_main"],
               "proof": manifest["proof"], "main": manifest["main"], "paths": overlay})
    report = {"schema": manifest["schema"], "proof_acceptance": False, "build_run": False,
              "main": manifest["main"], "proof": manifest["proof"], "repository": str(repo),
              "isolated_commit": commit, "isolated_tree": combined_tree,
              "owned_overlay_paths": len(changed), "materialized_paths": len(rows),
              "materialized_bytes": total, "additional_materialized_bytes_this_run": additional,
              "full_combined_tree_entries_checked": True, "skipped_other_tracked_paths": len(skipped),
              "recovered_exact_worktree_blobs": recovered, "target_status": target["status"],
              "replaced_exact_previous_main_files": replaced,
              "main_nodes": len(live["nodes"]), "main_edges": sum(len(n["needs"]) for n in live["nodes"]),
              "main_status_counts": {status: sum(n["status"] == status for n in live["nodes"])
                                     for status in ("proved", "open", "conditional")},
              "all_materialized_paths_are_internal_regular_files": True,
              "original_before": before, "original_after": after,
              "previous_plan_paths": len(old_names), "new_paths": sorted(current_names - old_names),
              "removed_paths": sorted(old_names - current_names),
              "previous_main_builder_paths": len(previous_core), "current_main_builder_paths": len(current_core),
              "preparer_sha256": manifest["preparer_sha256"],
              "manifest_sha256": digest(args.manifest.read_bytes()),
              "required_input_manifest_sha256": digest((output / "all-required-builder-inputs.json").read_bytes())}
    write_json(output / "preparation-report.json", report)
    print(json.dumps({key: report[key] for key in ("isolated_commit", "isolated_tree", "materialized_paths",
          "materialized_bytes", "owned_overlay_paths", "main_nodes", "main_edges", "target_status")}, indent=2))


if __name__ == "__main__":
    main()
