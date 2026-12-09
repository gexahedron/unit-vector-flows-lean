#!/usr/bin/env python3
"""Derive a complete source inventory from content-addressed Git tree objects."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess


def need(test, message):
    if not test:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--api-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    raw_api = args.api_root.read_bytes()
    api = json.loads(raw_api)
    root_sha = api["sha"]
    need(api.get("truncated") is False, "Authenticated nonrecursive API root is incomplete")
    need(not args.output.exists(), "Use a new output file")
    process = subprocess.Popen(
        ["git", "cat-file", "--batch"], cwd=args.repo, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        stderr=subprocess.DEVNULL)
    entries, rehashes, cached = [], {}, {}
    try:
        def read_tree(oid):
            if oid in cached:
                return cached[oid]
            process.stdin.write(oid.encode("ascii") + b"\n")
            process.stdin.flush()
            header = process.stdout.readline().decode("ascii").strip().split()
            need(len(header) == 3 and header[:2] == [oid, "tree"], "Git did not supply the expected tree")
            size = int(header[2])
            need(0 <= size <= 64 * 1024**2, "Unexpected tree-object size")
            raw = process.stdout.read(size)
            need(len(raw) == size and process.stdout.read(1) == b"\n", "Truncated Git tree body")
            observed = hashlib.sha1(b"tree " + str(size).encode() + b"\0" + raw).hexdigest()
            need(observed == oid, "Git tree body does not hash to its expected object ID")
            result, offset, names = [], 0, set()
            while offset < len(raw):
                space = raw.index(b" ", offset)
                null = raw.index(b"\0", space + 1)
                mode = raw[offset:space].decode("ascii").zfill(6)
                name = raw[space + 1:null].decode("utf-8")
                need(name not in ("", ".", "..") and "/" not in name and name not in names,
                     "Unsafe or duplicate immediate Git tree name")
                names.add(name)
                need(null + 21 <= len(raw), "Truncated Git tree object reference")
                child = raw[null + 1:null + 21].hex()
                kind = {"040000": "tree", "100644": "blob", "100755": "blob",
                        "120000": "blob", "160000": "commit"}.get(mode)
                need(kind is not None, "Unexpected Git tree mode")
                result.append({"path": name, "mode": mode, "type": kind, "sha": child})
                offset = null + 21
            rehashes[oid] = {"observed_git_sha1": observed, "body_bytes": size,
                            "body_sha256": hashlib.sha256(raw).hexdigest(), "entries": len(result)}
            cached[oid] = result
            return result

        root = read_tree(root_sha)
        projection = lambda rows: sorted(
            [{k: row[k] for k in ("path", "mode", "type", "sha")} for row in rows],
            key=lambda row: row["path"])
        need(projection(root) == projection(api["tree"]), "Git root entries differ from the authenticated API root")
        def walk(oid, prefix="", ancestors=()):
            need(oid not in ancestors and len(ancestors) < 128, "Cyclic or unexpectedly deep Git tree")
            for row in read_tree(oid):
                path = prefix + row["path"]
                entries.append({**row, "path": path})
                if row["type"] == "tree":
                    walk(row["sha"], path + "/", ancestors + (oid,))
        walk(root_sha)
    finally:
        process.stdin.close()
        process.stdout.close()
        process.wait()
    need(process.returncode == 0, "Git object reader did not finish normally")
    need(len(entries) == len({row["path"] for row in entries}), "Duplicate derived full-tree paths")
    result = {
        "sha": root_sha, "tree": sorted(entries, key=lambda row: row["path"]), "truncated": False,
        "derived_inventory": {
            "method": "Complete recursive Git tree walk; every referenced tree body rehashed to its Git object ID",
            "authenticated_api_root_sha256": hashlib.sha256(raw_api).hexdigest(),
            "authenticated_api_root_raw_utf8": raw_api.decode("utf-8"),
            "tree_object_rehashes": rehashes, "complete_entry_count": len(entries),
            "unique_tree_objects_rehashed": len(rehashes),
            "deriver_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "no_worktree_or_ref_changes": True,
            "source_object_fetching": "Git may obtain missing promised objects from the preconfigured public remote",
        },
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as output:
        json.dump(result, output, indent=2)
        output.write("\n")
    print(json.dumps({"root_tree": root_sha, "entries": len(entries), "trees_rehashed": len(rehashes),
                      "output_sha256": hashlib.sha256(args.output.read_bytes()).hexdigest()}))


if __name__ == "__main__":
    main()
