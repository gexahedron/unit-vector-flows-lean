#!/usr/bin/env python3
"""Isolated transport fixture, never proof acceptance or publisher activation."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "review/raw-v3-publisher.graft-unbound.py"
spec = importlib.util.spec_from_file_location("raw_tree_graft_fixture", SOURCE)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
assert m.APPROVED_PARENT is None and m.MANIFEST_SHA256 is None

with tempfile.TemporaryDirectory(prefix="missing-promisor-fixture-", dir=ROOT / "review") as directory:
    repo = Path(directory) / "fixture.git"
    env = os.environ.copy()
    env.update(GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0", PYTHONDONTWRITEBYTECODE="1",
               GIT_AUTHOR_NAME="fixture", GIT_COMMITTER_NAME="fixture",
               GIT_AUTHOR_EMAIL="fixture@example.invalid", GIT_COMMITTER_EMAIL="fixture@example.invalid")
    subprocess.run(["git", "init", "--bare", "--quiet", str(repo)], check=True, env=env)
    commands = []
    def git(*args, data=None, check=True):
        commands.append(args)
        result = subprocess.run(["git", "-C", str(repo), *args], input=data, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if check and result.returncode:
            raise AssertionError((args, result.stderr.decode(errors="replace")))
        return result.stdout if check else result
    git("config", "core.repositoryFormatVersion", "1")
    git("config", "extensions.partialClone", "origin")
    git("config", "remote.origin.url", "https://example.invalid/network-disabled-fixture")
    git("config", "remote.origin.promisor", "true")
    git("config", "remote.origin.partialCloneFilter", "blob:none")
    git("config", "protocol.allow", "never")
    def blob(data):
        return git("hash-object", "-w", "--stdin", data=data).decode().strip()
    def tree(entries):
        body = b"".join(f"{mode} {kind} {oid}\t{name}\0".encode() for mode, kind, oid, name in entries)
        return git("mktree", "-z", data=body).decode().strip()
    keep = blob(b"synthetic unchanged sibling; not a proof artifact\n")
    missing = blob(b"synthetic promised content whose bytes must remain unavailable\n")
    unrelated = tree([("100644", "blob", missing, "missing.bin")])
    raw = tree([("100644", "blob", keep, "keep.txt")])
    packet = tree([("040000", "tree", raw, "raw"), ("100644", "blob", keep, "sibling.txt")])
    evidence = tree([("040000", "tree", packet, "autonomous-continuation-weights-6c82"),
                     ("040000", "tree", unrelated, "unrelated-evidence")])
    blueprint = tree([("040000", "tree", evidence, "evidence"), ("100644", "blob", keep, "sibling.txt")])
    parent_tree = tree([("040000", "tree", blueprint, "blueprint"),
                        ("040000", "tree", unrelated, "unrelated"), ("100644", "blob", keep, "sibling.txt")])
    parent = git("commit-tree", parent_tree, data=b"Synthetic partial-clone tree fixture\n").decode().strip()
    git("update-ref", "refs/heads/fixture", parent)
    # Store commit/trees as promised objects; deliberately omit every blob from
    # this pack. Existing harmless siblings remain loose. The missing blob is
    # then deleted, so neither the pack nor loose storage can supply its bytes.
    promised = [parent, parent_tree, blueprint, evidence, packet, raw, unrelated]
    pack_prefix = repo / "objects/pack/pack"
    pack_hash = git("pack-objects", str(pack_prefix), data=("\n".join(promised) + "\n").encode()).decode().strip()
    (repo / "objects/pack" / ("pack-" + pack_hash + ".promisor")).write_bytes(b"")
    for oid in promised + [missing]:
        path = repo / "objects" / oid[:2] / oid[2:]
        if path.exists():
            path.unlink()
    assert git("cat-file", "-e", missing, check=False).returncode != 0
    assert not (repo / "index").exists()
    parts = {m.BASE + "/raw/" + f"provider-compact.zip.part-{index:05d}": blob(f"synthetic part{index}\n".encode())
             for index in range(m.PART_COUNT)}
    def entries(oid):
        result = {}
        for row in filter(None, git("ls-tree", "-z", oid).split(b"\0")):
            meta, name = row.split(b"\t", 1)
            result[name] = meta
        return result
    components = (m.BASE + "/raw").split("/")
    previous, oid = [], parent_tree
    for component in components:
        rows = entries(oid)
        previous.append(rows)
        oid = rows[component.encode()].split()[2].decode()
    previous.append(entries(oid))
    start = len(commands)
    result_tree = m.graft_raw_tree(git, parent_tree, parts)
    graft_commands = commands[start:]
    assert {row[0] for row in graft_commands} == {"ls-tree", "mktree"}
    assert sum(row[0] == "mktree" for row in graft_commands) == 5
    assert all(row == ("mktree", "--missing", "-z") for row in graft_commands if row[0] == "mktree")
    assert all(row[:2] == ("ls-tree", "-z") for row in graft_commands if row[0] == "ls-tree")
    oid = result_tree
    for before, component in zip(previous, components):
        after = entries(oid)
        name = component.encode()
        assert {key: value for key, value in before.items() if key != name} == {
            key: value for key, value in after.items() if key != name}
        oid = after[name].split()[2].decode()
    final_raw = entries(oid)
    assert final_raw[b"keep.txt"] == previous[-1][b"keep.txt"]
    assert len(final_raw) == m.PART_COUNT + 1
    changes = git("diff-tree", "--no-commit-id", "--no-renames", "--name-status", "-r", "-z", parent_tree, result_tree).decode().split("\0")
    assert changes[-1] == "" and len(changes[:-1]) == m.PART_COUNT * 2
    assert dict(zip(changes[:-1][1::2], changes[:-1][::2])) == {name: "A" for name in parts}
    assert git("cat-file", "-e", missing, check=False).returncode != 0
    assert not (repo / "index").exists()
    assert not any(row[0] in {"fetch", "read-tree", "write-tree", "update-index", "push"} for row in commands)
    report = {
        "state": "isolated-structural-transport-fixture-passed-no-proof-acceptance",
        "publisher_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "network_disabled": True, "lazy_fetch_disabled": True,
        "unrelated_missing_promisor_blob": missing,
        "unrelated_blob_absent_before_and_after": True,
        "all_unrelated_direct_ancestor_entries_preserved": True,
        "raw_existing_sibling_preserved": True, "exact_new_raw_parts": m.PART_COUNT,
        "new_ancestor_trees": 5, "whole_tree_index_created": False,
        "publisher_or_provider_invoked": False, "artifact_read": False,
        "graft_commands": [list(row) for row in graft_commands],
        "parent_tree": parent_tree, "result_tree": result_tree,
    }
    (ROOT / "review/missing-promisor-fixture-result.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: value for key, value in report.items() if key != "graft_commands"}, sort_keys=True))
