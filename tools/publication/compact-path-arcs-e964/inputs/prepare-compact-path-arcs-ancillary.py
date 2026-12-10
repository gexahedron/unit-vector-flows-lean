#!/usr/bin/env python3
"""Stage exact ancillary publication files and a patch outside the checkout.

This does not modify the checkout, run a builder, or replace the reviewed
three-file metadata publisher. Root must review this helper and its patch
before use. The existing publisher still performs every core metadata update.
"""
import argparse
from collections import Counter
import copy
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

SPEC_SHA = "f6f4088d0d1f2a8ffac3f432e2cea8ad764e59f679acc05dab08e1810c04d26f"
ACCEPTED_SHA = "0906ea1d5c6b58d684c2414f86004eac8477157bf392457b904ad28e150d36a9"

def require(value, message):
    if not value:
        raise SystemExit(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--base", required=True)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    root, inputs, out = args.repo.resolve(), args.inputs.resolve(), args.out.resolve()
    require(not out.is_relative_to(root) and not out.exists(),
            "Use a new staging directory outside the reviewed checkout.")
    require(re.fullmatch(r"[0-9a-f]{40}", args.base), "A full reviewed baseline commit is required.")
    head = subprocess.check_output(
        ["git", "-C", str(root), "--no-optional-locks", "rev-parse", "HEAD"],
        text=True, env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")).strip()
    require(head == args.base, "Checkout HEAD differs from the reviewed baseline.")
    spec_raw = (inputs / "compact-path-arcs-metadata-assembly-spec.json").read_bytes()
    require(sha(spec_raw) == SPEC_SHA, "Assembly specification changed after review.")
    spec = json.loads(spec_raw)
    accepted_raw = (inputs / "compact-path-arcs-accepted-update.json").read_bytes()
    require(sha(accepted_raw) == ACCEPTED_SHA, "Root-accepted publisher input changed.")
    accepted = json.loads(accepted_raw)
    staged, before = {}, {}
    def prepare(name, raw):
        dest = root / name
        require(not Path(name).is_absolute() and dest.resolve().is_relative_to(root)
                and not dest.is_symlink(), "Invalid repository path: " + name)
        before[name] = dest.read_bytes() if dest.exists() else None
        staged[name] = raw
    for item in spec["document_replacements"]:
        raw = (inputs / item["input_file"]).read_bytes()
        require(len(raw) == item["bytes"] and sha(raw) == item["sha256"],
                "Reviewed document bytes differ: " + item["path"])
        prepare(item["path"], raw)
    note = spec["reference_note_update"]
    raw = (root / note["path"]).read_bytes()
    refs = json.loads(raw)
    require(encode(refs) == raw, "Reference JSON formatting changed.")
    proposed = copy.deepcopy(refs)
    target = proposed["nodes"][spec["action"]]
    require(target["note"] == note["expected_old"], "Arc reference-note baseline differs.")
    target["note"] = note["new"]
    prepare(note["path"], encode(proposed))
    milestones = json.loads((root / "blueprint/milestones.json").read_bytes())
    lock = json.loads((root / "blueprint/frozen.lock.json").read_bytes())
    rows = [n for n in milestones["nodes"] if n["id"] == spec["action"]]
    require(len(rows) == 1, "Expected exactly one arc action.")
    counts = Counter(n["status"] for n in milestones["nodes"])
    if rows[0]["status"] == "open":
        counts["open"] -= 1
        counts["proved"] += 1
    else:
        require(rows[0]["status"] == "proved" and rows[0]["evidence"] == accepted["evidence"],
                "Unexpected current arc status/evidence.")
    summary = (
        f'The active blueprint has **{len(milestones["nodes"])} actions and {lock["edges"]} arrows: '
        f'{counts["proved"]} Formalized, {counts["open"]} Open and '
        f'{counts["conditional"]} Conditional**.')
    pattern = re.compile(spec["current_count_updates"]["exact_single_fragment_pattern"])
    for name in spec["current_count_updates"]["paths"]:
        text = (root / name).read_bytes().decode()
        require(len(list(pattern.finditer(text))) == 1, "Expected one current count fragment: " + name)
        prepare(name, pattern.sub(lambda _: summary, text).encode())
    # Check every source snapshot before writing only to the external staging directory.
    for name, old in before.items():
        dest = root / name
        require((dest.read_bytes() if dest.exists() else None) == old,
                "Concurrent checkout change: " + name)
    out.mkdir(parents=True)
    patch, records = [], []
    for name, raw in staged.items():
        old = before[name]
        dest = out / "files" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        patch.extend(difflib.unified_diff(
            (old or b"").decode().splitlines(keepends=True),
            raw.decode().splitlines(keepends=True),
            fromfile=("a/" + name if old is not None else "/dev/null"),
            tofile="b/" + name))
        records.append({"path": name, "before_sha256": sha(old) if old is not None else None,
                        "after_sha256": sha(raw), "bytes": len(raw)})
    (out / "ancillary.patch").write_text("".join(patch))
    manifest = {"schema": "compact-path-arcs-ancillary-staging/v1", "status": "STAGED_NOT_APPLIED",
                "baseline_commit": head, "spec_sha256": SPEC_SHA,
                "accepted_update_sha256": ACCEPTED_SHA, "files": records,
                "predicted_counts": dict(counts), "checkout_mutated": False,
                "core_metadata_publisher_invoked": False,
                "next_step": "Root reviews/applies this ancillary patch and runs the existing reviewed target-only publisher, unchanged blueprint builder, then the independent integration comparison."}
    (out / "manifest.json").write_bytes(encode(manifest))
    print(json.dumps(manifest, indent=2))

if __name__ == "__main__":
    main()

