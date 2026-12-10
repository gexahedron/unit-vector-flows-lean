#!/usr/bin/env python3
"""Replay an independently reviewed native blueprint and publish exact bytes.

This owned controller is inert outside the bound GitHub push event. It performs
no Lean compilation and writes only the reviewed fourteen blueprint paths and
its owned runtime evidence on the already-claimed PR branch. It never writes
main. Publication uses an ordinary, non-force Git push after repeated leases.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import datetime as dt
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import subprocess
import sys
import tarfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/homotopy-end-breaking-preglue-20261210-158e49"
REF = "refs/heads/" + BRANCH
MAIN = "844de0b8beaa113bbe1dacbf871737da4f50b42b"
PUBLICATION_MAIN = "57721fb0fd8483fda57451baae12a994f5db7b20"
PUBLICATION_MAIN_TREE = "51ca66801e63b09e44e87cd326f98b4bbb79eade"
BASELINE = "2f85c29a094b0df8f9be089a619ea48edd1866dc"
BASELINE_TREE = "74f5a305bd340537a59aa10a74da3d89dc742c8e"
ACTIVATION_PARENT = "1b07f4f2b876f0cfc8ae1eb6a32af1f4415b96f6"
DOC = "docs/validation/homotopy-end-breaking-preglue-158e"
SELF = "tools/lean/homotopy_end_preglue_publish_158e49.py"
WORKFLOW = ".github/workflows/homotopy-end-preglue-publish-158e49.yml"
REQUEST = DOC + "/publication-request.json"
REVIEW_PREFIX = DOC + "/native-publication-review/"
PATTERNS = DOC + "/native-checkout-patterns.txt.gz"
PATTERNS_SHA = "e261442b88a74d2999eb3d42885e684fe9cb9780c9ec5774599df5263ce5e375"
PATTERNS_TEXT_SHA = "af51c531f7ce47afd9c216d6b254e20f9f13bcaa126a8cec333bcf5984278066"
PROMOTER = "tools/lean/homotopy_end_preglue_promote_158e49.py"
HELPER = "tools/lean/homotopy_end_preglue_blueprint_helpers_158e49.py"
PROMOTER_SHA = "9a2db88f8f7bbdae7f309a39c32ed30c5ff7ba6d2a0acf21f2a02ca520c94a0c"
HELPER_SHA = "c17fb8afa4779654ae6c424b31b8dee7d8b2b05114d71ae1132906b739168aff"
BUILDER = "blueprint/build.py"
TARGET = "continuation-homotopies--end-breaking-preglue"
KEPT = ["continuation-analysis--parameter-data",
        "cylindrical-test-curves--all-strip-regularity"]
OUTPUTS = {
    "README.md", "blueprint/README.md", "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json", "blueprint/atomic/decisions.json",
    "blueprint/frozen.json", "blueprint/frozen_layout.json",
    "blueprint/frozen.lock.json", "blueprint/evidence/complete-source-audit.json",
    "blueprint/evidence/homotopy-end-breaking-preglue-158e/before-promotion.json",
    "blueprint/evidence/homotopy-end-breaking-preglue-158e/acceptance.json",
    "blueprint/index.html", "blueprint/dependency_graph.svg",
    "blueprint/layout-audit.json",
}
REQUIRED_BASELINE_PINS = {
    PROMOTER, HELPER, BUILDER, "blueprint/template.html",
    "blueprint/archive_template.html", "blueprint/geometry.py",
    "blueprint/route_layout.py", "blueprint/arrow_geometry.py",
    "blueprint/organized_layout.py", "blueprint/layout_areas.json",
    "blueprint/math-references.json", "AGENTS.md", "lean-toolchain",
    "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py",
    "tools/lean/lean_gate.py", "tools/lean/local_ci.py", "tools/lean/provision.py",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf", PATTERNS,
}
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for name, value in pairs:
        require(name not in result, "Duplicate JSON key: " + name)
        result[name] = value
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda v: (_ for _ in ()).throw(ValueError(v)))


def dump(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def metadata(raw):
    return {"bytes": len(raw), "sha256": sha(raw), "git_blob": blob(raw)}


def relative(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Invalid relative path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and
            path.as_posix() == name and name != ".", "Unsafe path: " + name)
    return name


def valid_metadata(value):
    require(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"},
            "Unexpected file metadata")
    require(type(value["bytes"]) is int and 0 <= value["bytes"] < 100_000_000,
            "Invalid file size")
    require(isinstance(value["sha256"], str) and HEX64.fullmatch(value["sha256"]),
            "Invalid SHA256")
    require(isinstance(value["git_blob"], str) and HEX40.fullmatch(value["git_blob"]),
            "Invalid Git blob")


def checked_file(root, name, expected=None):
    path = root / relative(name)
    require(path.is_file() and not path.is_symlink() and
            path.resolve().is_relative_to(root.resolve()), "Missing/linked file: " + name)
    raw = path.read_bytes()
    if expected is not None:
        valid_metadata(expected)
        require(metadata(raw) == expected, "File bytes changed: " + name)
    return raw


def run(root, args, *, data=None):
    return subprocess.check_output(args, cwd=root, input=data)


def git(root, *args, data=None):
    return run(root, ["git", "-c", "core.hooksPath=/dev/null", *args], data=data)


def revision(root, expression):
    return git(root, "rev-parse", "--verify", expression).decode().strip()


def changed_paths(root):
    changed = set(git(root, "diff", "HEAD", "--name-only", "-z").decode().split("\0"))
    changed |= set(git(root, "ls-files", "--others", "--exclude-standard", "-z")
                   .decode().split("\0"))
    return changed - {""}


def publication_delta(root, evidence_prefix, expected):
    """List owned untracked files, including ignored files, only in one run directory."""
    require(re.fullmatch(re.escape(DOC) + r"/publication-\d+-\d+/", evidence_prefix),
            "Owned untracked scan must name one run-specific evidence directory")
    normal = changed_paths(root)
    # Git's ignored-only listing can omit a sparse ignored parent entirely.
    # Enumerate all untracked names only in this exact owned prefix instead.
    owned_untracked = set(git(root, "ls-files", "--others", "-z", "--", evidence_prefix)
                          .decode().split("\0")) - {""}
    require(all(name.startswith(evidence_prefix) for name in owned_untracked),
            "Owned untracked scan escaped its evidence directory")
    absent_from_ordinary = owned_untracked - normal
    actual = normal | owned_untracked
    return {"expected_paths": sorted(expected), "tracked_or_unignored_paths": sorted(normal),
            "owned_untracked_paths": sorted(owned_untracked),
            "owned_paths_missing_from_ordinary_scan": sorted(absent_from_ordinary),
            "actual_paths": sorted(actual),
            "missing_paths": sorted(expected - actual), "extra_paths": sorted(actual - expected)}


def git_bytes(root, revision_name, name):
    return git(root, "show", revision_name + ":" + relative(name))


def utcnow():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def iso_timestamp(value):
    require(isinstance(value, str), "Timestamp must be a string")
    result = dt.datetime.fromisoformat(value)
    require(result.utcoffset() == dt.timedelta(0), "Timestamp must retain UTC")
    return result


def remote_leases(root, publication_head, phase):
    lines = git(root, "ls-remote", "--refs", "origin", REF, "refs/heads/main").decode()
    values = {}
    for line in lines.splitlines():
        commit, ref = line.split("\t")
        require(ref not in values and HEX40.fullmatch(commit), "Malformed remote lease")
        values[ref] = commit
    require(values == {REF: publication_head, "refs/heads/main": PUBLICATION_MAIN},
            "Remote refs changed at " + phase)
    return {"phase": phase, "checked_at": utcnow(), "refs": values}


def check_main_advance(root, review):
    """Check the complete immutable main advance; preserve the native baseline."""
    require(review["schema"] == "homotopy-end-preglue-publication-main-advance-158e49/v1" and
            review["result"] == "pass", "Publication-main delta lacks reviewed acceptance")
    require(review["from_commit"] == MAIN and review["to_commit"] == PUBLICATION_MAIN,
            "Wrong publication-main delta endpoints")
    require(review["from_tree"] == revision(root, MAIN + "^{tree}") and
            review["to_tree"] == PUBLICATION_MAIN_TREE == revision(root, PUBLICATION_MAIN + "^{tree}"),
            "Publication-main tree differs from the reviewed immutable tree")
    git(root, "merge-base", "--is-ancestor", MAIN, PUBLICATION_MAIN)
    fields = git(root, "diff", "--no-ext-diff", "--no-renames", "--raw", "--abbrev=40", "-z",
                 MAIN, PUBLICATION_MAIN, "--").split(b"\0")
    require(fields[-1] == b"" and len(fields[:-1]) % 2 == 0, "Malformed complete Git delta")
    changes = []
    categories = Counter()
    for offset in range(0, len(fields) - 1, 2):
        header = fields[offset].decode().split()
        require(len(header) == 5 and header[:3] == [":000000", "100644", "0" * 40]
                and header[4] == "A" and HEX40.fullmatch(header[3]),
                "Publication-main advance modifies or removes an existing input")
        name = relative(fields[offset + 1].decode())
        if name.startswith("JainFirst/"):
            require(name.endswith(".lean"), "Unexpected added project input")
            categories["lean"] += 1
        elif name.startswith("blueprint/evidence/continuation-class-b88d/"):
            categories["unrelated_evidence"] += 1
        elif name.startswith("ci/lean/contributions/") and name.endswith(".json"):
            categories["unrelated_contribution"] += 1
        else:
            raise ValueError("Unexpected addition outside the reviewed peer contribution: " + name)
        changes.append({"path": name, "mode": "100644", "git_blob": header[3], "status": "A"})
    changes.sort(key=lambda entry: entry["path"])
    require(changes == review["changes"] and len(changes) == 198,
            "Complete actual publication-main delta differs from the pinned review")
    require(dict(categories) == {"lean": 16, "unrelated_evidence": 181, "unrelated_contribution": 1},
            "Unexpected reviewed peer-contribution scope")
    names = {entry["path"] for entry in changes}
    require(len(names) == 198, "Duplicate main-delta paths")
    baseline_names = set(git(root, "ls-tree", "-r", "--name-only", "-z", BASELINE)
                         .decode().split("\0")) - {""}
    require(not names & (baseline_names | OUTPUTS | REQUIRED_BASELINE_PINS),
            "Main advance collides with an accepted native/owned/protected input")
    owned_prefixes = (DOC + "/", "JainFirst/Unconditional/HomotopyEndBreakingPreglue/",
                      "blueprint/evidence/homotopy-end-breaking-preglue-158e/",
                      "tools/lean/homotopy_end_preglue", ".github/workflows/homotopy-end-preglue",
                      "ci/lean/contributions/homotopy")
    require(not any(name.startswith(owned_prefixes) for name in names),
            "Main advance enters an owned publication path")
    return {"from_commit": MAIN, "to_commit": PUBLICATION_MAIN,
            "to_tree": PUBLICATION_MAIN_TREE, "added_paths": 198,
            "categories": dict(categories), "existing_inputs_changed": 0,
            "native_baseline_preserved": BASELINE}


def json_value_span(text, start, keys):
    """Locate one JSON string value without reserializing the surrounding data."""
    decoder = json.JSONDecoder(object_pairs_hook=unique)
    def ws(index):
        while index < len(text) and text[index].isspace():
            index += 1
        return index
    index = ws(start)
    if not keys:
        return index, decoder.raw_decode(text, index)[1]
    require(text[index] == "{", "Expected JSON object while locating generated timestamp")
    index = ws(index + 1)
    while text[index] != "}":
        key, end = decoder.raw_decode(text, index)
        require(isinstance(key, str), "Invalid object key")
        index = ws(end)
        require(text[index] == ":", "Invalid object delimiter")
        index = ws(index + 1)
        if key == keys[0]:
            return json_value_span(text, index, keys[1:])
        index = ws(decoder.raw_decode(text, index)[1])
        if text[index] == ",":
            index = ws(index + 1)
        else:
            break
    raise ValueError("Missing JSON route: " + repr(keys))


def normalize_generated(raw, accepted_timestamp, started_at, completed_at):
    """Only copy the genuine original native build time into the replayed page."""
    accepted_time = iso_timestamp(accepted_timestamp)
    text = raw.decode("utf-8")
    marker = "const data = "
    require(text.count(marker) == 1, "Expected one embedded blueprint payload")
    start = text.index(marker) + len(marker)
    decoder = json.JSONDecoder(object_pairs_hook=unique)
    before, end = decoder.raw_decode(text, start)
    require(text[end] == ";", "Unexpected embedded payload delimiter")
    actual_timestamp = before["meta"]["generated"]
    replay_time = iso_timestamp(actual_timestamp)
    require(iso_timestamp(started_at) <= replay_time <= iso_timestamp(completed_at),
            "Builder generated timestamp is outside the actual execution interval")
    require(accepted_time <= replay_time, "Native timestamp is later than the replay")
    begin, finish = json_value_span(text, start, ("meta", "generated"))
    require(decode(text[begin:finish]) == actual_timestamp, "Timestamp locator mismatch")
    normalized = text[:begin] + json.dumps(accepted_timestamp) + text[finish:]
    after, _ = decoder.raw_decode(normalized, start)
    expected = copy.deepcopy(before)
    expected["meta"]["generated"] = accepted_timestamp
    require(after == expected, "Normalization changed another payload field")
    require(normalized[:begin] == text[:begin] and
            normalized[begin + len(json.dumps(accepted_timestamp)):] == text[finish:],
            "Normalization changed bytes outside the one timestamp value")
    return normalized.encode("utf-8"), {
        "field": "embedded blueprint data.meta.generated",
        "accepted_native_timestamp": accepted_timestamp,
        "actual_replay_timestamp": actual_timestamp,
        "raw_replay_index": metadata(raw),
        "normalized_index": metadata(normalized.encode("utf-8")),
        "only_one_json_value_replaced": True,
    }


def scope_checks(root, baseline, generated):
    for name in ("blueprint/milestones.json", "blueprint/atomic/catalogue.json"):
        before = decode(git_bytes(root, baseline, name))
        after = decode(generated[name])
        old_nodes = {n["id"]: n for n in before["nodes"]}
        new_nodes = {n["id"]: n for n in after["nodes"]}
        expected_count = 688 if name == "blueprint/milestones.json" else 1297
        require(len(old_nodes) == len(before["nodes"]) == expected_count, "Unexpected old node set")
        require(len(new_nodes) == len(after["nodes"]) == expected_count and
                [n["id"] for n in before["nodes"]] == [n["id"] for n in after["nodes"]],
                "An active action was added or removed")
        require(all(old_nodes[k] == new_nodes[k] for k in old_nodes if k != TARGET),
                "A peer action changed")
        old, new = old_nodes[TARGET], new_nodes[TARGET]
        require(old["status"] == "open" and new["status"] == "proved" and new["needs"] == KEPT,
                "Wrong target transition")
        require(old["statement"] == new["statement"] and old["assumptions"] == new["assumptions"],
                "Original target contract changed")
        old_rest, new_rest = copy.deepcopy(before), copy.deepcopy(after)
        del old_rest["nodes"], new_rest["nodes"]
        require(old_rest == new_rest, "Non-node mathematical metadata changed")
    header = re.compile(rb"<header\b[^>]*>.*?</header>", re.DOTALL)
    old_header = header.findall(git_bytes(root, baseline, "blueprint/index.html"))
    new_header = header.findall(generated["blueprint/index.html"])
    require(len(old_header) == len(new_header) == 1, "Expected one main header")
    legend = re.compile(rb'<div class="legend" aria-label="Node status">(.*?)</div>', re.DOTALL)
    old_legend = list(legend.finditer(old_header[0]))
    new_legend = list(legend.finditer(new_header[0]))
    require(len(old_legend) == len(new_legend) == 1, "Expected one existing status legend")
    def without_legend(raw, match):
        return raw[:match.start(1)] + b"LEGEND" + raw[match.end(1):]
    require(without_legend(old_header[0], old_legend[0]) ==
            without_legend(new_header[0], new_legend[0]),
            "Header title/navigation/controls or non-legend content changed")
    active = decode(generated["blueprint/milestones.json"])["nodes"]
    status_counts = Counter(node["status"] for node in active)
    require(dict(status_counts) == {"proved": 606, "open": 78, "conditional": 4},
            "Wrong accepted status counts")
    labels = [("proved", "Formalized"), ("partial", "Partial"),
              ("open", "Open"), ("conditional", "Conditional")]
    lines = [f'    <span><i class="key {status}"></i>{label} ({status_counts[status]})</span>'
             for status, label in labels if status_counts[status]]
    nodes = {node["id"]: node for node in active}
    frontier = sum(node["status"] == "open" and all(nodes[k]["status"] == "proved"
                   for k in node["needs"]) for node in active)
    if frontier:
        lines.append('    <span><i class="key inputs-formalized"></i>'
                     f'Open with formalized inputs ({frontier})</span>')
    require(new_legend[0].group(1) == ("\n" + "\n".join(lines) + "\n  ").encode(),
            "Status legend differs from the unchanged builder's exact count rendering")


def output_packet(outputs):
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w", format=tarfile.USTAR_FORMAT) as archive:
        for name, raw in sorted(outputs.items()):
            item = tarfile.TarInfo(name)
            item.size, item.mode, item.mtime = len(raw), 0o644, 0
            item.uid = item.gid = 0
            item.uname = item.gname = ""
            archive.addfile(item, io.BytesIO(raw))
    return gzip.compress(buffer.getvalue(), mtime=0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--publication-head", required=True)
    args = parser.parse_args()
    root = args.repo.resolve()
    head = args.publication_head
    require(sys.flags.optimize == 0, "Python optimization is forbidden")
    require(HEX40.fullmatch(head), "Publication head must be an immutable commit")
    require(os.environ.get("GITHUB_ACTIONS") == "true" and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
            os.environ.get("GITHUB_REF") == REF and os.environ.get("GITHUB_SHA") == head,
            "This controller requires the exact owned GitHub push event")
    event = decode(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    require(event["after"] == head and event["ref"] == REF and not event.get("deleted"),
            "Push event does not bind the publication head")
    require(revision(root, "HEAD") == head and not changed_paths(root),
            "Publication checkout is not the clean bound head")
    remote = git(root, "remote", "get-url", "origin").decode().strip()
    require(remote in {"https://github.com/" + REPOSITORY,
                       "https://github.com/" + REPOSITORY + ".git"}, "Unexpected push remote")
    require(git(root, "remote", "get-url", "--push", "origin").decode().strip() == remote,
            "Fetch and push remotes differ")

    request_raw = checked_file(root, REQUEST)
    require(len(request_raw) < 250_000, "Publication request is too large")
    request = decode(request_raw)
    require(request["schema"] == "homotopy-end-preglue-native-output-publication-158e49/v1" and
            request["status"] == "independently-reviewed-native-output-ready-to-publish",
            "Request lacks explicit independent native-output acceptance")
    require(request["main_baseline"] == MAIN, "Current-main review binding changed")
    require(request["publication_main"] == PUBLICATION_MAIN,
            "Publication lease must bind the separately reviewed main advance")
    baseline = request["native_baseline"]
    require(baseline == BASELINE and request["native_baseline_tree"] == BASELINE_TREE,
            "Native baseline is not the exact reviewed integration commit")
    require(request["activation_parent"] == ACTIVATION_PARENT,
            "Retry request must retain the actual failed activation in its history")
    require(git(root, "show", "-s", "--format=%P", head).decode().strip() == ACTIVATION_PARENT,
            "Retry activation must be a direct single-parent child of the failed activation")
    require(git(root, "show", "-s", "--format=%P", ACTIVATION_PARENT).decode().strip() == baseline,
            "Failed activation no longer has the exact native baseline as its parent")
    git(root, "merge-base", "--is-ancestor", baseline, head)
    require(revision(root, baseline + "^{tree}") == request["native_baseline_tree"],
            "Native baseline tree changed")
    git(root, "merge-base", "--is-ancestor", MAIN, baseline)
    git(root, "merge-base", "--is-ancestor", "cda7a7237376afe0c9ca91a9e97f84cacd612b05", baseline)

    controls = request["publisher_controls"]
    require(set(controls) == {SELF, WORKFLOW}, "Unexpected publication controls")
    for name, expected in controls.items():
        checked_file(root, name, expected)
    require(Path(__file__).resolve() == (root / SELF).resolve(), "Wrong executing publisher path")
    activation = request["activation_files"]
    require(REQUEST not in activation and activation, "Invalid activation file list")
    for name, expected in activation.items():
        relative(name)
        require(name in {SELF, WORKFLOW} or name.startswith(REVIEW_PREFIX),
                "Activation changes an unowned input")
        checked_file(root, name, expected)
    actual_delta = set(git(root, "diff", "--name-only", "-z", baseline, head).decode().split("\0")) - {""}
    require(actual_delta == set(activation) | {REQUEST}, "Activation delta is not exactly bound")
    advance_binding = request["publication_main_review"]
    require(set(advance_binding) == {"path", "metadata"} and
            advance_binding["path"].startswith(REVIEW_PREFIX) and
            advance_binding["path"] in activation, "Main-advance review is not bound in activation")
    advance_raw = checked_file(root, advance_binding["path"], advance_binding["metadata"])
    main_advance = check_main_advance(root, decode(advance_raw))
    native_review = request["native_output_review"]
    require(set(native_review) == {"path", "metadata"} and
            native_review["path"].startswith(REVIEW_PREFIX) and
            native_review["path"] in activation, "Native review must be newly bound in activation")
    review_raw = checked_file(root, native_review["path"], native_review["metadata"])
    review = decode(review_raw)
    require(review["schema"] == "homotopy-end-preglue-independent-native-output-review-158e49/v1" and
            review["result"] == "pass" and review["native_baseline"] == baseline and
            review["main_baseline"] == MAIN, "Independent native review does not accept this baseline")

    expected_outputs = request["output_files"]
    require(set(expected_outputs) == OUTPUTS and len(OUTPUTS) == 14, "Wrong native output scope")
    require(review["output_files"] == expected_outputs and
            review["index_generated"] == request["native_generated"],
            "Output hashes/timestamp differ from independent native acceptance")
    for expected in expected_outputs.values():
        valid_metadata(expected)
    pins = request["baseline_inputs"]
    require(REQUIRED_BASELINE_PINS == set(pins), "Wrong baseline/controller pin set")
    for name, expected in pins.items():
        relative(name)
        valid_metadata(expected)
        require(metadata(git_bytes(root, baseline, name)) == expected and
                metadata(git_bytes(root, head, name)) == expected,
                "Baseline input changed: " + name)
    require(pins[PROMOTER]["sha256"] == PROMOTER_SHA and pins[HELPER]["sha256"] == HELPER_SHA,
            "Reviewed scoped controller changed")

    run_id = os.environ["GITHUB_RUN_ID"]
    attempt = os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdigit() and attempt.isdigit(), "Invalid provider run identity")
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    work = temp / ("homotopy-publish-158e49-" + run_id + "-" + attempt)
    require(not work.exists(), "Runtime directory already exists")
    work.mkdir()
    output_dir = work / "evidence"
    output_dir.mkdir()
    leases = [remote_leases(root, head, "before-replay")]
    pattern_raw = git_bytes(root, baseline, PATTERNS)
    require(sha(pattern_raw) == PATTERNS_SHA, "Native hydration gzip changed")
    patterns = gzip.decompress(pattern_raw)
    require(sha(patterns) == PATTERNS_TEXT_SHA, "Native hydration patterns changed")
    pattern_text = patterns.decode()
    require(all(line.startswith("/") and ".." not in PurePosixPath(line).parts
                for line in pattern_text.splitlines()), "Unsafe native hydration patterns")
    git(root, "sparse-checkout", "set", "--no-cone", "--stdin",
        data=patterns + ("/" + WORKFLOW + "\n").encode())
    require(not changed_paths(root), "Hydration changed tracked publication bytes")
    replay = work / "replay"
    git(root, "worktree", "add", "--detach", "--no-checkout", str(replay), baseline)
    git(replay, "sparse-checkout", "init", "--no-cone")
    git(replay, "sparse-checkout", "set", "--no-cone", "--stdin", data=patterns)
    git(replay, "checkout", "--detach", baseline)
    require(revision(replay, "HEAD") == baseline and not changed_paths(replay),
            "Replay worktree is not the exact clean native baseline")
    for name, expected in pins.items():
        checked_file(replay, name, expected)

    command_records = []
    child_env = os.environ.copy()
    child_env["PYTHONDONTWRITEBYTECODE"] = "1"
    for key in ("GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN"):
        child_env.pop(key, None)
    for label, command in (
        ("promoter", [sys.executable, "-B", PROMOTER, "--baseline", baseline,
                      "--main-baseline", MAIN, "--apply"]),
        ("builder", [sys.executable, "-B", BUILDER]),
    ):
        started = utcnow()
        result = subprocess.run(command, cwd=replay, env=child_env, capture_output=True)
        completed = utcnow()
        (output_dir / (label + ".stdout")).write_bytes(result.stdout)
        (output_dir / (label + ".stderr")).write_bytes(result.stderr)
        record = {"label": label, "argv": command, "started_at": started,
                  "completed_at": completed, "exit_code": result.returncode,
                  "stdout": metadata(result.stdout), "stderr": metadata(result.stderr)}
        command_records.append(record)
        (output_dir / "commands.json").write_bytes(dump(command_records))
        require(result.returncode == 0, "Pinned " + label + " failed; runtime logs preserved")
    require(changed_paths(replay) == OUTPUTS, "Replay wrote outside the fourteen native outputs")

    raw_index = checked_file(replay, "blueprint/index.html")
    builder_record = command_records[-1]
    normalized_index, normalization = normalize_generated(
        raw_index, request["native_generated"], builder_record["started_at"], builder_record["completed_at"])
    (replay / "blueprint/index.html").write_bytes(normalized_index)
    generated = {name: checked_file(replay, name, expected_outputs[name]) for name in sorted(OUTPUTS)}
    scope_checks(root, baseline, generated)
    for name, expected in pins.items():
        checked_file(replay, name, expected)
    leases.append(remote_leases(root, head, "after-exact-output-review"))

    evidence_prefix = DOC + "/publication-" + run_id + "-" + attempt + "/"
    require(not git(root, "ls-tree", "-r", "--name-only", head, "--", evidence_prefix),
            "Publication evidence destination already exists")
    (output_dir / "request.json").write_bytes(request_raw)
    (output_dir / "raw-replay-index.html.gz").write_bytes(gzip.compress(raw_index, mtime=0))
    packet = output_packet(generated)
    (output_dir / "reviewed-output-packet.tar.gz").write_bytes(packet)
    (output_dir / "output-manifest.json").write_bytes(dump(expected_outputs))
    (output_dir / "timestamp-normalization.json").write_bytes(dump(normalization))
    evidence_files = {path.name: metadata(path.read_bytes()) for path in sorted(output_dir.iterdir())}
    receipt = {
        "schema": "homotopy-end-preglue-native-output-publication-receipt-158e49/v1",
        "status": "exact-native-outputs-replayed-and-staged-for-ordinary-pr-branch-push",
        "repository": REPOSITORY, "branch": BRANCH, "publication_parent": head,
        "activation_parent": ACTIVATION_PARENT,
        "native_baseline": baseline, "native_baseline_tree": request["native_baseline_tree"],
        "main_baseline": MAIN, "publication_main": PUBLICATION_MAIN,
        "publication_main_review": advance_binding, "verified_main_advance": main_advance,
        "run_id": int(run_id), "run_attempt": int(attempt),
        "workflow": WORKFLOW, "request": {"path": REQUEST, **metadata(request_raw)},
        "publisher_controls": controls, "baseline_inputs": pins,
        "native_output_review": native_review, "output_files": expected_outputs,
        "timestamp_normalization": normalization, "commands": command_records,
        "runtime": {"python": sys.version, "platform": platform.platform()},
        "leases": leases, "evidence_files": evidence_files,
        "boundary": "The actual pinned promoter and common blueprint builder ran at the exact native baseline. Only the replayed page's generated-time string was replaced by the genuine accepted native timestamp; every resulting byte of all fourteen files matches the independent native acceptance. No Lean command ran. The original proof/compiler acceptance remains as previously recorded. This pre-commit receipt does not claim publication; the later Git commit and provider log bind the successful ordinary branch push. No main update is performed.",
    }
    (output_dir / "receipt.json").write_bytes(dump(receipt))
    expected_evidence_names = {
        "promoter.stdout", "promoter.stderr", "builder.stdout", "builder.stderr",
        "commands.json", "request.json", "raw-replay-index.html.gz",
        "reviewed-output-packet.tar.gz", "output-manifest.json",
        "timestamp-normalization.json", "receipt.json",
    }
    require({path.name for path in output_dir.iterdir()} == expected_evidence_names,
            "Unexpected file in the owned runtime evidence directory")
    require(not changed_paths(root), "Publication checkout changed during replay")
    for name, raw in generated.items():
        destination = root / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        require(not destination.is_symlink(), "Linked publication destination")
        destination.write_bytes(raw)
    for path in sorted(output_dir.iterdir()):
        destination = root / evidence_prefix / path.name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(path.read_bytes())
    evidence_paths = {evidence_prefix + p.name for p in output_dir.iterdir()}
    allowed_changes = OUTPUTS | evidence_paths
    delta = publication_delta(root, evidence_prefix, allowed_changes)
    diagnostic = {"schema": "homotopy-end-preglue-publication-delta-158e49/v1",
                  "publication_head": head, "activation_parent": ACTIVATION_PARENT,
                  "evidence_prefix": evidence_prefix, "run_id": int(run_id),
                  "run_attempt": int(attempt), **delta}
    (work / "publication-delta-diagnostic.json").write_bytes(dump(diagnostic))
    print(json.dumps({"phase": "before-staging", "expected_paths": len(allowed_changes),
                      "tracked_or_unignored_paths": len(delta["tracked_or_unignored_paths"]),
                      "owned_untracked_paths_including_ignored": len(delta["owned_untracked_paths"]),
                      "owned_paths_missing_from_ordinary_scan": len(delta["owned_paths_missing_from_ordinary_scan"]),
                      "missing_paths": delta["missing_paths"], "extra_paths": delta["extra_paths"]}),
          flush=True)
    require(not delta["missing_paths"] and not delta["extra_paths"],
            "Unexpected publication checkout delta; exact missing/extra diagnostics preserved")
    receipt["publication_delta_diagnostic"] = diagnostic
    receipt["owned_untracked_evidence_handling"] = (
        "The tracked repository ignore rule excludes new docs/validation evidence. "
        "Untracked files, including ignored files, were enumerated only under this exact new owned run directory; "
        "their union with ordinary changes equals the fourteen outputs and eleven "
        "explicit evidence paths. Only those exact byte-verified evidence paths are force-added.")
    (output_dir / "receipt.json").write_bytes(dump(receipt))
    (root / evidence_prefix / "receipt.json").write_bytes(dump(receipt))
    evidence_bytes = {evidence_prefix + name: checked_file(output_dir, name)
                      for name in sorted(expected_evidence_names)}
    for name, raw in evidence_bytes.items():
        checked_file(root, name, metadata(raw))
    final_delta = publication_delta(root, evidence_prefix, allowed_changes)
    require(not final_delta["missing_paths"] and not final_delta["extra_paths"],
            "Publication paths changed after evidence sealing")
    remote_leases(root, head, "before-local-commit")
    git(root, "add", "--", *sorted(OUTPUTS))
    git(root, "add", "--force", "--", *sorted(evidence_paths))
    staged_paths = set(git(root, "diff", "--cached", "--name-only", "-z").decode().split("\0")) - {""}
    require(staged_paths == allowed_changes, "Unexpected staged publication delta")
    for name, raw in generated.items():
        require(git(root, "show", ":" + name) == raw, "Staged native output changed")
    for name, raw in evidence_bytes.items():
        require(git(root, "show", ":" + name) == raw, "Staged owned evidence changed")
    git(root, "-c", "user.name=github-actions[bot]", "-c",
        "user.email=41898282+github-actions[bot]@users.noreply.github.com", "commit", "-m",
        "Publish independently reviewed homotopy end-preglue blueprint (158e49)")
    published = revision(root, "HEAD")
    require(git(root, "show", "-s", "--format=%P", published).decode().strip() == head,
            "Publication commit has the wrong parent")
    require(not changed_paths(root), "Publication commit left a dirty checkout")
    actual_commit_paths = set(git(root, "diff", "--name-only", "-z", head, published).decode().split("\0")) - {""}
    require(actual_commit_paths == allowed_changes, "Publication commit changed unexpected paths")
    for name, expected in expected_outputs.items():
        require(metadata(git_bytes(root, published, name)) == expected,
                "Committed output differs from native acceptance")
    for name, raw in evidence_bytes.items():
        require(metadata(git_bytes(root, published, name)) == metadata(raw),
                "Committed owned evidence differs from the sealed runtime bytes")
    last_lease = remote_leases(root, head, "immediately-before-push")
    push = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "push", "--porcelain",
                           "origin", "HEAD:" + REF], cwd=root, capture_output=True)
    (work / "push.stdout").write_bytes(push.stdout)
    (work / "push.stderr").write_bytes(push.stderr)
    require(push.returncode == 0, "Ordinary push failed; no force push or retry is permitted")
    remote_after = git(root, "ls-remote", "--refs", "origin", REF).decode().strip()
    require(remote_after == published + "\t" + REF, "Remote publication readback differs")
    result = {"schema": "homotopy-end-preglue-publication-result-158e49/v1",
              "status": "published", "published_commit": published,
              "publication_parent": head, "branch": BRANCH, "run_id": int(run_id),
              "main_baseline": MAIN, "publication_main": PUBLICATION_MAIN,
              "run_attempt": int(attempt), "immediately_before_push": last_lease,
              "output_files": expected_outputs, "evidence_prefix": evidence_prefix,
              "receipt": metadata((output_dir / "receipt.json").read_bytes()),
              "push_stdout": metadata(push.stdout), "push_stderr": metadata(push.stderr)}
    (work / "publication-result.json").write_bytes(dump(result))
    print(json.dumps(result, sort_keys=True))
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            stream.write("published_commit=" + published + "\n")


if __name__ == "__main__":
    main()
