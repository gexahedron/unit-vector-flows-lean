#!/usr/bin/env python3
"""Build a pinned, independently reviewed metadata candidate and export blobs only.

The separately pinned generator owns the mathematical metadata migration.
This controller checks exact inputs and outputs, runs preparation without token
environment variables, and permits only POST /git/blobs during final export.
It never invokes Lean or changes Git trees, commits, refs, PRs or statuses.
"""
from __future__ import annotations

import argparse
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import time

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/identity-face-blueprint-export-20261210-969b"
ACTION = "continuation-homotopies--identity-face-count"
ACCEPTED_SOURCE = "d986ec3fb394e3b036dbe4626cebcf8cc6808ec0"
SELF = ".github/scripts/identity-face-blueprint-export-969b.py"
WORKFLOW = ".github/workflows/identity-face-blueprint-export-969b.yml"
CONTROL = "ci/lean/identity-face-blueprint-export-969b.json"
GENERATOR = "ci/lean/identity-face-blueprint-export-969b/promote_identity_count.py"
QUALIFICATION = "ci/lean/identity-face-blueprint-export-969b/current-input-qualification.json"
ROUTER = "ci/lean/identity-face-blueprint-export-969b/selective_identity_routes.py"
HELPER_PATHS = {SELF, WORKFLOW, CONTROL, GENERATOR, QUALIFICATION, ROUTER}
ACCEPTANCE = (
    "docs/validation/identity-face-count-969b/merge-validation-20261210/acceptance.json"
)
SCHEMA = "identity-face-blueprint-export-969b/v1"
MAX_JSON = 32 * 1024**2
MAX_OUTPUT = 64 * 1024**2
MAX_OUTPUT_TOTAL = 128 * 1024**2
MAX_SOURCE_FILE = 512 * 1024**2
MAX_SOURCE_TOTAL = 12 * 1024**3
MAX_TRACKED_FILES = 50000
MIN_OUTPUTS = {
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json",
    "blueprint/atomic/manifest.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/frozen.json",
    "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json",
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
}
BUILDER_PINS = {
    "AGENTS.md",
    "blueprint/build.py",
    "blueprint/template.html",
    "blueprint/organized_layout.py",
    "blueprint/geometry.py",
    "blueprint/arrow_geometry.py",
    "blueprint/route_layout.py",
    "blueprint/arrow-style-fixtures.json",
    "blueprint/layout_areas.json",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result


def bad_constant(value):
    raise ValueError("Nonfinite JSON constant: " + value)


def decode(raw):
    require(len(raw) <= MAX_JSON, "JSON exceeds its size bound")
    return json.loads(raw, object_pairs_hook=unique, parse_constant=bad_constant)


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def oid(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def record(raw):
    return {"bytes": len(raw), "sha256": sha(raw), "git_blob": oid(raw)}


def hexadecimal(value, size):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(size) + "}", value)


def relative(name):
    require(isinstance(name, str) and name and "\0" not in name and "\\" not in name,
            "Invalid path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and "." not in p.parts
            and p.as_posix() == name and name != ".", "Unsafe relative path")
    return name


def plain(root, name, maximum=MAX_SOURCE_FILE):
    path = root / relative(name)
    require(path.resolve().is_relative_to(root.resolve()), "File escapes its root")
    for part in (path, *path.parents):
        require(not part.is_symlink(), "Symbolic links are not allowed")
        if part == root:
            break
    info = path.stat()
    require(stat.S_ISREG(info.st_mode) and info.st_size <= maximum,
            "Missing, oversized or nonregular file: " + name)
    return path


def file_record(path, maximum=MAX_SOURCE_FILE):
    before = path.stat()
    require(stat.S_ISREG(before.st_mode) and before.st_size <= maximum,
            "Invalid file while hashing")
    h, g = hashlib.sha256(), hashlib.sha1()
    g.update(b"blob " + str(before.st_size).encode() + b"\0")
    count = 0
    with path.open("rb") as stream:
        while raw := stream.read(1024**2):
            count += len(raw)
            require(count <= before.st_size, "File grew while hashing")
            h.update(raw)
            g.update(raw)
    after = path.stat()
    require(count == before.st_size == after.st_size
            and before.st_mtime_ns == after.st_mtime_ns, "File changed while hashing")
    return {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}


def git(repo, *arguments):
    return subprocess.check_output(
        ["git", *arguments], cwd=repo, stderr=subprocess.PIPE,
        env=dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0"),
    )


def git_tree(repo, commit):
    result = {}
    for entry in git(repo, "ls-tree", "-r", "-z", "--full-tree", commit).split(b"\0"):
        if not entry:
            continue
        header, name = entry.split(b"\t", 1)
        mode, kind, object_id = header.decode().split()
        name = relative(name.decode())
        require(name not in result and kind == "blob" and mode in {"100644", "100755"}
                and hexadecimal(object_id, 40), "Unsupported tracked tree entry")
        result[name] = {"mode": mode, "git_blob": object_id}
    require(0 < len(result) <= MAX_TRACKED_FILES, "Unexpected tracked file count")
    return result


def refs_digest(repo):
    return sha(git(repo, "for-each-ref", "--format=%(refname)%00%(objectname)"))


def working_paths(repo):
    require(not git(repo, "diff", "--cached", "--name-only", "-z", "HEAD"),
            "The controller may not stage source changes")
    paths = {
        p.decode() for p in git(repo, "diff", "--name-only", "--no-renames", "-z", "HEAD").split(b"\0")
        if p
    }
    for flags in (("--others", "--exclude-standard"), ("--others", "--ignored", "--exclude-standard")):
        paths.update(
            p.decode() for p in git(repo, "ls-files", "-z", *flags).split(b"\0") if p
        )
    return paths


def snapshot(repo, tracked):
    result, total = {}, 0
    for name, entry in sorted(tracked.items()):
        path = plain(repo, name)
        item = file_record(path)
        require(item["git_blob"] == entry["git_blob"], "Checkout differs from source Git object: " + name)
        require(bool(path.stat().st_mode & 0o111) == (entry["mode"] == "100755"),
                "Tracked executable mode differs: " + name)
        total += item["bytes"]
        require(total <= MAX_SOURCE_TOTAL, "Source snapshot exceeds its total bound")
        result[name] = {**entry, **item}
    return result


def env_identity(helper):
    head = git(helper, "rev-parse", "HEAD").decode().strip()
    expected_ref = "refs/heads/" + BRANCH
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the reviewed push event is supported")
    require(os.environ.get("GITHUB_REF") == expected_ref, "Wrong helper branch")
    require(os.environ.get("GITHUB_SHA") == head, "Helper checkout differs from the event")
    require(os.environ.get("GITHUB_WORKFLOW_SHA") == head, "Workflow differs from the event")
    require(os.environ.get("GITHUB_WORKFLOW_REF")
            == REPOSITORY + "/" + WORKFLOW + "@" + expected_ref, "Wrong workflow reference")
    require(not working_paths(helper), "Helper working tree is not clean")
    return {
        "helper_commit": head,
        "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "repository": REPOSITORY,
        "helper_branch": BRANCH,
        "workflow": WORKFLOW,
    }


def require_hash_record(item):
    require(set(item) == {"bytes", "sha256", "git_blob"}
            and type(item["bytes"]) is int and 0 <= item["bytes"] <= MAX_OUTPUT
            and hexadecimal(item["sha256"], 64) and hexadecimal(item["git_blob"], 40),
            "Invalid hash record")


def request(helper):
    raw = plain(helper, CONTROL, 1024**2).read_bytes()
    data = decode(raw)
    require(set(data) == {
        "schema", "enabled", "repository", "branch", "source", "accepted",
        "inputs", "builder_inputs", "outputs", "receipt_path",
    }, "Unexpected control fields")
    require(data["schema"] == SCHEMA and data["enabled"] is True,
            "Control is disabled or has the wrong schema")
    require(data["repository"] == REPOSITORY and data["branch"] == BRANCH,
            "Wrong publication ownership")
    require(set(data["source"]) == {"commit", "tree"}
            and all(hexadecimal(x, 40) for x in data["source"].values()), "Invalid source pin")
    require(set(data["inputs"]) == {SELF, WORKFLOW, GENERATOR, QUALIFICATION, ROUTER},
            "Helper input scope differs")
    for path, expected in data["inputs"].items():
        require_hash_record(expected)
        actual = file_record(plain(helper, path, MAX_OUTPUT), MAX_OUTPUT)
        require(actual == expected, "Pinned helper input differs: " + path)
        require(git(helper, "rev-parse", "HEAD:" + path).decode().strip() == actual["git_blob"],
                "Helper input differs from committed bytes")
    require(data["accepted"]["path"] == ACCEPTANCE
            and set(data["accepted"]) == {"path", "bytes", "sha256", "git_blob"},
            "Wrong accepted proof record")
    require_hash_record({k: v for k, v in data["accepted"].items() if k != "path"})
    require(BUILDER_PINS <= set(data["builder_inputs"]), "Builder/routing/header pins are incomplete")
    for path, expected in data["builder_inputs"].items():
        relative(path)
        require(path == "AGENTS.md" or path.startswith("blueprint/"), "Unexpected builder pin")
        require_hash_record(expected)
    receipt = relative(data["receipt_path"])
    require(re.fullmatch(
        r"docs/validation/identity-face-count-969b/blueprint-promotion-[a-z0-9-]+/accepted-migration\.json",
        receipt,
    ), "Receipt is outside the owned evidence directory")
    paths = set(data["outputs"])
    require(MIN_OUTPUTS | {receipt} <= paths
            <= MIN_OUTPUTS | {"blueprint/layout-audit.json", receipt},
            "Output path scope differs from the reviewed metadata/render scope")
    require(11 <= len(paths) <= 12, "Unexpected output count")
    for path, expected in data["outputs"].items():
        relative(path)
        mode = expected["comparison"]
        require(mode == ("html-generated-time-only" if path == "blueprint/index.html" else "exact"),
                "Only index.html may normalize its single generated-time token")
        fields = {"comparison", "bytes", "sha256", "git_blob"}
        if mode == "html-generated-time-only":
            fields |= {"normalized_bytes", "normalized_sha256"}
        require(set(expected) == fields, "Unexpected output record fields")
        require_hash_record({k: expected[k] for k in ("bytes", "sha256", "git_blob")})
        if mode == "html-generated-time-only":
            require(type(expected["normalized_bytes"]) is int
                    and 0 < expected["normalized_bytes"] <= MAX_OUTPUT
                    and hexadecimal(expected["normalized_sha256"], 64),
                    "Invalid timestamp-normalized output hash")
    return data, raw


def context(helper, source, data, raw):
    identity = env_identity(helper)
    head = data["source"]["commit"]
    require(git(source, "rev-parse", "HEAD").decode().strip() == head
            and git(source, "rev-parse", "HEAD^{tree}").decode().strip() == data["source"]["tree"],
            "Source checkout is not the exact reviewed main")
    source_tree = git_tree(source, head)
    helper_tree = git_tree(helper, identity["helper_commit"])
    differences = {
        path for path in source_tree.keys() | helper_tree.keys()
        if source_tree.get(path) != helper_tree.get(path)
    }
    require(differences == HELPER_PATHS, "Helper branch differs from source outside its six owned files")
    require(all(path not in source_tree and helper_tree[path]["mode"] == "100644"
                for path in HELPER_PATHS), "Helper files must be additive, regular and nonexecutable")
    for path, expected in data["builder_inputs"].items():
        require(file_record(plain(source, path, MAX_OUTPUT), MAX_OUTPUT) == expected
                and source_tree[path]["git_blob"] == expected["git_blob"],
                "Pinned builder/routing/header input differs: " + path)
    accepted_raw = plain(source, ACCEPTANCE, MAX_JSON).read_bytes()
    require(record(accepted_raw) == {k: v for k, v in data["accepted"].items() if k != "path"},
            "Accepted proof record differs")
    accepted = decode(accepted_raw)
    require(accepted["status"] == "accepted-source-and-original-contract"
            and accepted["action"] == ACTION and accepted["compiled_source"] == ACCEPTED_SOURCE
            and (accepted["run"], accepted["attempt"], accepted["successful_round"])
            == (48574458136, 1, 3), "Original accepted proof identity differs")
    qualification = decode(plain(helper, QUALIFICATION, MAX_JSON).read_bytes())
    require(qualification["current_main"] == head
            and qualification["current_tree"] == data["source"]["tree"]
            and qualification["accepted_compiled_source"] == ACCEPTED_SOURCE
            and qualification["owned_sources_match_accepted_d986"] is True,
            "Current-source qualification differs")
    require(len(accepted["owned_sources"]) == 13, "Accepted contribution scope differs")
    for item in accepted["owned_sources"].values():
        path = item["path"]
        require(path.startswith("JainFirst/Unconditional/ContinuationIdentityFace/")
                and source_tree[path]["git_blob"] == item["git_blob"],
                "An accepted owned proof source changed")
        actual = file_record(plain(source, path))
        require(actual["git_blob"] == item["git_blob"] and actual["sha256"] == item["sha256"],
                "Owned proof source bytes differ")
    for path, pin in qualification["configuration"].items():
        require(source_tree[path]["git_blob"] == pin["git_blob"], "Common Lean configuration changed")
    pin = qualification["contribution"]
    require(source_tree[pin["path"]]["git_blob"] == pin["git_blob"], "Lean contribution changed")
    for path, key in (
        ("JainFirst", "jainfirst"), ("JainFirst/Unconditional", "unconditional"),
        ("tools", "tools"), ("ci", "ci"),
    ):
        require(git(source, "rev-parse", head + ":" + path).decode().strip()
                == qualification["tree_equality"][key]["after_tree"], "Qualified input tree changed")
    return {
        **identity,
        "source_commit": head, "source_tree": data["source"]["tree"],
        "control": record(raw), "helper_inputs": data["inputs"],
        "accepted_proof_source": ACCEPTED_SOURCE,
        "accepted_run": {"id": 48574458136, "attempt": 1, "round": 3},
        "source_refs_sha256": refs_digest(source),
        "helper_refs_sha256": refs_digest(helper),
    }, source_tree


def workspace(create=False):
    base = Path(os.environ["RUNNER_TEMP"])
    require(base.is_absolute() and base.is_dir() and not base.is_symlink(),
            "Missing hosted temporary directory")
    path = base / (
        "identity-face-blueprint-export-969b-" + os.environ["GITHUB_RUN_ID"]
        + "-" + os.environ["GITHUB_RUN_ATTEMPT"]
    )
    if create:
        path.mkdir(mode=0o700, exist_ok=False)
    require(path.is_dir() and not path.is_symlink(), "Missing or linked evidence directory")
    return path


def json_member_span(text, start, wanted):
    decoder = json.JSONDecoder(object_pairs_hook=unique, parse_constant=bad_constant)
    def skip(i):
        while i < len(text) and text[i].isspace():
            i += 1
        return i
    i = skip(start)
    require(text[i] == "{", "JSON route does not enter an object")
    i, found, seen = skip(i + 1), None, set()
    while text[i] != "}":
        name, end = decoder.raw_decode(text, i)
        require(isinstance(name, str) and name not in seen, "Duplicate/nonstring JSON member")
        seen.add(name)
        i = skip(end)
        require(text[i] == ":", "Invalid JSON member separator")
        begin = skip(i + 1)
        _, end = decoder.raw_decode(text, begin)
        if name == wanted:
            found = (begin, end)
        i = skip(end)
        if text[i] == ",":
            i = skip(i + 1)
        else:
            require(text[i] == "}", "Invalid JSON object terminator")
    require(found is not None, "Missing requested JSON member")
    return found


def normalized_html(raw):
    text = raw.decode("utf-8")
    marker = "const data = "
    require(text.count(marker) == 1, "Unexpected blueprint JSON payload marker")
    start = text.index(marker) + len(marker)
    decoder = json.JSONDecoder(object_pairs_hook=unique, parse_constant=bad_constant)
    payload, _ = decoder.raw_decode(text, start)
    generated = payload["meta"]["generated"]
    require(isinstance(generated, str)
            and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d{1,6})?\+00:00", generated),
            "Unexpected generated UTC timestamp")
    datetime.datetime.fromisoformat(generated)
    meta_start, _ = json_member_span(text, start, "meta")
    begin, end = json_member_span(text, meta_start, "generated")
    require(json.loads(text[begin:end]) == generated, "Wrong generated-time JSON span")
    normalized = (text[:begin] + '"__HOSTED_BUILD_TIMESTAMP__"' + text[end:]).encode("utf-8")
    return normalized, generated


def check_outputs(source, data):
    require(working_paths(source) == set(data["outputs"]), "Source diff is not exactly the reviewed output set")
    result, total = {}, 0
    for name, expected in sorted(data["outputs"].items()):
        path = plain(source, name, MAX_OUTPUT)
        require(not path.stat().st_mode & 0o111, "An output became executable")
        raw = path.read_bytes()
        actual = record(raw)
        if expected["comparison"] == "exact":
            require(actual == {k: expected[k] for k in actual}, "Reviewed output bytes differ: " + name)
        else:
            normalized, generated = normalized_html(raw)
            require(len(normalized) == expected["normalized_bytes"]
                    and sha(normalized) == expected["normalized_sha256"],
                    "HTML differs beyond its one generated-time token")
            actual.update(normalized_bytes=len(normalized), normalized_sha256=sha(normalized),
                          generated_utc=generated)
        total += len(raw)
        require(total <= MAX_OUTPUT_TOTAL, "Publication exceeds its total output bound")
        result[name] = {"mode": "100644", **actual}
    receipt = decode(plain(source, data["receipt_path"], MAX_JSON).read_bytes())
    require(receipt["baseline"] == data["source"]["commit"]
            and receipt["sourceCommit"] == ACCEPTED_SOURCE and receipt["action"] == ACTION
            and receipt["completeBuilderStillRequired"] is False
            and receipt["leanSourcesChanged"] is False
            and receipt["normalBuilderAndHeaderTemplateUnchanged"] is True,
            "Successful unchanged normal builder receipt is absent")
    return result, total


def unchanged_inputs(source, tracked, before, outputs):
    require(set(before) == set(tracked), "Before-input inventory is incomplete")
    for name, expected in before.items():
        if name in outputs:
            continue
        path = plain(source, name)
        actual = file_record(path)
        require({**tracked[name], **actual} == expected, "A peer/non-output input changed: " + name)
        require(bool(path.stat().st_mode & 0o111) == (expected["mode"] == "100755"),
                "A peer executable mode changed: " + name)


def verify_evidence_outputs(directory, files):
    root = directory / "outputs"
    require(root.is_dir() and not root.is_symlink(), "Missing sealed output copies")
    for name, expected in files.items():
        require(file_record(plain(root, name, MAX_OUTPUT), MAX_OUTPUT)
                == {key: expected[key] for key in ("bytes", "sha256", "git_blob")},
                "Sealed artifact output differs: " + name)


def save_new(directory, name, value):
    raw = value if isinstance(value, bytes) else encoded(value)
    require(len(raw) <= MAX_JSON, "Evidence exceeds its fixed bound")
    with (directory / name).open("xb") as stream:
        stream.write(raw)


def no_token_environment():
    return not any(
        value for key, value in os.environ.items()
        if key in {"GH_TOKEN", "GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN"}
    )


def prepare(helper, source, data, raw):
    require(no_token_environment(), "Preparation must not receive repository token variables")
    before_context, tracked = context(helper, source, data, raw)
    require(not working_paths(source), "Source preparation requires a clean exact checkout")
    require(data["receipt_path"] not in tracked and not (source / data["receipt_path"]).exists(),
            "Owned migration receipt must be new")
    directory = workspace(create=True)
    save_new(directory, "control.json", raw)
    save_new(directory, "context.json", before_context)
    before = snapshot(source, tracked)
    save_new(directory, "source-inputs.json", before)
    command = [
        sys.executable, "-B", str(helper / GENERATOR),
        "--repo", str(source), "--main", data["source"]["commit"],
        "--acceptance", str(source / ACCEPTANCE),
        "--qualification", str(helper / QUALIFICATION),
        "--receipt", str(source / data["receipt_path"]),
    ]
    child_env = {
        key: value for key, value in os.environ.items()
        if not key.endswith("_TOKEN") and key not in {"GIT_ASKPASS", "SSH_ASKPASS"}
    }
    child_env.update(PYTHONDONTWRITEBYTECODE="1", GIT_TERMINAL_PROMPT="0", GIT_OPTIONAL_LOCKS="0")
    started = time.time()
    with (directory / "prepare.stdout").open("xb") as out, (directory / "prepare.stderr").open("xb") as err:
        result = subprocess.run(command, cwd=source, env=child_env, stdout=out, stderr=err,
                                timeout=1200, check=False)
    command_receipt = {
        "command": command, "exit_code": result.returncode, "seconds": time.time() - started,
        "stdout": file_record(directory / "prepare.stdout", MAX_JSON),
        "stderr": file_record(directory / "prepare.stderr", MAX_JSON),
        "child_token_environment_variables": [],
    }
    save_new(directory, "command.json", command_receipt)
    require(result.returncode == 0, "Pinned migration/unchanged normal builder failed; no blobs exported")
    files, total = check_outputs(source, data)
    unchanged_inputs(source, tracked, before, set(files))
    after_context, _ = context(helper, source, data, raw)
    require(after_context == before_context, "Source/helper identity or a ref changed during preparation")
    for name, expected in files.items():
        destination = directory / "outputs" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        value = plain(source, name, MAX_OUTPUT).read_bytes()
        require(record(value) == {key: expected[key] for key in ("bytes", "sha256", "git_blob")},
                "Output changed while packaging evidence")
        with destination.open("xb") as stream:
            stream.write(value)
    verify_evidence_outputs(directory, files)
    plan = {
        "schema": SCHEMA, "status": "reviewed-candidate-built-and-whole-files-sealed",
        "context": before_context, "control": record(raw), "command": command_receipt,
        "files": files, "file_count": len(files), "total_bytes": total,
        "source_input_inventory": file_record(directory / "source-inputs.json", MAX_JSON),
        "all_nonoutput_tracked_inputs_unchanged": True,
        "proof_acceptance_asserted_by_exporter": False,
        "remote_operations": {"blobs": 0, "trees": 0, "commits": 0, "refs": 0, "pull_requests": 0, "statuses": 0},
    }
    save_new(directory, "sealed-inventory.json", plan)
    print("IDENTITY_FACE_BLUEPRINT_PREPARED_969B " + json.dumps({
        "status": plan["status"], "source": data["source"]["commit"],
        "files": len(files), "bytes": total, "inventory_sha256": sha(encoded(plan)),
    }, sort_keys=True), flush=True)


def export(helper, source, data, raw):
    require(os.environ.get("GH_TOKEN")
            and not any(os.environ.get(key) for key in
                        ("GITHUB_TOKEN", "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN")),
            "Only export may receive its explicit GH_TOKEN")
    directory = workspace()
    plan_raw = plain(directory, "sealed-inventory.json", MAX_JSON).read_bytes()
    plan = decode(plan_raw)
    before = decode(plain(directory, "source-inputs.json", MAX_JSON).read_bytes())
    require(plan["source_input_inventory"]
            == file_record(directory / "source-inputs.json", MAX_JSON), "Input inventory changed")
    current_context, tracked = context(helper, source, data, raw)
    files, total = check_outputs(source, data)
    require(plan["schema"] == SCHEMA
            and plan["status"] == "reviewed-candidate-built-and-whole-files-sealed"
            and plan["context"] == current_context and plan["control"] == record(raw)
            and plan["files"] == files and plan["file_count"] == len(files)
            and plan["total_bytes"] == total and encoded(plan) == plan_raw,
            "Sealed candidate/context differs")
    require(plan["command"]["exit_code"] == 0, "No successful preparation receipt")
    for stream in ("stdout", "stderr"):
        require(plan["command"][stream]
                == file_record(directory / ("prepare." + stream), MAX_JSON), "Preparation log changed")
    unchanged_inputs(source, tracked, before, set(files))
    verify_evidence_outputs(directory, files)
    receipt = {
        "schema": SCHEMA, "status": "incomplete-immutable-blob-export",
        "context": current_context, "control": record(raw),
        "sealed_inventory_sha256": sha(plan_raw), "file_count": len(files), "total_bytes": total,
        "files": {}, "proof_acceptance_asserted_by_exporter": False,
        "attachment_requirement": (
            "Root must review this complete receipt and attach exactly these blob IDs at these paths "
            "to the exact qualified source parent; this helper does not publish a tree or update any ref."
        ),
        "remote_operations": {"blobs": 0, "trees": 0, "commits": 0, "refs": 0, "pull_requests": 0, "statuses": 0},
    }
    progress = directory / "export-progress.json"
    progress.write_bytes(encoded(receipt))
    for name, expected in files.items():
        require(context(helper, source, data, raw)[0] == current_context,
                "Source/helper context changed before blob export")
        value = plain(source, name, MAX_OUTPUT).read_bytes()
        require(record(value) == {key: expected[key] for key in ("bytes", "sha256", "git_blob")},
                "Sealed output changed before blob export")
        body = json.dumps({"encoding": "base64", "content": base64.b64encode(value).decode("ascii")}).encode()
        result = subprocess.run([
            "gh", "api", "--hostname", "github.com", "--method", "POST",
            "repos/" + REPOSITORY + "/git/blobs", "--input", "-",
        ], cwd=source, input=body, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=240, check=False)
        require(result.returncode == 0 and len(result.stdout) <= 1024**2,
                "Immutable blob creation failed; completed blobs remain in export-progress.json")
        response = decode(result.stdout)
        require(response.get("sha") == expected["git_blob"], "GitHub returned a different blob identity")
        receipt["files"][name] = {**expected, "returned_git_blob": response["sha"]}
        receipt["remote_operations"]["blobs"] += 1
        progress.write_bytes(encoded(receipt))
    require(context(helper, source, data, raw)[0] == current_context
            and check_outputs(source, data)[0] == files, "Outputs/context changed during export")
    unchanged_inputs(source, tracked, before, set(files))
    verify_evidence_outputs(directory, files)
    require(len(receipt["files"]) == receipt["remote_operations"]["blobs"] == len(files),
            "Incomplete blob receipt")
    receipt["status"] = "reviewed-candidate-immutable-blobs-created"
    save_new(directory, "export-receipt.json", receipt)
    print("IDENTITY_FACE_BLUEPRINT_BLOBS_969B " + json.dumps(receipt, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--bind", action="store_true")
    mode.add_argument("--prepare", action="store_true")
    mode.add_argument("--export", action="store_true")
    parser.add_argument("--source", type=Path)
    args = parser.parse_args()
    helper = Path(__file__).resolve().parents[2]
    require(helper.is_dir() and (helper / SELF).resolve() == Path(__file__).resolve(),
            "Unexpected helper location")
    data, raw = request(helper)
    env_identity(helper)
    if args.bind:
        require(no_token_environment(), "Binding must not receive token variables")
        destination = Path(os.environ["GITHUB_OUTPUT"])
        require(destination.is_absolute() and destination.is_file() and not destination.is_symlink(),
                "Missing GitHub output channel")
        with destination.open("a") as out:
            out.write("source_commit=" + data["source"]["commit"] + "\n")
        print(json.dumps({"source": data["source"], "control": record(raw)}, sort_keys=True))
        return
    require(args.source is not None, "Source checkout path is required")
    source = args.source.resolve()
    require(source.is_dir() and source != helper
            and not source.is_relative_to(helper) and not helper.is_relative_to(source),
            "Source and helper must be separate checkouts")
    if args.prepare:
        prepare(helper, source, data, raw)
    else:
        export(helper, source, data, raw)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, UnicodeError, AssertionError,
            subprocess.SubprocessError) as error:
        print(json.dumps({
            "schema": SCHEMA, "status": "rejected-no-publication",
            "proof_acceptance_asserted_by_exporter": False,
            "reason": type(error).__name__ + ": " + str(error),
        }, ensure_ascii=False), file=sys.stderr)
        sys.exit(1)
