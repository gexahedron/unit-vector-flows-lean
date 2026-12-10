#!/usr/bin/env python3
"""Build and compare one pinned complete baseline; export immutable blobs only.

No candidate mutation, Lean execution, theorem acceptance, or Git ref operation.
"""
import argparse
import base64
from collections import Counter
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import shutil
import subprocess
import sys
import traceback
import urllib.request

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "refs/heads/codex/ea06-disc-render-baseline"
BASELINE = "c20e46f64a5e43459fbe78bf68847610b2a07e14"
BUILDER_SHA = "1c63b6186cec1839127b77a60b1dcc733f2db9164975c8f35efab80e139e5c22"
TARGET = "collar-coverage--disc-raw-full-convergence"
TARGET_DIGEST = "193b0b0a3eedc72fdcaf1d5ef16a78ad71bb46889eb688ce009be4f6f59c12df"
NEEDS = [
    "ordinary-low-dimensional-compactification--disc-face-buildings",
    "ordinary-low-dimensional-compactification--disc-gauge-clauses",
    "ordinary-low-dimensional-compactification--disc-vertex-map-clauses",
    "equation-convergence--punctured-level-clauses",
    "collar-coverage--disc-physical-jets",
]
HELPER = "tools/blueprint/disc_raw_full_convergence_ea06_baseline.py"
WORKFLOW = ".github/workflows/disc-raw-full-convergence-ea06-baseline.yml"
OUTPUTS = [
    "blueprint/index.html", "blueprint/dependency_graph.svg",
    "blueprint/archived.html", "blueprint/bundled.html",
    "blueprint/layout-audit.json",
]
EXPORT_FILES = [
    *("outputs/" + name for name in OUTPUTS),
    "baseline-inputs.json", "baseline-render-report.json", "builder.log",
    "producer-source.json", "invocation.json", "summary.json", "README.md",
]
MAX_FILE = 16 * 1024 * 1024
MAX_EXPORT = 64 * 1024 * 1024
MAX_RESPONSE = 1024 * 1024
API = "https://api.github.com/repos/" + REPOSITORY + "/git/blobs"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob_oid(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def file_sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as source:
        while block := source.read(65536):
            digest.update(block)
    return digest.hexdigest()


def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def json_data(data):
    return json.loads(data, object_pairs_hook=pairs)


def read_json(path):
    return json_data(path.read_text())


def write_json(path, value):
    require(not path.exists(), "refusing to replace evidence: " + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), *args],
        stderr=subprocess.PIPE,
    )


def tracked_tree(repo):
    result = {}
    for item in git(repo, "ls-tree", "-r", "-z", "HEAD").split(b"\0"):
        if not item:
            continue
        header, raw_name = item.split(b"\t", 1)
        mode, kind, oid = header.decode().split()
        name = raw_name.decode()
        require(name not in result, "duplicate Git tree path")
        result[name] = {"mode": mode, "type": kind, "git_blob": oid}
    return result


def canonical(name):
    path = PurePosixPath(name)
    require(isinstance(name, str) and str(path) == name and not path.is_absolute()
            and ".." not in path.parts and not any(ord(c) < 32 for c in name),
            "noncanonical relative path")
    return path


def regular(root, name):
    canonical(name)
    path = root / name
    require(path.resolve().is_relative_to(root), "path escapes private directory")
    require(path.is_file() and not path.is_symlink(), "missing or nonregular file: " + name)
    for parent in path.parents:
        if parent == root:
            break
        require(not parent.is_symlink(), "symlinked parent: " + name)
    return path


def record(root, name, mode=None, expected_oid=None):
    path = regular(root, name)
    size = path.stat().st_size
    digest = hashlib.sha256()
    oid = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    with path.open("rb") as source:
        while block := source.read(65536):
            digest.update(block)
            oid.update(block)
    actual_mode = "100755" if path.stat().st_mode & 0o111 else "100644"
    if mode is not None:
        require(actual_mode == mode, "file mode changed: " + name)
    if expected_oid is not None:
        require(oid.hexdigest() == expected_oid, "Git blob bytes differ: " + name)
    return {"path": name, "bytes": size, "sha256": digest.hexdigest(),
            "git_blob": oid.hexdigest(), "mode": actual_mode}


def controller_binding(control):
    require(git(control, "rev-parse", "HEAD").decode().strip() == os.environ["GITHUB_SHA"],
            "controller is not the immutable workflow head")
    require(not git(control, "status", "--porcelain", "--untracked-files=all"),
            "dirty controller checkout")
    tree = tracked_tree(control)
    files = []
    for name in (HELPER, WORKFLOW, "AGENTS.md"):
        row = tree[name]
        require(row["type"] == "blob" and row["mode"] in ("100644", "100755"),
                "invalid controller source type")
        value = record(control, name, row["mode"], row["git_blob"])
        value["text"] = regular(control, name).read_text()
        files.append(value)
    return {"commit": os.environ["GITHUB_SHA"], "files": files}


def common(args):
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "wrong repository")
    require(os.environ.get("GITHUB_REF") == BRANCH, "wrong maintenance branch")
    require(os.environ.get("GITHUB_RUN_ID", "").isdigit()
            and os.environ.get("GITHUB_RUN_ATTEMPT", "").isdigit(),
            "missing immutable run identity")
    repo = args.repository.resolve()
    control = args.controller.resolve()
    output = args.output.resolve()
    require(repo != control and not repo.is_relative_to(control)
            and not control.is_relative_to(repo), "checkouts must be disjoint")
    require(not output.is_relative_to(repo) and not output.is_relative_to(control)
            and not repo.is_relative_to(output) and not control.is_relative_to(output),
            "evidence directory must be disjoint from checkouts")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == BASELINE,
            "wrong baseline source commit")
    require(not git(repo, "replace", "-l"), "Git replacement objects are forbidden")
    require(file_sha(regular(repo, "blueprint/build.py")) == BUILDER_SHA,
            "renderer source changed")
    require(Path(__file__).resolve() == regular(control, HELPER).resolve(),
            "executed helper is not the pinned controller source")
    binding = controller_binding(control)
    return repo, control, output, binding


def input_names(repo):
    names = set()
    def add(name):
        canonical(name)
        names.add(name)
    static = [
        "AGENTS.md", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
        "tools/lean/ci.py", "tools/lean/local_ci.py", "tools/lean/lean_gate.py",
        "blueprint/build.py", "blueprint/organized_layout.py",
        "blueprint/geometry.py", "blueprint/route_layout.py", "blueprint/arrow_geometry.py",
        "blueprint/milestones.json", "blueprint/atomic/manifest.json",
        "blueprint/atomic/before-milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/atomic/coverage.json", "blueprint/atomic/decisions.json",
        "blueprint/atomic/before-math-references.json", "blueprint/pruning/manifest.json",
        "blueprint/pruning/catalogue.json", "blueprint/pruning/before-milestones.json",
        "blueprint/pruning/decisions.json", "blueprint/pruning/catalogue-math-references.json",
        "blueprint/archived.json", "blueprint/frozen.lock.json", "blueprint/frozen.json",
        "blueprint/frozen_layout.json", "blueprint/layout_areas.json",
        "blueprint/math-references.json", "blueprint/template.html",
        "blueprint/archive_template.html", *OUTPUTS,
    ]
    for name in static:
        add(name)
    for name in read_json(repo / "blueprint/atomic/manifest.json")["preserved"]:
        add("blueprint/" + name)
    for name in read_json(repo / "blueprint/pruning/manifest.json")["before"]:
        add("blueprint/pruning/" + name)
    for name in (
        "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/atomic/before-milestones.json", "blueprint/pruning/catalogue.json",
        "blueprint/pruning/before-milestones.json", "blueprint/archived.json",
    ):
        for node in read_json(repo / name)["nodes"]:
            for source in node["files"]:
                add(source)
    catalogue = read_json(repo / "blueprint/atomic/catalogue.json")
    for packet in catalogue.get("sourceEvidence", {}).values():
        for item in packet.get("records", []):
            add(item["path"])
    milestones = read_json(repo / "blueprint/milestones.json")
    audit_name = "blueprint/" + milestones["meta"]["sourceAudit"]
    add(audit_name)
    audit = read_json(repo / audit_name)
    for name in audit["sourceSha256"]:
        add(name)
    for review in audit["activeContracts"].values():
        for item in review["sourceChecks"]:
            add(item["path"])
    for source in read_json(repo / "blueprint/math-references.json")["sources"].values():
        for key in ("path", "tex"):
            if source.get(key):
                add(source[key])
    return sorted(names)


def inventory(repo, names, tree, check_oid=True):
    rows = []
    for name in names:
        require(name in tree, "untracked renderer input: " + name)
        entry = tree[name]
        require(entry["type"] == "blob" and entry["mode"] in ("100644", "100755"),
                "nonregular tracked renderer input: " + name)
        rows.append(record(repo, name, entry["mode"], entry["git_blob"] if check_oid else None))
    return rows


def action_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    bare = {key: value for key, value in node.items() if key not in generated}
    return sha(json.dumps(bare, ensure_ascii=False, sort_keys=True).encode())


def original_contract(repo):
    data = read_json(repo / "blueprint/milestones.json")
    nodes = {node["id"]: node for node in data["nodes"]}
    require(len(nodes) == len(data["nodes"]) == 697, "baseline node inventory changed")
    require(sum(len(n["needs"]) for n in nodes.values()) == 1740, "baseline edges changed")
    counts = dict(Counter(n["status"] for n in nodes.values()))
    require(counts == {"proved": 604, "open": 82, "conditional": 11},
            "baseline status counts changed")
    target = nodes[TARGET]
    require(target["status"] == "open" and target["needs"] == NEEDS,
            "raw target or its five current needs changed")
    require(action_digest(target) == TARGET_DIGEST, "raw original contract digest changed")
    require(nodes["generic-topology--compact-path-arcs"]["status"] == "proved",
            "peer compact-path acceptance lost")
    audit = read_json(repo / ("blueprint/" + data["meta"]["sourceAudit"]))
    require(set(audit["activeContracts"]) == set(nodes), "source audit action inventory changed")
    require(audit["activeContracts"][TARGET]["nodeSha256"] == TARGET_DIGEST,
            "raw source-review binding changed")
    require(len(audit["sourceSha256"]) == 3323, "baseline source audit inventory changed")
    return {"nodes": 697, "edges": 1740, "status_counts": counts,
            "target": target, "target_source_review": audit["activeContracts"][TARGET],
            "source_audit_sources": len(audit["sourceSha256"]),
            "peer_compact_path_status": nodes["generic-topology--compact-path-arcs"]["status"]}


def payload(page):
    marker = "\nconst data = "
    require(page.count(marker) == 1, "expected exactly one complete page payload")
    start = page.index(marker) + len(marker)
    value, end = json.JSONDecoder(object_pairs_hook=pairs).raw_decode(page, start)
    require(page[end:].startswith(";\nconst nodes = new Map("), "unexpected page payload boundary")
    require(isinstance(value, dict) and isinstance(value.get("meta"), dict), "invalid page payload")
    return value


def compare_pages(before, after):
    old = before.decode("utf-8")
    new = after.decode("utf-8")
    old_data = payload(old)
    new_data = payload(new)
    old_stamp = old_data["meta"]["generated"]
    new_stamp = new_data["meta"]["generated"]
    for stamp in (old_stamp, new_stamp):
        require(isinstance(stamp, str), "generated timestamp must be text")
        parsed = datetime.datetime.fromisoformat(stamp)
        require(parsed.tzinfo is not None and parsed.utcoffset() == datetime.timedelta(0),
                "generated timestamp is not UTC")
    require(old.count(old_stamp) == 1 and new.count(new_stamp) == 1,
            "generated timestamp must occupy exactly one complete-page occurrence")
    new_data["meta"]["generated"] = old_stamp
    require(new_data == old_data, "whole payload differs beyond actual generated timestamp")
    require(new.replace(new_stamp, old_stamp).encode("utf-8") == before,
            "whole HTML differs beyond actual generated timestamp")
    return {"old_generated": old_stamp, "new_generated": new_stamp,
            "whole_payload_equal_except_generated": True,
            "whole_html_byte_equal_except_generated": True}


def fixed_export_inventory(output):
    rows = []
    total = 0
    for name in EXPORT_FILES:
        value = record(output, name)
        require(value["bytes"] <= MAX_FILE, "export member exceeds fixed size bound")
        total += value["bytes"]
        rows.append(value)
    require(total <= MAX_EXPORT, "complete export exceeds fixed size bound")
    return rows


def build(args):
    repo, control, output, binding = common(args)
    require(not output.exists(), "fresh evidence directory required")
    output.mkdir(parents=True)
    started = utc()
    invocation = {"schema": "raw-disc-baseline-render-invocation-v1", "acceptance": "none",
                  "mode": "baseline-only", "repository": REPOSITORY, "baseline_commit": BASELINE,
                  "controller_commit": binding["commit"], "run_id": os.environ["GITHUB_RUN_ID"],
                  "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "started": started,
                  "python_version": sys.version, "python_executable": sys.executable,
                  "platform": platform.platform(), "command": [sys.executable, "-B", "blueprint/build.py"],
                  "lean_invoked": False, "candidate_capability": False}
    try:
        require(not git(repo, "status", "--porcelain", "--untracked-files=all"),
                "baseline must begin completely clean")
        tree = tracked_tree(repo)
        names = input_names(repo)
        before = inventory(repo, names, tree)
        before_contract = original_contract(repo)
        write_json(output / "producer-source.json", binding)
        write_json(output / "baseline-inputs.json", {
            "schema": "raw-disc-baseline-inputs-v1", "acceptance": "none",
            "baseline_commit": BASELINE, "baseline_tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
            "file_count": len(before), "rows": before,
        })
        for name in OUTPUTS:
            destination = output / "committed" / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(regular(repo, name), destination)
        print("BASELINE BUILD START", BASELINE, "inputs", len(before), flush=True)
        with (output / "builder.log").open("wb") as log:
            result = subprocess.run([sys.executable, "-B", "blueprint/build.py"], cwd=repo,
                                    stdout=log, stderr=subprocess.STDOUT, check=False)
        invocation["builder_exit_code"] = result.returncode
        print("BASELINE BUILD EXIT", result.returncode, flush=True)
        require(result.returncode == 0, "unchanged complete baseline builder failed")
        after = inventory(repo, names, tree, check_oid=False)
        before_map = {row["path"]: row for row in before}
        after_map = {row["path"]: row for row in after}
        require(set(before_map) == set(after_map), "input path set changed")
        for name in names:
            if name not in OUTPUTS:
                require(before_map[name] == after_map[name], "renderer changed input: " + name)
        require(original_contract(repo) == before_contract, "renderer changed raw contracts")
        require(controller_binding(control) == binding, "controller changed during build")
        changed = set(git(repo, "diff", "--name-only", "--no-renames").decode().splitlines())
        require(changed <= set(OUTPUTS), "unexpected tracked renderer mutation")
        require(not git(repo, "diff", "--cached", "--name-only"), "renderer changed Git index")
        require(not git(repo, "ls-files", "--others", "--exclude-standard", "-z"),
                "renderer created untracked files")
        comparisons = {}
        for name in OUTPUTS:
            committed = regular(output, "committed/" + name).read_bytes()
            rendered = regular(repo, name).read_bytes()
            if name == "blueprint/index.html":
                comparisons[name] = compare_pages(committed, rendered)
            else:
                require(rendered == committed, "complete baseline output differs: " + name)
                comparisons[name] = {"byte_exact": True}
            destination = output / "outputs" / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(rendered)
        report = {
            "schema": "raw-disc-baseline-render-report-v1", "acceptance": "none",
            "result": "baseline-render-source-preservation-pass", "mode": "baseline-only",
            "baseline_commit": BASELINE, "controller_commit": binding["commit"],
            "builder_sha256": BUILDER_SHA, "builder_exit_code": 0,
            "input_inventory_sha256": file_sha(output / "baseline-inputs.json"),
            "complete_input_before_after_equality": True,
            "unchanged_non_output_inputs": len(names) - len(OUTPUTS),
            "complete_output_comparisons": comparisons,
            "outputs_before": [before_map[x] for x in OUTPUTS],
            "outputs_after": [after_map[x] for x in OUTPUTS],
            "tracked_changed_paths": sorted(changed), "original_contract": before_contract,
            "target_still_open": True, "five_needs_unchanged": True,
            "frozen_geometry_unchanged": True, "no_lean_invocation": True,
            "no_candidate_metadata_applied": True, "no_ref_mutation": True,
        }
        write_json(output / "baseline-render-report.json", report)
        (output / "README.md").write_text(
            "# Complete baseline renderer evidence\n\n"
            "This run rebuilt the actual pinned baseline page with the unchanged renderer. "
            "The complete payload and HTML agree with committed output except for the actual generated timestamp; "
            "the SVG, archived page, bundled page and layout audit are byte-exact. All required input bytes and modes remained unchanged.\n\n"
            "The raw-disc action remains Open with all five current needs. Peer proofs and current frozen arrow routes are preserved. "
            "This is baseline source/render evidence only: no Lean execution, candidate promotion, proof acceptance, or Git ref mutation.\n"
        )
        invocation.update({"finished": utc(), "result": "pass"})
        write_json(output / "invocation.json", invocation)
        write_json(output / "summary.json", {
            "schema": "raw-disc-baseline-summary-v1", "acceptance": "none", "result": "pass",
            "mode": "baseline-only", "baseline_commit": BASELINE,
            "controller_commit": binding["commit"], "target_status": "open",
            "counts": before_contract["status_counts"], "nodes": 697, "edges": 1740,
            "report_sha256": file_sha(output / "baseline-render-report.json"),
            "input_inventory_sha256": file_sha(output / "baseline-inputs.json"),
            "invocation_sha256": file_sha(output / "invocation.json"),
            "producer_source_sha256": file_sha(output / "producer-source.json"),
        })
        rows = fixed_export_inventory(output)
        write_json(output / "export-inventory.json", {
            "schema": "raw-disc-baseline-export-inventory-v1", "acceptance": "none",
            "baseline_commit": BASELINE, "controller_commit": binding["commit"],
            "file_count": len(rows), "bytes": sum(x["bytes"] for x in rows), "files": rows,
        })
        print("BASELINE COMPARISON PASS", len(names), "inputs", len(rows), "export files", flush=True)
    except BaseException as error:
        invocation.update({"finished": utc(), "result": "failure", "error_type": type(error).__name__,
                           "error": str(error)})
        if not (output / "invocation.json").exists():
            write_json(output / "invocation.json", invocation)
        (output / "failure.log").write_text(traceback.format_exc())
        raise


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        raise RuntimeError("Git blob API redirect refused")


def create_blob(opener, token, data):
    expected = blob_oid(data)
    body = json.dumps({"content": base64.b64encode(data).decode("ascii"), "encoding": "base64"}).encode()
    require(len(body) <= 24 * 1024 * 1024, "encoded blob request too large")
    request = urllib.request.Request(API, data=body, method="POST", headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "Content-Type": "application/json",
        "User-Agent": "raw-disc-baseline-render-ea06",
    })
    with opener.open(request, timeout=180) as response:
        require(response.status == 201, "Git blob creation did not return 201")
        encoded = response.read(MAX_RESPONSE + 1)
    require(len(encoded) <= MAX_RESPONSE, "oversized Git blob response")
    result = json_data(encoded)
    require(result.get("sha") == expected, "returned Git blob identity differs")
    require(result.get("url") == API + "/" + expected, "unexpected returned Git blob URL")
    return expected


def export(args):
    repo, control, output, binding = common(args)
    require(output.is_dir() and not output.is_symlink(), "missing private build evidence")
    require(not (output / "publication-index.json").exists(), "immutable export already indexed")
    inventory_path = regular(output, "export-inventory.json")
    expected = read_json(inventory_path)
    require(expected["baseline_commit"] == BASELINE
            and expected["controller_commit"] == binding["commit"], "wrong export authority")
    require(read_json(regular(output, "producer-source.json")) == binding, "producer binding changed")
    summary = read_json(regular(output, "summary.json"))
    require(summary["result"] == "pass" and summary["mode"] == "baseline-only"
            and summary["target_status"] == "open" and summary["acceptance"] == "none",
            "baseline comparison did not pass")
    for key, name in (
        ("report_sha256", "baseline-render-report.json"),
        ("input_inventory_sha256", "baseline-inputs.json"),
        ("invocation_sha256", "invocation.json"),
        ("producer_source_sha256", "producer-source.json"),
    ):
        require(summary[key] == file_sha(regular(output, name)), "evidence binding changed: " + name)
    actual = fixed_export_inventory(output)
    require(actual == expected["files"] and expected["file_count"] == len(EXPORT_FILES)
            and expected["bytes"] == sum(x["bytes"] for x in actual), "export inventory changed")
    report = read_json(regular(output, "baseline-render-report.json"))
    require(report["result"] == "baseline-render-source-preservation-pass"
            and report["acceptance"] == "none" and report["builder_exit_code"] == 0,
            "invalid baseline report")
    require(original_contract(repo) == report["original_contract"], "baseline contract changed after build")
    rows = read_json(regular(output, "baseline-inputs.json"))["rows"]
    current = inventory(repo, [x["path"] for x in rows], tracked_tree(repo), check_oid=False)
    expected_current = {x["path"]: x for x in rows}
    for row in report["outputs_after"]:
        expected_current[row["path"]] = row
    require(current == [expected_current[x["path"]] for x in rows], "baseline inputs changed before export")
    token = os.environ.get("GITHUB_TOKEN", "")
    require(bool(token), "missing narrowly scoped Git blob token")
    opener = urllib.request.build_opener(NoRedirect)
    prefix = ("docs/validation/disc-raw-full-convergence-ea06/baseline-"
              + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"] + "/")
    published = []
    events = output / "blob-export-events.jsonl"
    require(not events.exists(), "refusing to replace prior export events")
    with events.open("x") as log:
        for row in actual:
            data = regular(output, row["path"]).read_bytes()
            require(len(data) == row["bytes"] and sha(data) == row["sha256"]
                    and blob_oid(data) == row["git_blob"], "export bytes changed")
            oid = create_blob(opener, token, data)
            item = {**row, "repository_path": prefix + row["path"], "returned_git_blob": oid}
            published.append(item)
            log.write(json.dumps(item, sort_keys=True) + "\n"); log.flush()
            print("BLOB EXPORTED", row["path"], oid, flush=True)
    require(fixed_export_inventory(output) == actual, "export source changed during transfer")
    require(controller_binding(control) == binding, "controller changed during export")
    index = {
        "schema": "raw-disc-baseline-publication-index-v1", "acceptance": "none",
        "mode": "baseline-only", "repository": REPOSITORY, "baseline_commit": BASELINE,
        "controller_commit": binding["commit"], "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "target_status": "open",
        "file_count": len(published), "bytes": sum(x["bytes"] for x in published),
        "files": published, "remote_writes": "detached git/blobs only",
        "refs_commits_trees_or_prs_written": False,
    }
    write_json(output / "publication-index.json", index)
    index_bytes = regular(output, "publication-index.json").read_bytes()
    index_oid = create_blob(opener, token, index_bytes)
    write_json(output / "publication-receipt.json", {
        "schema": "raw-disc-baseline-publication-receipt-v1", "acceptance": "none",
        "index_git_blob": index_oid, "index_sha256": sha(index_bytes),
        "index_bytes": len(index_bytes), "file_count": len(published), "finished": utc(),
    })
    print("PUBLICATION INDEX", index_oid, "FILES", len(published), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--controller", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("stage", choices=["build", "export"])
    args = parser.parse_args()
    (build if args.stage == "build" else export)(args)


if __name__ == "__main__":
    main()
