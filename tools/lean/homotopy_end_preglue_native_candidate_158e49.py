#!/usr/bin/env python3
"""Build a native local blueprint candidate. Never call a publisher or move a ref."""
from __future__ import annotations
import argparse
import copy
import datetime
import difflib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tarfile
import traceback
import urllib.request

sys.dont_write_bytecode = True
DRIVER = "tools/lean/homotopy_end_preglue_native_candidate_158e49.py"
HELPER = "tools/lean/homotopy_end_preglue_blueprint_helpers_158e49.py"
HELPER_BLOB = "fdf4bb53a92da2f41d15a8b157ae260b87e20831"
HELPER_SHA256 = "c17fb8afa4779654ae6c424b31b8dee7d8b2b05114d71ae1132906b739168aff"
PROMOTION_BLOB = "cf479a09734749d65df71c8d856cae8730806006"
PROMOTION_SHA256 = "9a2db88f8f7bbdae7f309a39c32ed30c5ff7ba6d2a0acf21f2a02ca520c94a0c"
REPO_NAME = "gexahedron/unit-vector-flows-lean"
MAX_ARTIFACT = 63 * 1024 * 1024

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, message, headers, newurl):
        return None

def published_source(root, baseline, git):
    """Real public Git-object readback; not an Actions run or a simulated provider."""
    url = "https://api.github.com/repos/" + REPO_NAME + "/git/commits/" + baseline
    request = urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "jain-homotopy-native-source-check-158e49",
    })
    with urllib.request.build_opener(NoRedirect).open(request, timeout=30) as response:
        require(response.status == 200 and response.geturl() == url, "Unexpected source-provider response")
        raw = response.read(1024 * 1024 + 1)
    require(len(raw) <= 1024 * 1024, "Source-provider response exceeds bound")
    record = json.loads(raw)
    require(record["sha"] == baseline
            and record["tree"]["sha"] == git("rev-parse", "HEAD^{tree}").decode().strip()
            and [p["sha"] for p in record["parents"]]
                == git("rev-list", "--parents", "-n1", "HEAD").decode().split()[1:],
            "Published GitHub commit/tree/parents differ from the actual local baseline")
    return raw, {"url": url, "sha256": sha(raw), "commit": record["sha"],
                 "tree": record["tree"]["sha"], "parents": [p["sha"] for p in record["parents"]],
                 "kind": "public-github-git-object-readback-not-actions"}

def package_native(h, context):
    files, total = {}, 0
    for p in sorted(h.PAYLOAD.rglob("*")):
        if p.is_file():
            require(not p.is_symlink(), "Symlink in native packet")
            raw = p.read_bytes()
            total += len(raw)
            files[str(p.relative_to(h.PAYLOAD))] = {
                "bytes": len(raw), "sha256": sha(raw), "git_blob": blob(raw)}
    require(total <= 256 * 1024 * 1024, "Uncompressed native packet exceeds bound")
    h.ARTIFACT.mkdir(parents=True, exist_ok=True)
    archive = h.ARTIFACT / "native-candidate.tar.gz"
    with tarfile.open(archive, "w:gz", compresslevel=6) as tar:
        for name in sorted(files):
            raw = (h.PAYLOAD / name).read_bytes()
            entry = tarfile.TarInfo(name)
            entry.size, entry.mode, entry.mtime = len(raw), 0o644, 0
            tar.addfile(entry, io.BytesIO(raw))
    raw = archive.read_bytes()
    manifest = dict(context,
        schema="homotopy-end-preglue-native-blueprint-candidate-158e49/v2",
        files=files, archive_bytes=len(raw), archive_sha256=sha(raw),
        publication="No commit, push, ref update or publisher call. Root and independent actual-output "
            "review are required before separately authorized exact-byte publication.")
    manifest_raw = encoded(manifest)
    checksum = (sha(raw) + "  native-candidate.tar.gz\n").encode()
    require(len(raw) + len(manifest_raw) + len(checksum) <= MAX_ARTIFACT,
            "Native candidate artifact exceeds the64MiB transport bound")
    (h.ARTIFACT / "manifest.json").write_bytes(manifest_raw)
    (h.ARTIFACT / "native-candidate.sha256").write_bytes(checksum)
    print("NATIVE_CANDIDATE_MANIFEST\n" + manifest_raw.decode(), end="", flush=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, help="Exact already-published GitHub integration commit.")
    parser.add_argument("--main-baseline", required=True, help="Exact reviewed main ancestor from the request.")
    parser.add_argument("--output", type=Path, required=True, help="New task-specific directory outside the checkout.")
    args = parser.parse_args()
    require(sys.flags.optimize == 0, "Native and common-builder assertions must be enabled")
    require(os.environ.get("GITHUB_ACTIONS") != "true",
            "This is the native local protocol, not the hosted Actions candidate protocol")
    require(re.fullmatch(r"[0-9a-f]{40}", args.baseline)
            and re.fullmatch(r"[0-9a-f]{40}", args.main_baseline), "Immutable full commit IDs required")
    root = Path.cwd().resolve()
    out = args.output.resolve()
    require(not out.exists() and not out.is_relative_to(root), "Output must be a new directory outside the checkout")
    require(Path(__file__).resolve() == root / DRIVER, "Run the actual committed native driver")
    helper_raw = (root / HELPER).read_bytes()
    require(blob(helper_raw) == HELPER_BLOB and sha(helper_raw) == HELPER_SHA256, "Reviewed helper bytes differ")
    spec = importlib.util.spec_from_file_location("_homotopy_checked_native_helpers_158e49", root / HELPER)
    require(spec is not None and spec.loader is not None, "Cannot load reviewed pure helper functions")
    h = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(h)
    # This helper has no hosted provider, publisher or ref-writing functions.
    # Configure ordinary local output paths; do not set any hosted identity.
    require(args.main_baseline == h.MAIN_BASELINE, "Wrong independently reviewed current main")
    h.ROOT, h.OUT = root, out
    h.WORK, h.PAYLOAD, h.ARTIFACT = out / "work", out / "work" / "payload", out / "artifact"
    h.PAYLOAD.mkdir(parents=True)
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    context = {
        "status": "native-candidate-failed",
        "execution_mode": "native-local",
        "source_commit": args.baseline,
        "main_baseline": args.main_baseline,
        "started_utc": started,
        "action": h.TARGET,
        "native_driver": DRIVER,
        "hosted_candidate_executed": False,
        "new_lean_build_executed": False,
        "commit_push_or_ref_update_executed": False,
    }
    try:
        require(h.git("rev-parse", "HEAD").decode().strip() == args.baseline
                and Path(h.git("rev-parse", "--show-toplevel").decode().strip()).resolve() == root,
                "Wrong actual local checkout/baseline")
        require(not h.git("status", "--porcelain", "--untracked-files=all").strip(), "Checkout is not clean")
        h.git("merge-base", "--is-ancestor", args.main_baseline, args.baseline)
        h.git("merge-base", "--is-ancestor", "cda7a7237376afe0c9ca91a9e97f84cacd612b05", args.baseline)
        raw, provider_binding = published_source(root, args.baseline, h.git)
        h.save("source-provider/commit.json", raw)
        context["source_provider"] = provider_binding
        request = json.loads((root / h.REQUEST).read_text())
        require(set(request) == {"schema", "main_baseline", "proof_reference", "producer_head",
                                 "controls", "owned_source_sha256"}, "Candidate request shape differs")
        require(request["schema"] == "homotopy-end-preglue-native-candidate-request-158e49/v2"
                and request["main_baseline"] == args.main_baseline
                and request["proof_reference"] == h.PROOF_REFERENCE
                and request["producer_head"] == h.PRODUCER_HEAD
                and request["owned_source_sha256"] == h.OWNED, "Candidate request pins differ")
        require(blob((root / h.PROMOTION).read_bytes()) == PROMOTION_BLOB
                and sha((root / h.PROMOTION).read_bytes()) == PROMOTION_SHA256, "Promotion source differs")
        require(blob((root / h.BUILDER).read_bytes()) == h.BUILDER_BLOB, "Common builder source differs")
        require(set(request["controls"]) == {DRIVER, HELPER, h.PROMOTION}, "Unexpected native control set")
        for path, pins in request["controls"].items():
            raw = (root / path).read_bytes()
            require(pins == {"sha256":sha(raw), "git_blob":blob(raw)}, "Native control pin differs: " + path)
        control_paths = (DRIVER, HELPER, h.PROMOTION, h.BUILDER, h.REQUEST,
                         "blueprint/geometry.py", "blueprint/route_layout.py", "blueprint/arrow_geometry.py")
        control_hashes = {}
        for path in control_paths:
            raw = (root / path).read_bytes()
            require(h.git("show", args.baseline + ":" + path) == raw, "Control differs from published baseline")
            control_hashes[path] = {"sha256": sha(raw), "git_blob": blob(raw)}
            h.save("controls/" + path, raw)
        context.update(request=request, request_sha256=sha((root / h.REQUEST).read_bytes()),
                       controls=control_hashes)
        python_path = Path(sys.executable).resolve()
        native = {
            "execution_mode": "native-local", "command": [str(python_path), "-B", DRIVER, *sys.argv[1:]],
            "checkout": str(root), "output": str(out), "python": sys.version,
            "python_binary": str(python_path), "python_sha256": sha(python_path.read_bytes()),
            "platform": {"system": platform.system(), "release": platform.release(),
                         "machine": platform.machine()},
            "git_version": h.git("--version").decode().strip(),
            "started_utc": started,
            "source_commit": args.baseline, "main_baseline": args.main_baseline,
            "source_provider": provider_binding,
            "provider_actions_context_used": False,
            "prior_hosted_lean_evidence": {"producer": "48511475276/1", "receiver": "48514895467/1",
                "scope": "Previously accepted evidence; this native blueprint job does not replay Lean "
                         "or impersonate either hosted run."},
        }
        h.save("native-execution.json", encoded(native))
        for path, expected in h.OWNED.items():
            require(sha((root / path).read_bytes()) == expected, "Accepted Lean source changed")
        protected = {p: sha((root / p).read_bytes()) for p in h.PROTECTED | set(h.OWNED)}
        original = {p: (root / p).read_bytes() for p in h.ALLOWED - h.NEW}
        for path, raw in original.items():
            h.save("baseline/" + path, raw)
        compile((root / h.PROMOTION).read_bytes(), h.PROMOTION, "exec")
        h.run("native-baseline-builder", [sys.executable, "-B", h.BUILDER])
        require(h.changes() <= h.GENERATED and not h.git("diff", "--cached", "--name-only").strip(),
                "Baseline builder changed non-generated files")
        h.git("restore", "--worktree", "--", *sorted(h.GENERATED))
        require(not h.git("status", "--porcelain", "--untracked-files=all").strip(), "Baseline outputs not restored")
        for path, raw in original.items():
            require((root / path).read_bytes() == raw, "Original baseline bytes changed")
        before = {p: json.loads(original[p]) for p in h.JSON_PATHS}
        h.run("native-promotion", [sys.executable, "-B", h.PROMOTION,
                                  "--baseline", args.baseline,
                                  "--main-baseline", args.main_baseline, "--apply"])
        h.run("native-actual-builder", [sys.executable, "-B", h.BUILDER])
        require(h.git("rev-parse", "HEAD").decode().strip() == args.baseline, "Candidate changed its commit")
        require(h.changes() == h.ALLOWED and not h.git("diff", "--cached", "--name-only").strip(),
                "Native candidate differs from the exact fourteen-path scope")
        for path, expected in protected.items():
            require(sha((root / path).read_bytes()) == expected, "Protected source/history/layout changed: " + path)
        actual_index = (root / "blueprint/index.html").read_bytes()
        payload_match = re.search(rb"^const data = (.*);$", actual_index, flags=re.MULTILINE)
        require(payload_match is not None and len(re.findall(rb"^const data = ", actual_index, re.MULTILINE)) == 1,
                "Missing or ambiguous actual builder data payload")
        embedded_data = json.loads(payload_match.group(1))
        real_generated_timestamp = embedded_data["meta"]["generated"]
        generated_time = datetime.datetime.fromisoformat(real_generated_timestamp)
        require(generated_time.tzinfo is not None
                and datetime.datetime.fromisoformat(started) <= generated_time
                <= datetime.datetime.now(datetime.timezone.utc), "Builder generated time is outside actual execution")
        generation_binding = {
            "native_generated_timestamp":real_generated_timestamp,
            "raw_actual_builder_index_sha256":sha(actual_index),
            "native_index_was_normalized":False,
            "replay_rule":"A later independently reviewed publisher may replace only its freshly generated "
                "embedded meta.generated value with this actual accepted native generation timestamp. "
                "It must retain its raw output/hash and real replay timestamp, verify that exactly this "
                "one parsed field differs, and require full-file equality with the accepted native hash."
        }
        h.save("actual-generation.json", encoded(generation_binding))
        context["actual_generation"] = generation_binding
        after = {p: json.loads((root / p).read_bytes()) for p in h.JSON_PATHS}
        report = h.preserve(before, after, original["blueprint/dependency_graph.svg"],
                            (root / "blueprint/dependency_graph.svg").read_bytes())
        report.update(
            execution_mode="native-local", source_commit=args.baseline, main_baseline=args.main_baseline,
            source_provider=provider_binding, proof_reference=h.PROOF_REFERENCE,
            proof_source_sha256=h.OWNED, protected_sha256=protected,
            baseline_builder_passed=True, actual_builder_passed=True,
            baseline_generated_outputs_restored=True, generated_archive_pages_unchanged=True,
            hosted_candidate_executed=False, lean_build_executed=False,
            commit_push_or_ref_update_executed=False,
            exact_actual_output_requires_independent_review_before_publication=True,
            actual_generation=generation_binding)
        changed = {}
        for path in sorted(h.ALLOWED):
            raw = (root / path).read_bytes()
            require(not (root / path).is_symlink(), "Changed candidate file is a symlink")
            h.save("changed/" + path, raw)
            changed[path] = {"bytes": len(raw), "sha256": sha(raw), "git_blob": blob(raw),
                             "baseline_sha256": sha(original[path]) if path in original else None}
        report["changed_files"] = changed
        h.save("baseline-checks.json", encoded({
            "execution_mode": "native-local", "source_commit": args.baseline,
            "counts": report["counts_before"], "protected_sha256": protected}))
        h.save("preservation-report.json", encoded(report))
        full_diff = []
        for path in sorted(h.ALLOWED):
            full_diff.extend(difflib.unified_diff(
                original.get(path, b"").decode().splitlines(keepends=True),
                (root / path).read_text().splitlines(keepends=True),
                fromfile="a/" + path if path in original else "/dev/null", tofile="b/" + path))
        h.save("candidate.diff", "".join(full_diff).encode())
        acceptance = json.loads((root / (h.EV + "/acceptance.json")).read_text())
        context.update(status="native-candidate-built-review-required",
                       changed_paths=sorted(h.ALLOWED),
                       preservation_report_sha256=sha(encoded(report)),
                       counts=report["counts_after"])
        for label, value in (("TARGET_BEFORE", h.record_map(before["blueprint/milestones.json"])[h.TARGET]),
                             ("TARGET_AFTER", h.record_map(after["blueprint/milestones.json"])[h.TARGET]),
                             ("ACCEPTANCE", acceptance), ("PRESERVATION", report)):
            print("NATIVE_CANDIDATE_" + label + "\n" + encoded(value).decode(), end="", flush=True)
    except Exception:
        h.save("failure.txt", traceback.format_exc().encode())
        raise
    finally:
        context["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        package_native(h, context)

if __name__ == "__main__":
    main()

