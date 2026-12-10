#!/usr/bin/env python3
"""Preserve one genuine completed eleven-root local gate, without granting acceptance.

All original run receipts, complete logs, import fingerprints and 66 owned fresh
binary facets are retained byte for byte. No cache or dependency bodies are copied.
The separately reviewed receiver is reused only for its pure receipt consistency
checks; this is explicitly local evidence, with no hosted-provider identity.
"""
import argparse
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tarfile
import tempfile

RECEIVER_SHA = "69ab0c2a32e874475a3d0a84e899a9363548c5e09ac0d373caa8c94bbe1b0f11"
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
CONTROLLERS = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
CONTRIBUTION = "ci/lean/contributions/relative-homotopy-chart-cover-b80f.json"
MAX_ARCHIVE = 16 * 1024**2
MAX_SELECTED = 256 * 1024**2
MAX_JSON = 64 * 1024**2
BLOCK = 1024**2
HEX = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def stamp(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)

def regular(path):
    require(not path.is_symlink(), "Symlink input is forbidden")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    f = os.fdopen(fd, "rb")
    require(stat.S_ISREG(os.fstat(f.fileno()).st_mode), "Expected a regular file")
    return f

def fingerprint(path):
    with regular(path) as f:
        before = stamp(os.fstat(f.fileno()))
        h = hashlib.sha256()
        for block in iter(lambda: f.read(BLOCK), b""):
            h.update(block)
        require(before == stamp(os.fstat(f.fileno())) == stamp(path.stat()),
                "Input changed during hashing")
    return {"sha256": h.hexdigest(), "bytes": before[2]}, before

def read_json(path, receiver):
    with regular(path) as f:
        data = f.read(MAX_JSON + 1)
    require(len(data) <= MAX_JSON, "Metadata exceeds byte bound")
    return receiver.decode(data)

def encoded(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2,
                       allow_nan=False) + "\n").encode()

def git(repo, *args):
    env = os.environ.copy()
    env["GIT_OPTIONAL_LOCKS"] = "0"
    return subprocess.check_output(["git", *args], cwd=repo, env=env, text=True).strip()

def clean_source(repo, expected):
    require(COMMIT.fullmatch(expected or ""), "Expected source must be an exact commit")
    require(git(repo, "rev-parse", "HEAD") == expected, "Current source differs from explicitly reviewed pin")
    require(not git(repo, "status", "--porcelain", "--untracked-files=no"), "Tracked source is not clean")
    return git(repo, "rev-parse", "HEAD^{tree}")

def receiver_module(path):
    require(fingerprint(path)[0]["sha256"] == RECEIVER_SHA, "Reviewed receipt verifier differs")
    spec = importlib.util.spec_from_file_location("b80f_reviewed_receiver", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def path_checked(root, relative):
    parts = Path(relative).parts
    require(parts and not Path(relative).is_absolute() and ".." not in parts,
            "Unsafe source path")
    path = root.joinpath(*parts)
    require(path.resolve().is_relative_to(root)
            and not any(p.is_symlink() for p in [path, *path.parents] if p.is_relative_to(root)),
            "Symlink/escaping source path")
    return path

class HashReader:
    def __init__(self, stream):
        self.stream = stream
        self.hash = hashlib.sha256()
        self.count = 0
    def read(self, amount=-1):
        data = self.stream.read(amount)
        self.hash.update(data)
        self.count += len(data)
        return data

class BoundedWriter:
    def __init__(self, stream):
        self.stream = stream
        self.count = 0
    def write(self, data):
        require(self.count + len(data) <= MAX_ARCHIVE, "Compressed archive exceeds 16 MiB")
        count = self.stream.write(data)
        require(count == len(data), "Short archive write")
        self.count += count
        return count
    def flush(self):
        self.stream.flush()

def tar_info(name, size):
    result = tarfile.TarInfo(name)
    result.size = size
    result.mode = 0o644
    result.mtime = 0
    result.uid = result.gid = 0
    result.uname = result.gname = ""
    return result

def verify_archive(path, expected, receiver):
    seen = set()
    total = 0
    with path.open("rb") as raw, gzip.GzipFile(fileobj=raw, mode="rb") as gz:
        with tarfile.open(fileobj=gz, mode="r|", format=tarfile.USTAR_FORMAT) as archive:
            for member in archive:
                receiver.safe_name(member.name)
                require(member.isfile() and not member.pax_headers and member.name not in seen
                        and member.name in expected, "Unexpected/duplicate archive entry")
                wanted = expected[member.name]
                require(member.size == wanted["bytes"], "Archive member size differs")
                h = hashlib.sha256()
                count = 0
                with archive.extractfile(member) as f:
                    for block in iter(lambda: f.read(BLOCK), b""):
                        count += len(block)
                        h.update(block)
                require(count == wanted["bytes"] and h.hexdigest() == wanted["sha256"],
                        "Archive member body differs")
                total += count
                seen.add(member.name)
            padding = 0
            while block := archive.fileobj.read(BLOCK):
                require(not any(block), "Nonzero material after tar end")
                padding += len(block)
            require(padding >= 512 and padding % 512 == 0, "Incomplete tar end padding")
        while block := gz.read(BLOCK):
            require(not any(block), "Nonzero trailing gzip payload")
    require(seen == set(expected), "Incomplete archive inventory")
    return {"files": len(seen), "uncompressed_bytes": total, "all_member_hashes_verified": True}

def collect(repo, run, expected_source, receiver_path, output):
    repo = repo.resolve()
    run_input = run.absolute()
    state = repo / ".lean-ci"
    require(run_input.parent == state / "runs" and re.fullmatch(r"[0-9]+", run_input.name),
            "Run must be one explicit original common-controller run")
    require(run_input == run_input.resolve() and not run_input.is_symlink(), "Run path is not canonical")
    run = run_input
    require(not output.exists() and not output.is_symlink(), "Output already exists")
    receiver = receiver_module(receiver_path)
    tree = clean_source(repo, expected_source)
    prefix = "runs/" + run.name
    plan = read_json(run / "plan.json", receiver)
    summary = read_json(run / "summary.json", receiver)
    results = read_json(run / "strict-results.json", receiver)
    inherited = read_json(run / "strict-inherited.json", receiver)
    require(plan["source_commit"] == expected_source and set(plan["roots"]) == receiver.OWNED
            and len(plan["roots"]) == 11, "Original exact-source eleven-root plan differs")
    require(summary["acceptance"] == "none"
            and results["acceptance"] == "compiler-results-only-independent-audit-review-required"
            and inherited["acceptance"] == "dependency-progress-only",
            "Original review-required acceptance labels differ")
    identity = summary["identity"]
    require(identity["compiler_sha256"] == COMPILER_SHA
            and set(identity["configuration"]) == set(CONFIGS), "Original compiler/configuration differs")
    expected_run = {"plan.json", "summary.json", "strict-results.json", "strict-inherited.json",
                    "logs/incremental.log", "logs/fresh-driver.log"}
    for module in sorted(receiver.OWNED):
        expected_run.add("logs/" + module + ".log")
        expected_run.update("strict/" + module.replace(".", "/") + suffix for suffix in receiver.FACETS)
    actual_run = set()
    for p in run.rglob("*"):
        require(not p.is_symlink(), "Run contains a symlink")
        if p.is_file():
            actual_run.add(p.relative_to(run).as_posix())
        else:
            require(p.is_dir(), "Run contains a nonregular entry")
    require(actual_run == expected_run and len(expected_run) == 83, "Run is not the complete owned-only 83-file snapshot")

    paths = {prefix + "/" + name: path_checked(run, name) for name in sorted(expected_run)}
    owned_sources = {m: m.replace(".", "/") + ".lean" for m in sorted(receiver.OWNED)}
    for module, path in owned_sources.items():
        paths["sources/" + path] = path_checked(repo, path)
    for path in (*CONFIGS, *CONTROLLERS, CONTRIBUTION):
        paths["source-controls/" + path] = path_checked(repo, path)
    paths["snapshot-tools/receive-hosted-checkpoint.py"] = receiver_path
    paths["snapshot-tools/collect-local-evidence.py"] = Path(__file__).resolve()
    files, stamps = {}, {}
    for name, path in paths.items():
        receiver.safe_name(name)
        files[name], stamps[name] = fingerprint(path)
    require(sum(v["bytes"] for v in files.values()) <= MAX_SELECTED, "Selected evidence exceeds 256 MiB")
    for module, path in owned_sources.items():
        require(files["sources/" + path]["sha256"] == plan["source_sha256"][module],
                "Current owned source differs from original compiler receipt")
    for path, expected in CONTROLLERS.items():
        require(files["source-controls/" + path]["sha256"] == expected, "Standard controller changed")
    for path in CONFIGS:
        require(files["source-controls/" + path]["sha256"] == identity["configuration"][path],
                "Source configuration differs from original run")
    for path in (*owned_sources.values(), *CONFIGS, *CONTROLLERS, CONTRIBUTION):
        committed = subprocess.check_output(["git", "cat-file", "blob", expected_source + ":" + path], cwd=repo)
        prefix_for_path = "sources/" if path in owned_sources.values() else "source-controls/"
        require(sha(committed) == files[prefix_for_path + path]["sha256"],
                "Captured source/control bytes differ from the exact committed Git blob")
    contribution = read_json(repo / CONTRIBUTION, receiver)
    require(contribution["action"] == receiver.ACTION
            and set(contribution["roots"] + contribution["audits"]) == receiver.OWNED
            and contribution["audits"] == [receiver.OWN_PREFIX + "Audit"], "Original contribution manifest differs")

    # Pure receipt checks only; the local compiled commit supplies this legacy argument name.
    # No hosted provenance validator is called and no provider metadata is invented.
    check = receiver.report_checks(state, prefix,
        {"identity": identity, "files_sha256": {p:v["sha256"] for p,v in files.items()}},
        {"integration_commit": expected_source, "source_sha256": plan["source_sha256"]}, "final")
    import_counts = {}
    for record in results["records"]:
        inputs = record["imports_sha256"]
        require(isinstance(inputs, dict) and inputs
                and all(isinstance(p, str) and p and HEX.fullmatch(h or "") for p,h in inputs.items()),
                "Incomplete original import fingerprint map")
        import_counts[record["module"]] = len(inputs)
    capture = {
        "schema": "b80f-local-complete-gate-snapshot/v1",
        "evidence_kind": "local-filesystem-gate-snapshot", "provider": None,
        "repository": "gexahedron/unit-vector-flows-lean", "action": receiver.ACTION,
        "source_commit": expected_source, "source_tree": tree, "original_run": str(run),
        "mathematical_acceptance": "not-performed-independent-review-required",
        "compiler_identity": identity, "controller_sha256": CONTROLLERS,
        "receiver_sha256": RECEIVER_SHA, "collector_sha256": files["snapshot-tools/collect-local-evidence.py"]["sha256"],
        "owned_sources_sha256": plan["source_sha256"],
        "all_captured_sources_and_controls_match_committed_blobs": True,
        "complete_owned_log_count": 11, "complete_owned_facet_count": 66,
        "complete_original_run_file_count": 83, "complete_import_fingerprint_counts": import_counts,
        "dependency_binary_bodies_exported": False, "original_files": files, "receipt_checks": check,
    }
    capture_bytes = encoded(capture)
    inventory = dict(files)
    inventory["local-snapshot-report.json"] = {"sha256": sha(capture_bytes), "bytes": len(capture_bytes)}
    require(sum(v["bytes"] for v in inventory.values()) <= MAX_SELECTED, "Report exceeds evidence budget")
    output.parent.mkdir(parents=True, exist_ok=True)
    stage = Path(tempfile.mkdtemp(prefix=".b80f-local-snapshot-", dir=output.parent))
    try:
        archive_path = stage / "owned-evidence.tar.gz"
        with archive_path.open("xb") as raw:
            bounded = BoundedWriter(raw)
            with gzip.GzipFile(filename="", fileobj=bounded, mode="wb", mtime=0) as gz:
                with tarfile.open(fileobj=gz, mode="w|", format=tarfile.USTAR_FORMAT) as archive:
                    for name, path in sorted(paths.items()):
                        with regular(path) as f:
                            require(stamp(os.fstat(f.fileno())) == stamps[name], "Input changed before capture")
                            reader = HashReader(f)
                            archive.addfile(tar_info(name, files[name]["bytes"]), reader)
                            require(reader.count == files[name]["bytes"] and reader.hash.hexdigest() == files[name]["sha256"]
                                    and stamp(os.fstat(f.fileno())) == stamps[name] == stamp(path.stat()),
                                    "Input changed during archive capture")
                    archive.addfile(tar_info("local-snapshot-report.json", len(capture_bytes)), io.BytesIO(capture_bytes))
        verified = verify_archive(archive_path, inventory, receiver)
        require(clean_source(repo, expected_source) == tree, "Source changed during capture")
        for name, path in paths.items():
            require(stamp(path.stat()) == stamps[name], "Original input changed before completion")
        archive_info = fingerprint(archive_path)[0]
        require(0 < archive_info["bytes"] <= MAX_ARCHIVE, "Archive exceeds bounded transport")
        manifest = {
            "schema": "b80f-local-evidence-archive/v1", "evidence_kind": capture["evidence_kind"],
            "provider": None, "action": receiver.ACTION, "source_commit": expected_source,
            "source_tree": tree, "original_run": str(run), "archive": "owned-evidence.tar.gz",
            "archive_sha256": archive_info["sha256"], "archive_bytes": archive_info["bytes"],
            "mathematical_acceptance": capture["mathematical_acceptance"],
            "all_original_receipts_and_logs_preserved": True, "owned_fresh_facets": 66,
            "file_inventory": inventory, "archive_verification": verified,
            "collector_sha256": capture["collector_sha256"], "receiver_sha256": RECEIVER_SHA,
        }
        (stage / "local-snapshot-report.json").write_bytes(capture_bytes)
        (stage / "archive-manifest.json").write_bytes(encoded(manifest))
        receiver.commit_no_replace(stage, output)
        return {k:manifest[k] for k in ("schema","source_commit","source_tree","original_run","archive_sha256",
                    "archive_bytes","mathematical_acceptance")} | {"output":str(output), "verified_files":verified["files"]}
    finally:
        if stage.exists():
            shutil.rmtree(stage)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--run", required=True, type=Path)
    parser.add_argument("--source", required=True)
    parser.add_argument("--receiver", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(collect(args.repo, args.run, args.source, args.receiver, args.output.absolute()),
                     sort_keys=True, indent=2))

if __name__ == "__main__":
    main()
