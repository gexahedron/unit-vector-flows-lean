#!/usr/bin/env python3
"""Qualify the pinned universal cohort and freshly check the relative extension.

This controller adds no proof assumptions. It never changes ci.py or lean_gate.py,
never builds an inherited project dependency, and fails if the imported cohort
cannot be authenticated. New or changed dependency descendants compile freshly.
"""

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tarfile
import time
import urllib.error
import urllib.request
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
BASELINE = "blueprint/evidence/native-continuation-universal/project-receipts-and-logs.json.gz"
BASELINE_SHA = "334f8fde35ac0d1c5c0c4d0267b9637b7a1f2f2eea5aea5e0e34e35af0e8a3bc"
BASELINE_RAW_SHA = "f4a91fec351b27458e3da1d4783110671e52ac5c9e704256cf0c5446804106f8"
CONTRIBUTION = "ci/lean/contributions/relative-universal-onto-20261210-f0de.json"
ACTION = "continuation-analysis--parameter-universal-onto"
COMMON_HELPER_SHA = "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
SUFFIXES = (".olean.private", ".olean.server", ".ir.sig", ".olean", ".ilean", ".ir")
PINS = {
    "project": (16032227163, 47754104889, 977834209,
                "d4c279cd3fad542c8953ac698176ed4096fef66738cc7117aa482a2c40981305"),
    "universal": (16033632407, 47757818714, 29664740,
                  "83c62bf6538a1b29302e53529c56dea192a3f404e916b034335affb431163c18"),
}
PROJECT_TAR = "ecc7cb2ab22732352a7d183da7dc8c30bfc423442be8f533394fd5984a283912"
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*(?:--.*)?$")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def baseline_bytes(repo):
    # Sparse proof checkouts intentionally omit the large evidence tree. Read
    # this single immutable Git blob without populating the surrounding tree.
    path = repo / BASELINE
    packed = path.read_bytes() if path.is_file() else subprocess.check_output(
        ["git", "show", "HEAD:" + BASELINE], cwd=repo)
    if sha(packed) != BASELINE_SHA:
        raise ValueError("The accepted universal receipt archive changed")
    return packed


def load_baseline(repo):
    packed = baseline_bytes(repo)
    raw = gzip.decompress(packed)
    if sha(raw) != BASELINE_RAW_SHA:
        raise ValueError("The accepted universal receipt payload changed")
    return json.loads(raw)


def imports(source):
    result = []
    for line in source.read_text().splitlines():
        if re.match(r"^\s*(?:public\s+)?import\s+", line):
            match = IMPORT.fullmatch(line)
            if not match:
                raise ValueError(f"Unsupported import syntax in {source}: {line}")
            result.append(match[1])
    return result


def classify(repo, baseline, roots):
    """A changed source and every dependent module in the closure are fresh."""
    edges, sources, external, visiting = {}, {}, set(), set()

    def visit(module):
        if module in visiting:
            raise ValueError("Cyclic project source graph")
        if module in edges:
            return
        visiting.add(module)
        source = repo / (module.replace(".", "/") + ".lean")
        sources[module] = digest(source)
        deps = imports(source)
        edges[module] = [d for d in deps if d.startswith("JainFirst.")]
        external.update(d for d in deps if not d.startswith("JainFirst."))
        for dependency in edges[module]:
            visit(dependency)
        visiting.remove(module)

    for module in roots:
        visit(module)
    original = baseline["sources_and_imports"]
    fresh = set(roots) | {m for m in edges if m not in original
                         or sources[m] != original[m]["source_sha256"]}
    while True:
        added = {m for m, deps in edges.items() if any(d in fresh for d in deps)} - fresh
        if not added:
            break
        fresh.update(added)
    inherited = set(edges) - fresh
    # Prevent an unexpectedly changed main from becoming a cold project rebuild.
    if len(fresh) > 80:
        raise ValueError(f"Fresh cone has {len(fresh)} modules; review a new baseline first")
    return {"fresh": sorted(fresh), "inherited": sorted(inherited),
            "external_imports": sorted(external), "source_sha256": sources,
            "project_imports": edges}


def original_receipt(baseline, module):
    key = "receipts/" + module + ".json"
    row = baseline["files"][key]
    data = row["text"].encode()
    if len(data) != row["bytes"] or sha(data) != row["sha256"]:
        raise ValueError(f"Corrupt accepted receipt: {module}")
    receipt = json.loads(data)
    log = baseline["files"]["logs/" + module + ".log"]
    if (receipt["exit_code"] != 0 or not receipt["stable"]
            or not receipt["all_six_artifacts"]
            or receipt["source_and_imports_before"] != receipt["source_and_imports_after"]
            or receipt["compilerDistribution"]["lean_binary_sha256"] != COMPILER
            or sha(log["text"].encode()) != log["sha256"]
            or log["sha256"] != receipt["log_sha256"]):
        raise ValueError(f"Accepted receipt is not a stable compiler success: {module}")
    return receipt


def cohort_requirements(baseline, classification):
    wanted, external, receipts = {}, {}, {}
    for module in classification["inherited"]:
        receipt = original_receipt(baseline, module)
        receipts[module] = receipt
        for suffix in SUFFIXES:
            relative = module.replace(".", "/") + suffix
            matches = [v for k, v in receipt["artifacts"].items()
                       if k.endswith("/lib/lean/" + relative)]
            if len(matches) != 1:
                raise ValueError(f"Missing or ambiguous accepted output: {relative}")
            wanted[relative] = matches[0]
        for path, checksum in receipt["source_and_imports_before"].items():
            if "/.lake/packages/" in path and "/lib/lean/" in path:
                relative = path.split("/lib/lean/", 1)[1]
                if relative in external and external[relative] != checksum:
                    raise ValueError(f"Conflicting accepted external cohort: {relative}")
                external[relative] = checksum
    for module, receipt in receipts.items():
        for path, checksum in receipt["source_and_imports_before"].items():
            marker = "/.lake/build/lib/lean/JainFirst/"
            if marker in path and "/.lake/packages/" not in path:
                relative = "JainFirst/" + path.split(marker, 1)[1]
                if wanted.get(relative) != checksum:
                    raise ValueError(f"Accepted dependency outputs conflict: {module}: {relative}")
    return wanted, external, receipts


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        return None


def api(path):
    request = urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + path,
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json"})
    return urllib.request.build_opener(NoRedirect).open(request, timeout=60)


def download(label, downloads, evidence):
    artifact, run, size, expected = PINS[label]
    with api(f"/actions/artifacts/{artifact}") as incoming:
        provider = json.load(incoming)
    if (provider["id"] != artifact or provider["workflow_run"]["id"] != run
            or provider["size_in_bytes"] != size or provider["expired"]
            or provider["digest"] != "sha256:" + expected):
        raise ValueError(f"Provider identity mismatch: {label}")
    write(evidence / "providers" / (label + ".json"), provider)
    target = downloads / (label + ".zip")
    if not target.is_file() or digest(target) != expected:
        try:
            api(f"/actions/artifacts/{artifact}/zip")
        except urllib.error.HTTPError as error:
            if error.code not in (301, 302, 303, 307, 308):
                raise RuntimeError(f"Artifact redirect failed ({error.code})") from None
            location = error.headers["Location"]
        else:
            raise RuntimeError("Expected the documented artifact redirect")
        # GitHub credentials are never forwarded to the artifact storage host.
        with urllib.request.urlopen(location, timeout=120) as incoming, target.open("wb") as out:
            shutil.copyfileobj(incoming, out, length=1024 * 1024)
    if target.stat().st_size != size or digest(target) != expected:
        raise ValueError(f"Artifact bytes differ from the accepted producer: {label}")
    print(f"Authenticated {label} archive ({size} bytes)", flush=True)
    return target


def external_frontier(repo, starts):
    """Include Mathlib imports reached through the requested TauCeti modules.

    The Mathlib cache client closes Mathlib dependencies itself. It cannot infer
    Mathlib requirements hidden behind TauCeti imports, so traverse precisely
    that locked source subgraph before asking for the official Mathlib cache.
    """
    tau_root = repo / ".lake/packages/TauCeti"
    tau, mathlib, pending = {}, set(), list(starts)
    while pending:
        module = pending.pop()
        if module.startswith("Mathlib.") or module == "Mathlib":
            mathlib.add(module)
        elif module.startswith("TauCeti.") and module not in tau:
            source = tau_root / (module.replace(".", "/") + ".lean")
            tau[module] = digest(source)
            pending.extend(imports(source))
    return {"mathlib_targets": sorted(mathlib), "tauceti_sources": tau}


def restore_external(repo, state, evidence, prefix, classification, external):
    packages = repo / ".lake/packages"
    manifest = json.loads((repo / "lake-manifest.json").read_bytes())
    identities = {}
    for row in manifest["packages"]:
        package = packages / row["name"]
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=package, text=True).strip()
        if row["type"] != "git" or head != row["rev"]:
            raise ValueError(f"Package checkout differs from lock: {row['name']}")
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=package, check=True)
        identities[row["name"]] = head
    if identities.get("TauCeti") != "aa3cfad1274c06cff25f2b58848498b3c3f68d0f":
        raise ValueError("TauCeti revision differs from the accepted producer")
    boundary = {p[:-6].replace("/", ".") for p in external if p.endswith(".olean")}
    boundary.update(classification["external_imports"])
    frontier = external_frontier(repo, boundary)
    write(evidence / "external-source-frontier.json", frontier)
    mathlib = frontier["mathlib_targets"]
    tau = sorted(m for m in boundary if m.startswith("TauCeti."))
    if not mathlib or not tau:
        raise ValueError("Expected both accepted external foundations")
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "GH_TOKEN", "GITHUB_TOKEN", "LAKE_CONFIG"):
        env.pop(name, None)
    env.update(MATHLIB_CACHE_DIR=str(state / "mathlib-cache"), MATHLIB_CACHE_PARALLEL_MAX="8")
    lake = str(prefix / "bin/lake")
    commands = [(repo, [lake, "--no-cache", "exe", "cache", "get",
                       "--repo=leanprover-community/mathlib4", "--cache-from=master", *mathlib])]
    tau_repo = packages / "TauCeti"
    shared = tau_repo / ".lake/packages"
    shared.parent.mkdir(exist_ok=True)
    if shared.is_symlink():
        if shared.resolve() != packages.resolve():
            raise ValueError("Unexpected TauCeti package-directory link")
    elif shared.exists():
        raise ValueError("Refusing to replace existing TauCeti package directory")
    else:
        shared.symlink_to(packages, target_is_directory=True)
    config = evidence / "tauceti-cache.toml"
    config.write_text('cache.defaultService = "tauceti-public"\n\n[[cache.service]]\n'
                      'name = "tauceti-public"\nkind = "s3"\n'
                      'artifactEndpoint = "https://cache.taucetiproject.org/artifacts"\n'
                      'revisionEndpoint = "https://cache.taucetiproject.org/revisions"\n')
    records = []
    for cwd, command in commands:
        log = evidence / "mathlib-cache.log"
        start = time.time()
        with log.open("w") as stream:
            code = subprocess.run(command, cwd=cwd, env=env, stdout=stream,
                                  stderr=subprocess.STDOUT, timeout=3000).returncode
        records.append({"command": command, "exit_code": code,
                        "seconds": time.time() - start, "log_sha256": digest(log)})
        write(evidence / "external-bootstrap.json", {"packages": identities,
              "commands": records, "proof_build_fallback": False})
        if code:
            raise ValueError("Official Mathlib cache failed; no proof-build fallback")
    env.update(LAKE_CONFIG=str(config), LAKE_CACHE_DIR=str(state / "external-cache"),
               LAKE_RESTORE_ARTIFACTS="true")
    commands = [[lake, "cache", "get", "--mappings-only", "--service=tauceti-public",
                 "--repo=TauCetiProject/TauCeti", "--rev=" + identities["TauCeti"],
                 "--toolchain=leanprover/lean4:v4.36.0"],
                [lake, "--no-build", "--try-cache", "build", *("+" + m + ":olean" for m in tau)]]
    for i, command in enumerate(commands):
        log = evidence / f"tauceti-cache-{i}.log"
        start = time.time()
        with log.open("w") as stream:
            code = subprocess.run(command, cwd=tau_repo, env=env, stdout=stream,
                                  stderr=subprocess.STDOUT, timeout=3000).returncode
        records.append({"command": command, "exit_code": code,
                        "seconds": time.time() - start, "log_sha256": digest(log)})
        write(evidence / "external-bootstrap.json", {"packages": identities,
              "commands": records, "proof_build_fallback": False})
        if code:
            raise ValueError("Official TauCeti cache failed; no proof-build fallback")


def restore_project(archives, built, wanted, evidence):
    staged, rejected = {}, []

    def stage(relative, data):
        if relative not in wanted:
            return
        actual = sha(data)
        if actual != wanted[relative]:
            rejected.append({"path": relative, "sha256": actual})
            return
        target = built / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        staged[relative] = actual

    class HashingReader:
        def __init__(self, stream):
            self.stream = stream
            self.hash = hashlib.sha256()

        def read(self, n=-1):
            data = self.stream.read(n)
            self.hash.update(data)
            return data

    with zipfile.ZipFile(archives["project"]) as archive:
        candidates = [m for m in archive.infolist() if m.filename.endswith(".tar.gz")]
        if len(candidates) != 1:
            raise ValueError("The original checkpoint TAR is missing or ambiguous")
        with archive.open(candidates[0]) as stream:
            reader = HashingReader(stream)
            with tarfile.open(fileobj=reader, mode="r|gz") as payload:
                names = set()
                for member in payload:
                    p = PurePosixPath(member.name)
                    if (p.is_absolute() or ".." in p.parts or member.issym() or member.islnk()
                            or member.name in names):
                        raise ValueError("Unsafe or duplicated checkpoint member")
                    names.add(member.name)
                    marker = "/.lake/build/lib/lean/"
                    if member.isfile() and marker in member.name:
                        relative = member.name.split(marker, 1)[1]
                        if relative in wanted:
                            stage(relative, payload.extractfile(member).read())
            while reader.read(1024 * 1024):
                pass
            if reader.hash.hexdigest() != PROJECT_TAR:
                raise ValueError("The original checkpoint TAR hash changed")
    with zipfile.ZipFile(archives["universal"]) as archive:
        seen = set()
        for member in archive.infolist():
            if member.filename in seen:
                raise ValueError("Duplicate accepted-evidence archive member")
            seen.add(member.filename)
            if member.filename.startswith("target-artifacts/") and not member.is_dir():
                stage(member.filename.removeprefix("target-artifacts/"), archive.read(member))
    write(evidence / "checkpoint-selection.json", {"staged": staged,
          "other_archive_variants_skipped": rejected,
          "missing": sorted(set(wanted) - set(staged))})
    if set(staged) != set(wanted):
        raise ValueError("Original artifacts do not contain the full exact inherited cohort")


def qualify(repo, prefix, receipts, external, evidence):
    search = [Path(p) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    search.append(prefix / "lib/lean")

    def imported(relative):
        p = PurePosixPath(relative)
        for root in search:
            if (root / p.parts[0]).exists():
                path = root.joinpath(*p.parts)
                if not path.is_file():
                    raise ValueError(f"Active import namespace lacks {relative}")
                return path
        raise ValueError(f"No active import namespace provides {relative}")

    def input_path(original):
        if "/.lake/packages/" in original and original.endswith(".lean"):
            return repo / ".lake/packages" / original.split("/.lake/packages/", 1)[1]
        if "/src/lean/" in original:
            return prefix / "src/lean" / original.split("/src/lean/", 1)[1]
        if "/lib/lean/" in original:
            return imported(original.split("/lib/lean/", 1)[1])
        if "/JainFirst/" in original:
            return repo / "JainFirst" / original.split("/JainFirst/", 1)[1]
        if Path(original).name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            return repo / Path(original).name
        raise ValueError(f"Unrecognized accepted receipt input: {original}")

    checks = {}
    for module, receipt in receipts.items():
        for original, expected in (receipt["source_and_imports_before"] | receipt["artifacts"]).items():
            path = input_path(original)
            if str(path) not in checks:
                checks[str(path)] = digest(path)
            actual = checks[str(path)]
            if actual != expected:
                raise ValueError(f"Current source/import/output differs from accepted receipt: {module}: {path}")
    for relative, expected in external.items():
        path = imported(relative)
        if digest(path) != expected:
            raise ValueError(f"External foundation differs from accepted cohort: {relative}")
    write(evidence / "inherited-qualification.json", {"checked_inputs": checks,
          "project_receipts": sorted(receipts),
          "original_warning_as_error": {m: r["warningAsError"] for m, r in receipts.items()},
          "status": "exact original source/compiler/import/output cohort verified",
          "acceptance": "dependency acceleration only; fresh roots remain required"})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--proof-sha", required=True)
    parser.add_argument("--base", default="origin/main")
    parser.add_argument("--plan-only", action="store_true")
    args = parser.parse_args()
    repo = args.repo.resolve()
    actual_head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if actual_head != args.proof_sha:
        raise ValueError("Checked-out source differs from requested commit")
    if digest(repo / "tools/lean/ci.py") != COMMON_HELPER_SHA:
        raise ValueError("The independently pinned common strict controller changed")
    baseline = load_baseline(repo)
    spec = json.loads((repo / CONTRIBUTION).read_bytes())
    if spec["action"] != ACTION or not spec["audits"]:
        raise ValueError("Unexpected contribution action or missing audit roots")
    module_spec = importlib.util.spec_from_file_location("jain_common_ci", repo / "tools/lean/ci.py")
    ci = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(ci)
    initial = ci.plan(repo, base=args.base, contribution=repo / CONTRIBUTION)
    if initial["whole_project"]:
        raise ValueError("This focused runner cannot validate configuration changes or deletions")
    classification = classify(repo, baseline, initial["roots"])
    plan = ci.plan(repo, base=args.base, roots=classification["fresh"], contribution=repo / CONTRIBUTION)
    if set(plan["roots"]) != set(classification["fresh"]):
        raise ValueError("Common plan differs from the verified fresh dependency cone")
    state = repo / ".lean-ci/relative-universal-f0de"
    evidence = state / "evidence"
    evidence.mkdir(parents=True, exist_ok=True)
    write(evidence / "dependency-classification.json", classification)
    write(evidence / "plan.json", plan)
    wanted, external, receipts = cohort_requirements(baseline, classification)
    write(evidence / "requirements-summary.json", {
        "baseline_sha256": BASELINE_SHA, "fresh_count": len(classification["fresh"]),
        "inherited_count": len(receipts), "inherited_artifact_count": len(wanted),
        "external_artifact_count": len(external), "fresh": classification["fresh"]})
    print(json.dumps({"fresh": classification["fresh"], "inherited_count": len(receipts)}), flush=True)
    if args.plan_only:
        return 0
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=repo, text=True).strip())
    lean = prefix / "bin/lean"
    if digest(lean) != COMPILER:
        raise ValueError("Compiler differs from the independently checked Lean release")
    write(evidence / "context.json", {"proof_source_commit": actual_head,
          "producer": {key: os.environ.get(key) for key in (
              "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_REF")},
          "compiler_sha256": COMPILER, "controller_sha256": digest(Path(__file__)),
          "common_helper_sha256": COMMON_HELPER_SHA, "baseline_sha256": BASELINE_SHA})
    restore_external(repo, state, evidence, prefix, classification, external)
    downloads = state / "downloads"
    downloads.mkdir(parents=True, exist_ok=True)
    archives = {label: download(label, downloads, evidence) for label in PINS}
    os.environ.pop("GH_TOKEN", None)
    os.environ.pop("GITHUB_TOKEN", None)
    restore_project(archives, repo / ".lake/build/lib/lean", wanted, evidence)
    qualify(repo, prefix, receipts, external, evidence)
    (evidence / "accepted-baseline-receipts.json.gz").write_bytes(baseline_bytes(repo))
    run = evidence / "common-strict-run"
    run.mkdir()
    write(run / "plan.json", plan)
    for module in plan["roots"]:
        relative = Path(*module.split(".")).with_suffix(".lean")
        target = evidence / "proof-source" / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / relative, target)
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", CONTRIBUTION,
                 "tools/lean/ci.py", "tools/lean/relative_universal_validate_f0de.py"):
        target = evidence / "proof-source" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / name, target)
    os.environ["JAIN_REAL_LEAN"] = str(lean)
    os.environ["LEAN"] = str(lean)
    start, code = time.time(), 1
    try:
        code = ci.strict_check(repo, state, run / "plan.json", run, 10000)
        return code
    finally:
        write(evidence / "strict-summary.json", {"status": "passed" if code == 0 else "failed",
              "source_commit": actual_head, "exit_code": code,
              "elapsed_seconds": time.time() - start,
              "acceptance": "compiler results only; independent exhaustive audit and contract review required"})


if __name__ == "__main__":
    raise SystemExit(main())
