#!/usr/bin/env python3
"""Diagnose five compact research roots through unchanged cache and strict gates."""

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import tarfile
import time
import urllib.error
import urllib.request
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
REQUIREMENTS = "95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c"
COMMON = "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
OWNED = {
    "JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero":
        "b6263b96903d618ad57efefdd0f9b012caab5df0cbcf407a9f18a34c89e694d8",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction":
        "75f68604ca279de08b9910631542905a2a813de984183e1b0d69fbeb5b2348e8",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain":
        "4e5f75b5860b1e083e4303a6484307cfb04474793230d68db09ec4d5bdf7f260",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets":
        "5df0dbbc658fcbf5d696a4b716fd95c81ca288512087c5e49719bca0d01fcdb2",
    "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment":
        "9904bc98addaeb0559474978d7be2830118c368239d26f8ef54547b57bff61ee",
}
DIAGNOSTIC_ACCEPTANCE = "Research compiler diagnostics only; no exhaustive audit or action acceptance."
COMPRESSED_REQUIREMENTS = "17d1d7a3c16d298b6affb58cae3406e635de07d2c97c8b4ea135e2451b05ee63"
SUFFIXES = (".olean.private", ".olean.server", ".ir.sig", ".olean", ".ilean", ".ir")
PINS = {
    "project": (16085657920, 47873926158, 993499706,
                "319a4851e984a3795410b8b7d4391a6246981cd44c8ab7486b3b190842a2b4c0"),
    "PR77": (16085747221, 47873926158, 25640681,
             "e8a4a7f7cb8ac0063b1e3b29dfdc3fe8a58b0ac8ccde5569711cda640d72dd6e"),
    "PR97": (16102492593, 47910094937, 37380373,
             "75bc49937a1f99507cd6c2958605f0e8baa41c0155f5304f8a36da6d497d52f1"),
}
PROJECT_TAR = "105364e819f2c6acb6d572bd8d480fb00ef121fcb7c34094f8e8bd43c54bf29c"


def digest(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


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
        raise ValueError(f"Provider identity mismatch for {label}")
    write(evidence / "providers" / (label + ".json"), provider)
    target = downloads / (label + ".zip")
    if not target.is_file() or digest(target) != expected:
        try:
            api(f"/actions/artifacts/{artifact}/zip")
        except urllib.error.HTTPError as error:
            if error.code not in (301, 302, 303, 307, 308):
                raise RuntimeError(f"Artifact download redirect failed ({error.code})") from None
            location = error.headers["Location"]
        else:
            raise RuntimeError("Expected the documented artifact redirect")
        # The redirected request deliberately carries no GitHub credentials.
        with urllib.request.urlopen(location, timeout=120) as incoming, target.open("wb") as out:
            shutil.copyfileobj(incoming, out, length=1024 * 1024)
    if target.stat().st_size != size or digest(target) != expected:
        raise ValueError(f"Archive bytes do not match the pinned producer: {label}")
    print(f"Authenticated {label} archive ({size} bytes)", flush=True)
    return target


def checked_zip(path, target):
    target.mkdir(parents=True, exist_ok=False)
    with zipfile.ZipFile(path) as archive:
        names = set()
        for member in archive.infolist():
            p = PurePosixPath(member.filename)
            if (p.is_absolute() or ".." in p.parts or member.filename in names
                    or stat.S_ISLNK(member.external_attr >> 16)):
                raise ValueError("Unsafe or duplicate producer archive member")
            names.add(member.filename)
        archive.extractall(target)
    return target


def restore_tauceti(req, repo, state, evidence, prefix):
    packages = repo / ".lake/packages"
    manifest = json.loads((repo / "lake-manifest.json").read_bytes())
    identities = {}
    for entry in manifest["packages"]:
        package = packages / entry["name"]
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=package, text=True).strip()
        if entry["type"] != "git" or head != entry["rev"]:
            raise ValueError(f"Package checkout differs from the original lock: {entry['name']}")
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=package, check=True)
        identities[entry["name"]] = head
    tau = packages / "TauCeti"
    revision = "aa3cfad1274c06cff25f2b58848498b3c3f68d0f"
    if identities.get("TauCeti") != revision:
        raise ValueError("The TauCeti revision differs from the reviewed cache producer")
    shared = tau / ".lake/packages"
    shared.parent.mkdir(exist_ok=True)
    if shared.is_symlink():
        if shared.resolve() != packages.resolve():
            raise ValueError("Unexpected TauCeti package-directory link")
    elif shared.exists():
        raise ValueError("Refusing to replace an existing TauCeti package directory")
    else:
        shared.symlink_to(packages, target_is_directory=True)
    config = evidence / "tauceti-cache.toml"
    config.write_text('cache.defaultService = "tauceti-public"\n\n[[cache.service]]\n'
                      'name = "tauceti-public"\nkind = "s3"\n'
                      'artifactEndpoint = "https://cache.taucetiproject.org/artifacts"\n'
                      'revisionEndpoint = "https://cache.taucetiproject.org/revisions"\n')
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_CONFIG", "GH_TOKEN", "GITHUB_TOKEN"):
        env.pop(name, None)
    env.update(LAKE_CONFIG=str(config), LAKE_CACHE_DIR=str(state / "lake-cache"),
               LAKE_RESTORE_ARTIFACTS="true")
    modules = sorted(m for m in req["expected_artifacts"] if m.startswith("TauCeti."))
    if not modules:
        raise ValueError("The reviewed closure unexpectedly has no TauCeti boundary")
    lake = str(prefix / "bin/lake")
    commands = [
        [lake, "cache", "get", "--mappings-only", "--service=tauceti-public",
         "--repo=TauCetiProject/TauCeti", "--rev=" + revision,
         "--toolchain=leanprover/lean4:v4.36.0"],
        [lake, "--no-build", "--try-cache", "build", *("+" + m + ":olean" for m in modules)],
    ]
    records = []
    for i, command in enumerate(commands):
        log = evidence / f"tauceti-cache-{i}.log"
        start = time.time()
        print("Restore pinned TauCeti cache, phase " + str(i), flush=True)
        with log.open("w") as stream:
            result = subprocess.run(command, cwd=tau, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT, timeout=2400)
        records.append({"command": command, "exit_code": result.returncode,
                        "seconds": time.time() - start, "log_sha256": digest(log)})
        write(evidence / "external-bootstrap.json", {"packages": identities,
              "commands": records, "proof_build_fallback": False,
              "lake_config_sha256": digest(config)})
        if result.returncode:
            raise ValueError("The exact TauCeti cache could not be restored; no source-build fallback")
    subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=tau, check=True)


def restore_mathlib(repo, state, evidence, prefix):
    target_file = Path(__file__).with_name("mathlib-targets.json")
    if digest(target_file) != "cd7e6efc94ca5216d7becd0724f4ead95cf97ba1d3e28765e2ede3d7f6175755":
        raise ValueError("The independently derived Mathlib frontier changed")
    targets = json.loads(target_file.read_bytes())["cache_frontier"]
    if len(targets) != 299 or not all(m.startswith("Mathlib.") for m in targets):
        raise ValueError("Unexpected Mathlib cache frontier")
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "GH_TOKEN", "GITHUB_TOKEN"):
        env.pop(name, None)
    env.update(MATHLIB_CACHE_DIR=str(state / "mathlib-cache"), MATHLIB_CACHE_PARALLEL_MAX="8")
    command = [str(prefix / "bin/lake"), "--no-cache", "exe", "cache", "get",
               "--repo=leanprover-community/mathlib4", "--cache-from=master", *targets]
    log = evidence / "mathlib-cache.log"
    start = time.time()
    print("Restore the pinned Mathlib cache for the reviewed full-closure frontier", flush=True)
    with log.open("w") as stream:
        result = subprocess.run(command, cwd=repo, env=env, stdout=stream,
                                stderr=subprocess.STDOUT, timeout=2400)
    write(evidence / "mathlib-bootstrap.json", {"command": command, "exit_code": result.returncode,
          "seconds": time.time() - start, "log_sha256": digest(log),
          "frontier_sha256": digest(target_file), "proof_build_fallback": False,
          "permitted_compilation": "Pinned cache executable and its tooling dependencies only"})
    shutil.copyfile(target_file, evidence / "mathlib-targets.json")
    if result.returncode:
        raise ValueError("Pinned Mathlib cache restoration failed; no proof-build fallback")


def check_owned(repo):
    actual = {m: digest(repo.joinpath(*m.split(".")).with_suffix(".lean")) for m in OWNED}
    if actual != OWNED or digest(repo / "tools/lean/ci.py") != COMMON:
        raise ValueError("The three reviewed compact sources or unchanged common checker differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--requirements", required=True, type=Path)
    parser.add_argument("--proof-sha", required=True)
    args = parser.parse_args()
    repo = args.repo.resolve()
    actual_head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if actual_head != args.proof_sha:
        raise ValueError("The checked-out proof commit is not the requested exact commit")
    check_owned(repo)
    if args.requirements.is_file():
        compressed = args.requirements.read_bytes()
    else:
        compressed = b"".join(Path(str(args.requirements) + f".part-{i:03d}").read_bytes()
                              for i in range(6))
    if hashlib.sha256(compressed).hexdigest() != COMPRESSED_REQUIREMENTS:
        raise ValueError("The compressed cohort map differs from its reviewed bytes")
    raw = gzip.decompress(compressed)
    if hashlib.sha256(raw).hexdigest() != REQUIREMENTS:
        raise ValueError("The independent cohort requirement map changed")
    req = json.loads(raw)
    if any(req[key] for key in ("blockers", "conflicts", "errors")):
        raise ValueError("The inherited cohort has unresolved requirements")
    state = repo / ".lean-ci" / "compact-0d075"
    evidence = state / "evidence"
    downloads = state / "downloads"
    downloads.mkdir(parents=True, exist_ok=True)
    evidence.mkdir(parents=True, exist_ok=True)
    (evidence / "exact-inherited-cohort-requirements.json").write_bytes(raw)
    shutil.copyfile(__file__, evidence / "executed-validator.py")
    context = {"proof_source_commit": actual_head, "owned_roots_sha256": OWNED,
        "audit_executed": False, "diagnostic_kind": "five compact research modules",
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_REF")},
        "compiler_sha256": COMPILER, "requirements_sha256": REQUIREMENTS,
        "acceptance": DIAGNOSTIC_ACCEPTANCE}
    write(evidence / "context.json", context)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=repo, text=True).strip())
    lean = prefix / "bin" / "lean"
    if digest(lean) != COMPILER:
        raise ValueError("The compiler binary is not the independently reviewed release")
    restore_mathlib(repo, state, evidence, prefix)
    restore_tauceti(req, repo, state, evidence, prefix)
    archives = {label: download(label, downloads, evidence) for label in PINS}
    os.environ.pop("GH_TOKEN", None)
    os.environ.pop("GITHUB_TOKEN", None)
    expanded = {label: checked_zip(archives[label], downloads / label) for label in PINS}
    tar_candidates = list(expanded["project"].rglob("*.tar.gz"))
    tar_candidates = [path for path in tar_candidates if digest(path) == PROJECT_TAR]
    if len(tar_candidates) != 1:
        raise ValueError("The original checkpoint TAR is missing or ambiguous")
    built = repo / ".lake" / "build" / "lib" / "lean"
    wanted = {module.replace(".", "/") + suffix: checksum
        for module, row in req["selected_modules"].items()
        for suffix, checksum in req["expected_artifacts"][module].items()}
    staged = {}
    candidates_rejected = []

    def stage(relative, data):
        if relative not in wanted:
            return
        actual = hashlib.sha256(data).hexdigest()
        if actual != wanted[relative]:
            candidates_rejected.append({"path": relative, "sha256": actual})
            return
        target = built / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        staged[relative] = actual

    # No files from the checkpoint can change mathematical sources or packages.
    with tarfile.open(tar_candidates[0], "r:gz") as archive:
        for member in archive:
            p = PurePosixPath(member.name)
            if p.is_absolute() or ".." in p.parts or member.issym() or member.islnk():
                raise ValueError("Unsafe checkpoint TAR member")
            marker = "/.lake/build/lib/lean/"
            if member.isfile() and marker in member.name:
                relative = member.name.split(marker, 1)[1]
                if relative in wanted:
                    with archive.extractfile(member) as stream:
                        stage(relative, stream.read())
    for label in ("PR77", "PR97"):
        for path in (expanded[label] / "target-artifacts").rglob("*"):
            if path.is_file():
                stage(path.relative_to(expanded[label] / "target-artifacts").as_posix(), path.read_bytes())
    if set(staged) != set(wanted):
        write(evidence / "missing-staged-parts.json", sorted(set(wanted) - set(staged)))
        raise ValueError("Pinned producer artifacts do not contain the full exact project cohort")
    search = [Path(p) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p]
    search.append(prefix / "lib" / "lean")

    def imported(relative):
        p = PurePosixPath(relative)
        for root in search:
            if (root / p.parts[0]).exists():
                path = root.joinpath(*p.parts)
                if not path.is_file():
                    raise ValueError(f"The active import namespace lacks {relative}")
                return path
        raise ValueError(f"No active import namespace provides {relative}")

    physical = {}
    for module, parts in req["expected_artifacts"].items():
        for suffix, checksum in parts.items():
            relative = module.replace(".", "/") + suffix
            path = imported(relative)
            if digest(path) != checksum:
                raise ValueError(f"Actual imported artifact differs: {relative}")
            physical[str(path)] = checksum
    source_checks, input_checks = {}, {}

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
        raise ValueError(f"Unrecognized original receipt input: {original}")

    for module, selected in req["selected_modules"].items():
        source = repo.joinpath(*module.split(".")).with_suffix(".lean")
        if digest(source) != selected["source_sha256"]:
            raise ValueError(f"Inherited source changed: {module}")
        source_checks[str(source.relative_to(repo))] = selected["source_sha256"]
        producer = expanded[selected["origin"]]
        receipt_path = producer / "receipts" / (module + ".json")
        if digest(receipt_path) != selected["receipt_sha256"]:
            raise ValueError(f"The original receipt changed: {module}")
        receipt = json.loads(receipt_path.read_bytes())
        if (receipt["exit_code"] != 0 or not receipt["stable"]
                or not receipt["all_six_artifacts"]
                or receipt["source_and_imports_before"] != receipt["source_and_imports_after"]
                or receipt["compilerDistribution"]["lean_binary_sha256"] != COMPILER):
            raise ValueError(f"Original compiler receipt is not successful and stable: {module}")
        log = producer / "logs" / (module + ".log")
        if digest(log) != receipt["log_sha256"]:
            raise ValueError(f"Original compiler log changed: {module}")
        for original, checksum in receipt["source_and_imports_before"].items():
            path = input_path(original)
            if str(path) not in input_checks:
                input_checks[str(path)] = digest(path)
            if input_checks[str(path)] != checksum:
                raise ValueError(f"Current import/source bytes disagree with the original receipt: {module}")
        destination = evidence / "inherited" / selected["origin"]
        (destination / "receipts").mkdir(parents=True, exist_ok=True)
        (destination / "logs").mkdir(parents=True, exist_ok=True)
        shutil.copyfile(receipt_path, destination / "receipts" / receipt_path.name)
        shutil.copyfile(log, destination / "logs" / log.name)
    write(evidence / "inherited-qualification.json", {"project_sources": source_checks,
        "physical_artifacts": physical, "original_inputs": input_checks,
        "other_archive_variants_skipped": candidates_rejected,
        "status": "exact inherited source/compiler/import/output cohort verified",
        "acceptance": "dependency acceleration only; every owned root must compile fresh"})
    module_spec = importlib.util.spec_from_file_location("jain_common_ci", repo / "tools/lean/ci.py")
    ci = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(ci)
    check_owned(repo)
    if digest(lean) != COMPILER or set(OWNED) & set(req["selected_modules"]):
        raise ValueError("The compiler changed or a fresh research root was borrowed")
    # The ordinary explicit-module planner supports diagnostics without an audit.
    # No contribution with an empty audit list is fabricated.
    plan = ci.plan(repo, roots=tuple(OWNED))
    if (plan["whole_project"] or plan["roots"] != sorted(OWNED)
            or plan["audits"] != [] or plan["source_commit"] != actual_head
            or plan["source_sha256"] != OWNED):
        raise ValueError("The common diagnostic plan has an unexpected source or proof scope")
    write(evidence / "diagnostic-roots.json", {"roots_sha256": OWNED, "audits": [],
        "source_commit": actual_head, "acceptance": DIAGNOSTIC_ACCEPTANCE})
    run = evidence / "common-strict-run"
    run.mkdir()
    write(run / "plan.json", plan)
    for module in plan["roots"]:
        path = Path(*module.split(".")).with_suffix(".lean")
        target = evidence / "proof-source" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / path, target)
    for path in ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "tools/lean/ci.py"):
        target = evidence / "proof-source" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / path, target)
    os.environ["JAIN_REAL_LEAN"] = str(lean)
    os.environ["LEAN"] = str(lean)
    start = time.time()
    write(evidence / "strict-summary.json", {"status": "running", "source_commit": actual_head,
        "common_helper_sha256": digest(repo / "tools/lean/ci.py"), "started_unix": start,
        "audit_executed": False, "acceptance": DIAGNOSTIC_ACCEPTANCE})
    code = 1
    try:
        code = ci.strict_check(repo, state, run / "plan.json", run, 6000)
        return code
    finally:
        write(evidence / "strict-summary.json", {"status": "passed" if code == 0 else "failed",
            "source_commit": actual_head, "exit_code": code, "started_unix": start,
            "elapsed_seconds": time.time() - start,
            "common_helper_sha256": digest(repo / "tools/lean/ci.py"),
            "audit_executed": False, "acceptance": DIAGNOSTIC_ACCEPTANCE})


if __name__ == "__main__":
    raise SystemExit(main())
