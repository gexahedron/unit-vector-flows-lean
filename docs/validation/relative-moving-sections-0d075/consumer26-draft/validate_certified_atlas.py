#!/usr/bin/env python3
"""Draft twenty-five certified compact atlas implementations plus audit; final dependency pins are pending."""

import argparse
import gzip
import hashlib
import importlib.util
import json
import os
import re
from pathlib import Path, PurePosixPath
import shutil
import stat
import subprocess
import tarfile
import time
import urllib.error
import urllib.request
import zipfile

# The build-owned final admission module is imported only after exact pins pass.

REPOSITORY = "gexahedron/unit-vector-flows-lean"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
REQUIREMENTS = "95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c"
COMMON = "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be"
OWNED = {"JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets":"5a20a18c10dc821e1928f2dc239d6f2206039d38126da0490055b6ef1b472d34","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedAtlas":"6f88ccf54ccf8e5c38c64766bf6e1c43c3c940d2ddb2e27b83ab7df46b73a0f0","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedAtlasAudit":"ced4aa2845ce340051517e7d956f68532288f66a780275b743f8ecb9cbfac2fb","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds":"8379e2f2aae89a02276a4b1f95af3ea6f487cb895adb28d4abc2a8d57e063cae","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm":"e2443f986841b6a2f94d7f330c77ae166f99c5545dba43cc04ce7795811f5712","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedReference":"dea76456994b5180b7b265d69614e7de2fe8bd7b5f09eb716bbe9d30acd7ecea","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficientTail":"f498e27b0c68bbc34b48ffbdd972c75d639fb6a9607196337a2f2b503ff235c9","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm":"36912c96beab0eeb520a44076d3235eed4a52ed7af20b3a86131d5297cabe9a9","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction":"75f68604ca279de08b9910631542905a2a813de984183e1b0d69fbeb5b2348e8","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEndJets":"6e146fd7f3212ef1dbece93fd439c344ae980ad04cfd6197c9fc1404438ef4d4","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy":"4b2301c7a94ebcd0ef8dc82e7293d1986fc76a7098275c28017d812aaf2b1ecf","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment":"613559b378446a48d3ff19fa0c3390680e8efc9f31509aef517f5f79417ad6c4","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactGeometryAttachment":"8d8a44894994536396eac2f60df95c746ba53e25a24aeb54a121d82916f97fb8","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactLimitReadout":"e13b018c49a33a11a08d0da58ab8ed6deb8a626205693916f82a1c031608d601","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage":"a75ad1a7289dd976ecb4d55b247024958b28da5dbcde172ca73cbf71a395bfd7","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery":"d2585d49954ef2ce2d67693d4ed790ff28aa0abfabe82ae96eed1a1a50447ead","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds":"efb91436229a278a7267e72c7e43099da210ba5426d49ff2f2d1ea1d4fbb6962","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactOperatorCoefficients":"456cb25b58bae93d53faf0d039fbd0641926f68e11da4cffa9d56d5eed3cf44b","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedAtlas":"d57add81f2f48c3a8d52ffc6780b8aa9f9e72ff7107e73705c850a577c26c34d","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence":"76477fc11c32af37dfe5792b459350e052cb294fd7d307b8112fa57e4914157a","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedRecovery":"b95fb4cdbe0277c50e21af52e9635c428fd37f8524bb4b37b3a2f55c709f3981","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReferenceRetain":"4e5f75b5860b1e083e4303a6484307cfb04474793230d68db09ec4d5bdf7f260","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity":"a223170a9599d8087a7b112af083143597ed696a923c9385049861d34ff1ed82","JainFirst.Pairwise.NativeRelativeContinuationSectionCompactSignedFrame":"33af9098fd7e743920420791dc6a86028b4b3853f6bb477a75564246bfc42555","JainFirst.Pairwise.NativeRelativeContinuationSectionFixedZero":"b6263b96903d618ad57efefdd0f9b012caab5df0cbcf407a9f18a34c89e694d8","JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph":"e285e84b38f58643b401cfdfe430faedf35135a7ebe75562ea42f499fed8b53e"}
ACCEPTANCE = "Fresh scoped strict compilation including the named exhaustive audit; independent actual-origin inventory reconciliation remains a separate acceptance gate."
PROOF = '13a8d42eaa2f68da16a8aba38afc44d61a694712'
MANIFEST = 'ci/lean/contributions/compact-certified-native-atlas-0d075.json'
MANIFEST_SHA = '6e0b81763441f6475d93e9e52729fc1e7e76c4fee9a0ca8c3df8e3712788fb4e'
AUDITS = ['JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedAtlasAudit']
ACTION = 'continuation-analysis--parameter-sections'
FINAL_EXTENSION_SHA = "PENDING_QUALIFIED_EIGHTY_TWO_PROJECT_SIX_EXTERNAL_EXTENSION"
FINAL_PROVIDER_SHA = "PENDING_EXACT_CERTIFIED_DEPENDENCY_PROVIDER_PINS"
FINAL_ADMISSION_SHA = "PENDING_REVIEWED_CERTIFIED_ADMISSION_MODULE"
EXPECTED_ADDITIONAL_PROJECTS = 82
EXPECTED_ADDITIONAL_EXTERNALS = 6
EXPECTED_PROJECT_FAMILIES = 2538
EXPECTED_EXTERNAL_FAMILIES = 1059
EXPECTED_ARTIFACT_PARTS = 21582
CONFIGS = {'lake-manifest.json': '540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10', 'lakefile.toml': '112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d', 'lean-toolchain': '582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a', 'tools/lean/ci.py': '8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be', 'tools/lean/lean_gate.py': '83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e'}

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
    if (actual != OWNED or digest(repo / "tools/lean/ci.py") != COMMON or
            digest(repo / MANIFEST) != MANIFEST_SHA or
            any(digest(repo / path) != checksum for path, checksum in CONFIGS.items())):
        raise ValueError("The twenty-six reviewed sources, contribution or unchanged common/configuration bytes differ")


CORE_PARTS = {'Init.ilean': 'd1ef48eba0e0c02a69d28f6f004167077a2a9f823b2c49cf0d667d2649f94b0e', 'Init.ir': '2c3957a9e2c00bfc6836caa59b9bc39c52ade6919c35d63da1b5bf50757d8d40', 'Init.ir.sig': '8e65491dcd1384cb918f53a388265ccca9f94313a29dd38c3e518bb9073bd241', 'Init.olean': 'e619b6b24a1bf6a1b961271e047545ebe2c15a5e642f3c08033cb2f9a7accafd', 'Init.olean.private': '021365e7072e428321e32edf3e6e15175c81367327f6d2f9c7cad1f1fc553e3c', 'Init.olean.server': '53190309a3f7c39fa00c2783518b73663d0532957dc37e1631d04672335e2999', 'Lean.ilean': '5b554f08100bc82ab76e8d7b126b5dba773f1ec59e875f416fa7d2c1eaf04ca0', 'Lean.ir': 'ccb45d8b0732f4e976348cb9e0c4eafd89ef22d3a230f034723713874752eb4f', 'Lean.ir.sig': '2c39c1e6202d380a40a3293370945ff1e97b09b33883138529154fa01bcb1ae9', 'Lean.olean': '43a7f55f4bec7d36995b192458dcec538d6cdb76dd915b3c39ebce74219dacf2', 'Lean.olean.private': '9e242bf053bfab6600ee3e1e01b73b72e71fc998109a1e91f8e008526a23e015', 'Lean.olean.server': '6ebefbb244288f42adc97ffc05ba1740aeb6084dc9614f99911cae033821e153'}

def check_core(prefix):
    actual = {str(prefix / "lib/lean" / name): digest(prefix / "lib/lean" / name)
              for name in CORE_PARTS}
    if {name: actual[str(prefix / "lib/lean" / name)] for name in CORE_PARTS} != CORE_PARTS:
        raise ValueError("The exact standard Init/Lean companion families differ")
    return actual


def check_final_admission_pins(extension_path, packet_path):
    """Check exact final bytes without importing admission code or invoking Lean."""
    pins = (FINAL_EXTENSION_SHA, FINAL_PROVIDER_SHA, FINAL_ADMISSION_SHA)
    if not all(re.fullmatch(r"[0-9a-f]{64}", value) for value in pins):
        raise ValueError("Final certified dependency extension/provider/admission pins are pending; "
                         "no cache bootstrap or Lean check can run")
    admission = Path(__file__).with_name("certified_atlas_dependencies.py")
    for path, checksum, label in (
            (admission, FINAL_ADMISSION_SHA, "reviewed final admission module"),
            (extension_path, FINAL_EXTENSION_SHA, "qualified 82-project/6-external extension"),
            (packet_path, FINAL_PROVIDER_SHA, "exact final provider pins")):
        if not path.is_file() or digest(path) != checksum:
            raise ValueError("Missing or changed " + label)
    return admission


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--requirements", required=True, type=Path)
    parser.add_argument("--proof-sha", required=True)
    parser.add_argument("--extension", required=True, type=Path)
    parser.add_argument("--packets", required=True, type=Path)
    parser.add_argument("--check-admission-only", action="store_true")
    args = parser.parse_args()
    admission = check_final_admission_pins(args.extension, args.packets)
    if args.check_admission_only:
        print("Final dependency pin bytes are present; no admission, cache or Lean check was run.",
              flush=True)
        return 0
    import certified_atlas_dependencies as extension_transport
    if (Path(extension_transport.__file__).resolve() != admission.resolve() or
            extension_transport.EXTENSION_SHA != FINAL_EXTENSION_SHA or
            extension_transport.PINS_SHA != FINAL_PROVIDER_SHA):
        raise ValueError("The final admission module does not expose the reviewed exact pins")
    repo = args.repo.resolve()
    actual_head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    if actual_head != args.proof_sha or args.proof_sha != PROOF:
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
    extension, req, extension_raw = extension_transport.load_extension(
        args.extension, req, OWNED, PROOF, repo / MANIFEST)
    if (hashlib.sha256(extension_raw).hexdigest() != FINAL_EXTENSION_SHA or
            extension["source_commit"] != PROOF or extension["owned_sources"] != OWNED or
            extension["contribution_sha256"] != MANIFEST_SHA or
            extension["baseline_requirements_sha256"] != REQUIREMENTS or
            len(extension["additional_modules"]) != EXPECTED_ADDITIONAL_PROJECTS or
            len(extension["additional_external_boundaries"]) != EXPECTED_ADDITIONAL_EXTERNALS or
            len(req["selected_modules"]) != EXPECTED_PROJECT_FAMILIES or
            len(req["external_boundaries"]) != EXPECTED_EXTERNAL_FAMILIES or
            sum(len(parts) for parts in req["expected_artifacts"].values()) != EXPECTED_ARTIFACT_PARTS or
            set(OWNED) & set(req["selected_modules"])):
        raise ValueError("The final certified extension has an unexpected source or inherited scope")
    state = repo / ".lean-ci" / "compact-certified-atlas-0d075"
    evidence = state / "evidence"
    downloads = state / "downloads"
    downloads.mkdir(parents=True, exist_ok=True)
    evidence.mkdir(parents=True, exist_ok=True)
    (evidence / "baseline-inherited-cohort-requirements.json").write_bytes(raw)
    (evidence / "cohort-extension.json").write_bytes(extension_raw)
    write(evidence / "exact-inherited-cohort-requirements.json", req)
    shutil.copyfile(extension_transport.__file__, evidence / "executed-admission.py")
    shutil.copyfile(extension_transport.transport.__file__, evidence / "executed-transport.py")
    shutil.copyfile(__file__, evidence / "executed-validator.py")
    context = {"proof_source_commit": actual_head, "owned_roots_sha256": OWNED,
        "audit_requested": AUDITS, "contribution": MANIFEST, "action": ACTION,
        "validation_kind": "twenty-five implementations and their exhaustive audit",
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_REF")},
        "compiler_sha256": COMPILER, "baseline_requirements_sha256": REQUIREMENTS,
        "requirements_sha256": digest(evidence / "exact-inherited-cohort-requirements.json"),
        "extension_sha256": extension_transport.EXTENSION_SHA,
        "dependency_provider_pins_sha256": FINAL_PROVIDER_SHA,
        "admission_module_sha256": FINAL_ADMISSION_SHA,
        "additional_project_families": EXPECTED_ADDITIONAL_PROJECTS,
        "additional_external_families": EXPECTED_ADDITIONAL_EXTERNALS,
        "acceptance": ACCEPTANCE}
    write(evidence / "context.json", context)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=repo, text=True).strip())
    lean = prefix / "bin" / "lean"
    if digest(lean) != COMPILER:
        raise ValueError("The compiler binary is not the independently reviewed release")
    write(evidence / "standard-toolchain-parts.json", {"compiler_sha256": COMPILER,
        "physical_parts": check_core(prefix),
        "origin": "Exact companion hashes independently verified for accepted moving run48454697679"})
    restore_mathlib(repo, state, evidence, prefix)
    restore_tauceti(req, repo, state, evidence, prefix)
    check_owned(repo)
    check_core(prefix)
    if digest(lean) != COMPILER:
        raise ValueError("The compiler changed during cache restoration")
    extra_producers, extra_stage_paths = extension_transport.restore_packets(
        args.packets, extension, downloads, evidence)
    archives = {label: download(label, downloads, evidence) for label in PINS}
    os.environ.pop("GH_TOKEN", None)
    os.environ.pop("GITHUB_TOKEN", None)
    expanded = {label: checked_zip(archives[label], downloads / label) for label in PINS}
    expanded.update(extra_producers)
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
    for relative, path in sorted(extra_stage_paths.items()):
        stage(relative, path.read_bytes())
    if set(staged) != set(wanted):
        write(evidence / "missing-staged-parts.json", sorted(set(wanted) - set(staged)))
        raise ValueError("Pinned producer artifacts do not contain the full exact project cohort")
    actual_project_parts = {path.relative_to(built).as_posix()
        for path in [*(built / "JainFirst").rglob("*"), *built.glob("JainFirst.*")]
        if path.is_file()}
    if actual_project_parts != set(wanted):
        raise ValueError("The project namespace contains missing or unqualified extra files")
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
        if (receipt["module"] != module or receipt["packageOptions"] != [] or
                receipt["packageConfiguration"] != {} or
                receipt["compilerDistribution"]["release"] != "v4.36.0" or
                receipt["warningAsError"] is not selected["warningAsError"]):
            raise ValueError(f"Original compiler recipe differs: {module}")
        recorded_outputs = {}
        for path, checksum in receipt["artifacts"].items():
            matches = [suffix for suffix in SUFFIXES
                       if path.endswith("/" + module.replace(".", "/") + suffix)]
            if len(matches) != 1 or matches[0] in recorded_outputs:
                raise ValueError(f"Ambiguous original six-part output path: {module}")
            recorded_outputs[matches[0]] = checksum
        if recorded_outputs != req["expected_artifacts"][module]:
            raise ValueError(f"Original output-family record differs: {module}")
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
    # This is the ordinary contribution planner with the real nonempty audit manifest.
    plan = ci.plan(repo, contribution=repo / MANIFEST)
    if (plan["whole_project"] or plan["roots"] != sorted(OWNED) or
            plan["audits"] != AUDITS or plan["action"] != ACTION or
            plan["source_commit"] != actual_head or plan["source_sha256"] != OWNED):
        raise ValueError("The common contribution plan has an unexpected source or audit scope")
    write(evidence / "contribution-roots.json", {"roots_sha256": OWNED, "audits": AUDITS,
        "source_commit": actual_head, "contribution_path": MANIFEST,
        "contribution_sha256": MANIFEST_SHA, "acceptance": ACCEPTANCE})
    run = evidence / "common-strict-run"
    run.mkdir()
    write(run / "plan.json", plan)
    for module in plan["roots"]:
        path = Path(*module.split(".")).with_suffix(".lean")
        target = evidence / "proof-source" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / path, target)
    for path in (*CONFIGS, MANIFEST):
        target = evidence / "proof-source" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / path, target)
    os.environ["JAIN_REAL_LEAN"] = str(lean)
    os.environ["LEAN"] = str(lean)
    start = time.time()
    write(evidence / "strict-summary.json", {"status": "running", "source_commit": actual_head,
        "common_helper_sha256": digest(repo / "tools/lean/ci.py"), "started_unix": start,
        "audit_requested": AUDITS, "acceptance": ACCEPTANCE})
    code = 1
    try:
        strict_code = ci.strict_check(repo, state, run / "plan.json", run, 6000)
        check_owned(repo)
        check_core(prefix)
        if digest(lean) != COMPILER:
            raise ValueError("Compiler identity changed during fresh strict checks")
        code = strict_code
        return code
    finally:
        results_path = run / "strict-results.json"
        results = json.loads(results_path.read_bytes()) if results_path.is_file() else {"records": []}
        audit_rows = [row for row in results["records"] if row["module"] in AUDITS]
        write(evidence / "strict-summary.json", {"status": "passed" if code == 0 else "failed",
            "source_commit": actual_head, "exit_code": code, "started_unix": start,
            "elapsed_seconds": time.time() - start,
            "audit_executed": any(row.get("command") for row in audit_rows),
            "audit_record_status": {row["module"]: row["status"] for row in audit_rows},
            "common_helper_sha256": digest(repo / "tools/lean/ci.py"),
            "audit_requested": AUDITS, "acceptance": ACCEPTANCE})


if __name__ == "__main__":
    raise SystemExit(main())
