#!/usr/bin/env python3
"""Prepare this contribution's owned evidence; never publish or package dependencies.

Requires the completed, source-bound development common-gate schema described
in reproduce.md. Every copied input is an explicit allowlisted regular file.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tempfile


PREFIX = "JainFirst.Unconditional.ContinuationNativeContinuity."
IMPLEMENTATIONS = ("Core", "Interfaces", "Families", "Paper", "EquationAdapter",
                   "RetainedAdapter", "PaperAdapter")
MODULES = tuple(PREFIX + name for name in (*IMPLEMENTATIONS, "Audit"))
AUDIT = PREFIX + "Audit"
ACTION = "continuation-maps--breaking-native-continuity"
DOCS = Path("docs/validation/continuation-native-continuity-440d")
MANIFEST = Path("ci/lean/contributions/continuation-native-continuity-440d.json")
CONFIGURATION = ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                 "tools/lean/ci.py", "tools/lean/lean_gate.py", MANIFEST.as_posix())
FACETS = ("olean", "olean.private", "olean.server", "ilean", "ir", "ir.sig")
PINS = {
    "primary_source_commit": "d66911d240fa17ae910f449fdb7a54b0c1396c82",
    "upstream_source_commit": "ce64be11f681e2d7f4a14d503af8c8fc723df174",
    "validation_commit": "400b278e117ad0536615737c1e2e3cf2d386ec48",
    "validation_tree": "a3088ffbf0e78b4c7674a8f3c141d68a4a60271a",
}
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
QUALIFICATION_JSON = (
    "full-predecessor-source-binding.json",
    "predecessor-unaffected-qualification.json",
    "predecessor-facet-delta-scope.json",
    "dependency-join.json",
)
REVIEW_TEXT = (
    "original-action.json", "proof-and-scope.md",
    "full-independent-source-review.md", "independent-cache-chain-review.md",
    "reproduce.md", "export-owned-evidence.py",
)
HARNESS_TEXT = ("run_common_fresh.py", "qualify.py", "import_parser.py", "check.py")
HEX256 = re.compile(r"[0-9a-f]{64}\Z")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def regular(root, relative):
    relative = Path(relative)
    require(not relative.is_absolute() and ".." not in relative.parts,
            f"Unsafe relative input: {relative}")
    p = root / relative
    require(not p.is_symlink() and stat.S_ISREG(p.stat().st_mode),
            f"Expected a regular non-symlink input: {p}")
    require(p.resolve().is_relative_to(root), f"Input escapes its root: {p}")
    return p


def json_bytes(data):
    return (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()


class Packet:
    def __init__(self):
        self.files = {}
        self.generated = {}

    def add(self, root, relative, destination, kind, expected=None, json_file=False):
        p = regular(root, relative)
        destination = Path(destination).as_posix()
        require(destination not in self.files and destination not in self.generated,
                f"Duplicate packet path: {destination}")
        measured = sha(p)
        if expected is not None:
            require(isinstance(expected, str) and HEX256.fullmatch(expected),
                    f"Invalid expected SHA-256: {p}")
            require(measured == expected, f"Input SHA-256 differs: {p}")
        self.files[destination] = {
            "path": p, "sha256": measured, "size": p.stat().st_size, "kind": kind,
        }
        if json_file:
            return json.loads(p.read_bytes())
        if p.suffix in (".md", ".py", ".toml", ".json", ".log", ".lean") or p.name == "lean-toolchain":
            p.read_bytes().decode("utf-8")
        return measured

    def generate(self, destination, value, kind):
        require(destination not in self.files and destination not in self.generated,
                f"Duplicate generated packet path: {destination}")
        self.generated[destination] = (json_bytes(value), kind)

    def stable(self):
        for item in self.files.values():
            p = item["path"]
            require(not p.is_symlink() and p.is_file() and
                    p.stat().st_size == item["size"] and sha(p) == item["sha256"],
                    f"Selected input changed during preparation: {p}")

    def materialize(self, output):
        require(not output.exists() and not output.is_symlink(),
                f"Destination already exists: {output}")
        output.parent.mkdir(parents=True, exist_ok=True)
        temporary = Path(tempfile.mkdtemp(prefix=output.name + ".preparing-", dir=output.parent))
        try:
            inventory = {}
            for name, item in self.files.items():
                target = temporary / name
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(item["path"], target)
                require(sha(target) == item["sha256"], f"Copy hash differs: {name}")
                inventory[name] = {k: item[k] for k in ("sha256", "size", "kind")}
            for name, (body, kind) in self.generated.items():
                target = temporary / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(body)
                inventory[name] = {"sha256": sha(target), "size": len(body), "kind": kind}
            manifest = temporary / "inventory.json"
            manifest.write_bytes(json_bytes({"schema": "jain-owned-evidence-inventory/v1",
                                             "files": inventory}))
            sums = {name: item["sha256"] for name, item in inventory.items()}
            sums["inventory.json"] = sha(manifest)
            (temporary / "SHA256SUMS").write_text(
                "".join(f"{value}  {name}\n" for name, value in sorted(sums.items())),
                encoding="utf-8")
            self.stable()
            require(not output.exists() and not output.is_symlink(),
                    f"Destination appeared during preparation: {output}")
            temporary.rename(output)
        finally:
            if temporary.exists():
                shutil.rmtree(temporary)


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


def validate_source_union(repo, union, source_hashes, expected_owned):
    require(union["validation_commit"] == PINS["validation_commit"] and
            union["validation_tree"] == PINS["validation_tree"] and
            union["primary_published_checkpoint"] == PINS["primary_source_commit"],
            "The invocation source union has different immutable pins")
    require(union["all_sources_match_validation_tree"] is True and
            union["verified_owned_module_count"] == len(MODULES),
            "The invocation does not certify the full owned source union")
    blobs = {}
    raw = git(repo, "ls-tree", "-r", "-z", PINS["validation_commit"], "--", "JainFirst", *CONFIGURATION)
    for row in raw.split(b"\0"):
        if row:
            header, name = row.split(b"\t", 1)
            _, kind, blob = header.split()
            if kind == b"blob":
                blobs[name.decode()] = blob.decode()
    modules = union["modules"]
    require(len(modules) == union["verified_project_module_count"],
            "Project source-union count is inconsistent")
    require(set(modules) == {m for m in source_hashes if m.startswith("JainFirst.")},
            "Project source union omits part of the recorded source cone")
    require({m for m, value in modules.items() if value["owned"]} == set(MODULES),
            "Source union has different module ownership")
    for module, value in modules.items():
        relative = module.replace(".", "/") + ".lean"
        require(blobs.get(relative) == value["git_blob"] and
                source_hashes[module] == value["source_sha256"],
                f"Source-union blob/hash mismatch: {module}")
    for module, expected in expected_owned.items():
        require(modules[module]["source_sha256"] == expected["sha256"] and
                modules[module]["git_blob"] == expected["git_blob"],
                f"Owned union differs from published proof: {module}")
    require(union["configuration_git_blobs"] == {name: blobs[name] for name in CONFIGURATION},
            "Source-union configuration differs from the validation tree")
    for name in CONFIGURATION:
        require(git(repo, "hash-object", "--", name).decode().strip() == blobs[name],
                f"Current configuration differs from validation source: {name}")


def prepare(args):
    repo, run, build = (p.resolve(strict=True) for p in (args.repo, args.run, args.build_dir))
    output = args.output.resolve()
    require(not output.exists() and not output.is_symlink(),
            f"Destination already exists: {output}")
    require(not output.is_relative_to(run) and not output.is_relative_to(build) and
            not output.is_relative_to(repo), "Choose an output outside the source/run/build directories")
    completion = args.completion.absolute()
    require(completion.name == "common-gate-active.json" and
            completion.parent.resolve() == build,
            "Use the build directory's common-gate-active.json completion pointer")
    packet = Packet()
    done = packet.add(build, completion.name, "run/completion.json", "completion", json_file=True)
    require(done.get("status") == "finished" and done.get("exit_code") == 0 and
            done.get("inputs_stable") is True and Path(done["run"]).resolve() == run,
            "The requested common gate has not finished successfully with stable inputs")
    inputs = packet.add(repo, DOCS / "validation-inputs.json", "source/validation-inputs.json",
                        "source-pins", json_file=True)
    require(all(inputs.get(k) == v for k, v in PINS.items()), "Unexpected validation source pins")
    require(git(repo, "rev-parse", PINS["validation_commit"] + "^{tree}").decode().strip()
            == PINS["validation_tree"], "Validation Git tree differs")
    manifest = packet.add(repo, MANIFEST, "source/contribution.json", "contribution", json_file=True)
    require(manifest == {"action": ACTION,
                         "roots": [PREFIX + name for name in IMPLEMENTATIONS], "audits": [AUDIT]},
            "The contribution manifest is not the exact seven implementations and audit")
    expected_owned = {item["path"][:-5].replace("/", "."): item for item in inputs["owned_sources"]}
    require(len(inputs["owned_sources"]) == len(MODULES) and set(expected_owned) == set(MODULES),
            "The validation source inventory is not exactly the eight owned roots")
    source_hashes = {}
    for module in MODULES:
        item = expected_owned[module]
        relative = Path(module.replace(".", "/") + ".lean")
        require(item["path"] == relative.as_posix(), f"Unexpected source path for {module}")
        source_hashes[module] = packet.add(repo, relative, "source/" + relative.as_posix(),
                                         "owned-source", expected=item["sha256"])
        for pin in (PINS["primary_source_commit"], PINS["validation_commit"]):
            body = git(repo, "show", pin + ":" + relative.as_posix())
            require(hashlib.sha256(body).hexdigest() == item["sha256"],
                    f"Immutable source body differs: {pin}:{relative}")
    plan = packet.add(run, "plan.json", "run/plan.json", "common-gate-plan", json_file=True)
    require(plan["action"] == ACTION and len(plan["roots"]) == len(MODULES) and
            set(plan["roots"]) == set(MODULES) and plan["audits"] == [AUDIT] and
            plan["whole_project"] is False and plan["source_sha256"] == source_hashes,
            "The common gate does not plan exactly the pinned eight roots")
    results = packet.add(run, "strict-results.json", "run/strict-results.json",
                         "exact-common-receipts", json_file=True)
    records = results["records"]
    require(results["audits"] == [AUDIT] and len(records) == len(MODULES) and
            {record["module"] for record in records} == set(MODULES),
            "The common gate is missing or duplicating owned root receipts")
    inherited = packet.add(run, "strict-inherited.json", "run/strict-inherited.json",
                           "inherited-hashes-only", json_file=True)
    require(inherited["inputs_stable"] is True and len(inherited["owned_roots"]) == len(MODULES)
            and set(inherited["owned_roots"]) == set(MODULES),
            "Inherited common-gate inputs were not stable or ownership differs")
    invocation = packet.add(run, "invocation.json", "run/invocation.json",
                            "source-bound-invocation", json_file=True)
    require(invocation.get("exit_code") == 0 and invocation.get("inputs_stable") is True
            and "finished_unix" in invocation and invocation["compiler_sha256"] == COMPILER,
            "Incomplete, unstable, or unexpected common-gate invocation")
    for key in ("source_sha256", "configuration_sha256", "harness_sha256"):
        require(invocation[key + "_before"] == invocation[key + "_after"],
                f"Invocation {key} changed during the gate")
    require(invocation["source_union"] == invocation["source_union_after"],
            "Source union changed during the gate")
    require(invocation["plan_sha256"] == packet.files["run/plan.json"]["sha256"] and
            invocation["contribution_sha256"] == packet.files["source/contribution.json"]["sha256"],
            "Invocation is bound to another plan or manifest")
    require(plan["source_commit"] == invocation["source_union"]["actual_local_head"],
            "Plan source commit differs from measured local source union")
    validate_source_union(repo, invocation["source_union"],
                          invocation["source_sha256_before"], expected_owned)
    for record in records:
        module = record["module"]
        require(record.get("status") == "passed" and record.get("exit_code") == 0 and
                record.get("inputs_stable") is True and record["source_sha256"] == source_hashes[module]
                and record["compiler_sha256"] == COMPILER,
                f"Owned root lacks a passed, stable, pinned receipt: {module}")
        require("-DwarningAsError=true" in record["compiler_command"],
                f"Owned root was not compiled with strict warnings: {module}")
        output_names = {"strict/" + module.replace(".", "/") + "." + facet for facet in FACETS}
        require(set(record["outputs_sha256"]) == output_names,
                f"Output inventory is not exactly the six owned facets: {module}")
        packet.add(run, "logs/" + module + ".log", "logs/" + module + ".log",
                   "owned-log", expected=record["log_sha256"])
        for name in sorted(output_names):
            packet.add(run, name, name, "owned-output", expected=record["outputs_sha256"][name])
        packet.generate("receipts/" + module + ".json", record, "owned-receipt-value")
    for name in QUALIFICATION_JSON:
        packet.add(build, name, "provenance/" + name, "qualification-text-only", json_file=True)
    harness = invocation["harness_sha256_before"]
    for name, key in (("run_common_fresh.py", "driver_sha256"),
                      ("qualify.py", "qualification_script_sha256"),
                      ("import_parser.py", "import_parser_sha256")):
        require(name in HARNESS_TEXT, "Unexpected harness input")
        packet.add(build, name, "harness/" + name, "development-harness-text", expected=harness[key])
    packet.add(build, "check.py", "harness/check.py", "diagnostic-harness-text")
    for name, key in (("ci.py", "ci_sha256"), ("lean_gate.py", "gate_sha256")):
        packet.add(repo, Path("tools/lean") / name, "harness/" + name,
                   "unchanged-common-harness", expected=harness[key])
    for name, expected in invocation["configuration_sha256_before"].items():
        require(name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"),
                f"Unexpected configuration path: {name}")
        packet.add(repo, name, "source/" + name, "configuration", expected=expected)
    require(set(invocation["configuration_sha256_before"]) ==
            {"lean-toolchain", "lakefile.toml", "lake-manifest.json"},
            "Incomplete configuration binding")
    for name in REVIEW_TEXT:
        packet.add(repo, DOCS / name, "review/" + name, "owned-review-and-reproduction")
    packet.generate("export-verification.json", {
        "schema": "jain-native-continuity-owned-export/v1", "action": ACTION,
        "source_pins": PINS, "source_sha256": source_hashes, "owned_modules": list(MODULES),
        "compiler_sha256": COMPILER, "run": str(run), "source_commit": plan["source_commit"],
        "owned_output_facet_count": len(MODULES) * len(FACETS),
        "imported_binary_bodies_included": False, "peer_archives_included": False,
        "receipt_note": "strict-results.json is copied byte-for-byte; per-module JSON preserves each exact record value",
        "acceptance": "owned compiler evidence; independent executed-audit, contract, artifact and integration review required",
    }, "export-verification")
    packet.stable()
    if args.check_only:
        print(json.dumps({"status": "checked-only", "copied_files": 0,
                          "selected_files": len(packet.files), "owned_roots": len(MODULES)}))
    else:
        packet.materialize(output)
        print(json.dumps({"status": "prepared-review-required", "output": str(output),
                          "owned_roots": len(MODULES), "owned_facets": len(MODULES) * len(FACETS)}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--run", required=True, type=Path)
    parser.add_argument("--build-dir", required=True, type=Path)
    parser.add_argument("--completion", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    try:
        prepare(args)
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as error:
        print(f"Evidence preparation refused: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
