#!/usr/bin/env python3
"""Check saved strict evidence for the original global disc preglue action.

This never invokes Lean, changes a blueprint node, or accepts the mathematics.
It aggregates source-identical fresh passes from separate private build runs.
For complete coverage each implementation bundle must also be exactly the six
files imported by a successful, reviewed Audit4b50 run. The audit's complete
actual-origin traversal includes private and generated declarations.

The two paper heads accept each supplied original StripDiscReading for the
ordinary or trine fibre, retaining that reading's node and scale projections.
Final acceptance also requires independent mathematical review of their full
types, the six original definition dumps, and the original action contract.

Example, from this checkout::

    python3 tools/lean/verify_disc_preglue_closeness_4b50.py \
      --build-root /home/agent/jain-4b50/build --output /tmp/disc-evidence.json

Exit codes: 0 = complete authenticated hosted scoped evidence; 2 = explicitly
partial evidence; 1 = invalid inventory/evidence. Private receipts remain
progress evidence until their transitive provenance is independently closed.
No result substitutes for independent original-contract/evidence review.

Hosted verification additionally takes --hosted-evidence DIR (the extracted
packet), --hosted-run-metadata JSON and --hosted-artifact-metadata JSON (raw
GitHub API snapshots), and --hosted-artifact-zip ZIP (the downloaded artifact).
If the checked integration commit is absent locally, supply the raw Git commit
API snapshot with --hosted-integration-metadata JSON to verify its two parents.
Borrowed binaries deliberately omitted by the scoped packet are checked at
the authenticated producer by the unchanged common checker and Lake; they
are never described as independently rehashed locally.

For an extracted archive, --path-map OLD=NEW explicitly relocates recorded
absolute paths. All bytes must still be present; no missing artifact is waived.
The audit source pin below must be deliberately refreshed only after reviewing
an audit-source change. Ordinary theorem proof repairs need no pin change.
"""

from __future__ import annotations

import argparse
import collections
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
from typing import Any
import zipfile


PREFIX = "JainFirst.Unconditional.DiscCollarPreglueCloseness"
ACTION = "collar-coverage--disc-slice-preglue-closeness"
AUDIT = PREFIX + ".Audit4b50"
BASELINE = "cd1598997c9a2424672a254c4079ef8789996640"
COMPILER_SHA256 = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
AUDIT_SHA256 = "5e60739f628166972b6a4f1f0a61bcebefe3c9e962839a4efa10a9b035af9f2d"
MANIFEST_SHA256 = "c573953773b9e51c2279633947e7034a684d00d1956de15f0198df15a860f662"
CONTRACT_SHA256 = "39b7d38f9da0622438bffd45a7b24646af996d9a59e9abe4a50b2819245bed89"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_MEMORY_MIB = {"1500", "4000", "10000"}
COMMON_HASHES = {
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
}
HOSTED_HASHES = {
    "tools/lean/disc_preglue_closeness_evidence_4b50.py":
        "6118d17008cf69cfee20a99ffe5ba3026bd2ec61fc6a2c734553a94b63d9b8dd",
    ".github/workflows/disc-preglue-closeness-check-4b50.yml":
        "674ff77831bfe16ff1acc93c9884106e4b904081d775b21577e80d5fd319634e",
}
HOSTED_SCHEMA = "disc-preglue-closeness-scoped-check-evidence-4b50/v1"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
PUBLIC_HEADS = {
    "AffineCapture": "boundedDiscCapture_of_affineMass",
    "Anchor": "discOuterAnchorStraightened",
    "AnnularArea": "boundaryAffine_dist_same_node annularAreaSmall_of_discMass",
    "AnnularGradient": "discAnnularGradientSmall_of_capturedMass",
    "AreaFromCapture": "annularAreaSmall_of_originalCapture",
    "CaptureToTails": "boundedDiscCapture_of_originalSmallExterior",
    "CompareAnnulus": "boundaryAffine_sideCoordinate_readback nativePhysicalAnnulusCloseToChord",
    "CompareCore": "nativeRescaledCoreCompare",
    "CompareExterior": "nativePhysicalExteriorCloseToChord",
    "ComparePhysicalCore": "physicalInsertionCore_readback nativePhysicalCoreCompare",
    "CoreExhaustion": "discCoreExhaustion_of_originalJets",
    "CoreExteriorAssembly": "nativeWholeSquareClose_of_core_and_chordExterior",
    "CoreMass": "discCoreMassTendsto_of_straightenedJets",
    "CoreReadback": "discCoreMassTendsto_of_originalJets",
    "Exterior": "exteriorClose_of_boundedDiscCapture",
    "ExteriorMass": "smallOriginalMass_outside_discFootprint",
    "HalfAnnulus": (
        "halfAnnulus_norm_sub_le_of_uniform_derivative "
        "halfAnnulus_norm_sub_le_of_scaled_derivative boundaryAffine_unit_readout_derivative"
    ),
    "HomogeneousShell": "discHomogeneousShellSmall_of_originalShell",
    "MarkedDiscArea": "actualMarkedDisc_halfPlane_smooth_area",
    "MixedFilterReadback": "locallyUniformOn_of_native_mixedFilter",
    "MovingCenterCore": "boundaryAffine_add_longitudinal nativeRescaledReadback_after_actualRecenter",
    "OriginalConvergence": (
        "locallyUniformOn_of_compact_relativeClosed nativeWholeSquareClose_of_originalReading "
        "nativeWholeSquareClose_of_retainedReading"
    ),
    "PaperApplication": "ordinaryWholeSquareClose_of_suppliedReading trineWholeSquareClose_of_suppliedReading",
    "PaperGeometry": (
        "ordinaryFibreDisc_area_two_pi ordinaryDisc_chordInitial_discrete "
        "trineFibreDisc_area_two_pi trineDisc_chordInitial_discrete"
    ),
    "PaperMarkedArea": "nativeWholeSquareClose_of_originalMarkedDiscArea",
    "PaperNative": "nativeWholeSquareClose_of_originalOneDiscConvergence",
    "PhysicalOutsideAssembly": "nativePhysicalOutside_of_originalAnnulus_and_exterior",
    "PreglueCore": "nativePreglueRescaledCoreUniform",
    "PreglueExterior": "nativeCutoffCoordinate_near_mark nativePreglueCloseToChord_outside_scaledCore",
    "Radial": "discAnnularRadialClose_in_originalChart",
    "RadialFromCapture": "nativeDiscAnnulusClose_from_originalCapture",
    "Shell": "discAnnularShellSmall_of_gradient",
    "StraightenedJets": "discCoreStraightenedJets_of_original",
    "TailMass": "exteriorMassSmall_of_boundedDiscCapture",
    "TimeTransfer": "actualBoundaryFlow_uniform actualBoundaryUnit_time actualBoundaryUnit_time_close",
    "WholeSquareReadback": "nativeWholeSquareClose_of_originalPhysical",
}
EXPECTED = {
    PREFIX + "." + suffix: {
        PREFIX + (".HalfAnnulus" if suffix == "HalfAnnulus" else "") + "." + head: "theorem"
        for head in heads.split()
    }
    for suffix, heads in PUBLIC_HEADS.items()
}
REQUIRED = {name: (origin, kind) for origin, heads in EXPECTED.items() for name, kind in heads.items()}
DEFINITIONS = {
    "JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.node",
    "JainFirst.Unconditional.DiscNativeConvergence.StripDiscReading.scale",
    "JainFirst.NativeDiscFacePreglue.fibreDisc",
    "JainFirst.NativeDiscFacePreglue.fibrePreglue",
    "JainFirst.NativeDiscFacePreglue.ordinaryPreglue",
    "JainFirst.NativeDiscFacePreglue.trineFibrePreglue",
}


class EvidenceError(Exception):
    """An explicit unmet evidence requirement, never a successful check."""


def require(condition: Any, message: str) -> None:
    if not condition:
        raise EvidenceError(message)


def canonical_sha(value: Any) -> str:
    data = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    return hashlib.sha256(data).hexdigest()


def valid_sha(value: Any) -> bool:
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def strip_lean_comments_and_strings(text: str) -> str:
    """Preserve newlines while masking nested comments and string contents.

    This scanner supports the imports and declarations used by this inventory;
    it is not a replacement for Lean's parser or the compiled actual-origin audit.
    """
    out, i, depth = [], 0, 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            out.extend(" " * (end - i))
            i = end
        elif text[i] == '"':
            out.append(" ")
            i += 1
            while i < len(text) and text[i] != '"':
                if text[i] == "\\" and i + 1 < len(text):
                    out.extend("  ")
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            require(i < len(text), "unterminated Lean string in source scan")
            out.append(" ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    require(depth == 0, "unterminated Lean comment in source scan")
    return "".join(out)


def imports_of(clean: str) -> list[str]:
    result = []
    for match in re.finditer(r"(?m)^\s*(?:(?:public|meta)\s+)*import\s+([^\n]+)", clean):
        words = match.group(1).split()
        if words and words[0] == "all":
            words = words[1:]
        require(words and all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", w) for w in words),
                "unsupported import syntax: " + match.group(0).strip())
        result.extend(words)
    if not re.search(r"(?m)^\s*prelude\s*$", clean):
        result.insert(0, "Init")
    return list(dict.fromkeys(result))


def declarations_of(clean: str) -> dict[str, Any]:
    stack: list[tuple[str, str]] = []
    public, private, anonymous = {}, {}, 0
    for line in clean.splitlines():
        line = re.sub(r"^\s*(?:@\[[^]]*\]\s*)*", "", line).strip()
        namespace = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$", line)
        if namespace:
            stack.append(("namespace", namespace.group(1)))
            continue
        section = re.match(r"^(?:(?:public|noncomputable|private)\s+)*section(?:\s+(\w+))?\s*$", line)
        if section:
            stack.append(("section", section.group(1) or ""))
            continue
        end = re.match(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$", line)
        if end:
            require(bool(stack), "unmatched end in source inventory")
            _, label = stack.pop()
            require(end.group(1) is None or end.group(1) == label, "unexpected end label in source inventory")
            continue
        decl = re.match(
            r"^((?:(?:public|private|local|protected|noncomputable|unsafe|partial)\s+)*)"
            r"(theorem|lemma|def|abbrev|opaque|axiom|instance|structure|inductive)\b(.*)$", line)
        if not decl:
            continue
        modifiers, kind, tail = decl.groups()
        name = re.match(r"\s+([A-Za-z_][A-Za-z0-9_'.]*)", tail)
        if kind == "instance" and not name:
            anonymous += 1
            continue
        require(name is not None, "unnamed or unsupported declaration in source inventory: " + line)
        prefix = ".".join(label for tag, label in stack if tag == "namespace")
        fullname = prefix + "." + name.group(1) if prefix else name.group(1)
        kind = "theorem" if kind == "lemma" else kind
        kind = "definition" if kind in {"def", "abbrev", "instance"} else kind
        target = private if any(word in modifiers.split() for word in ("private", "local")) else public
        require(fullname not in target, "duplicate source declaration: " + fullname)
        target[fullname] = kind
    require(not any(tag == "namespace" for tag, _ in stack), "unclosed namespace in source inventory")
    return {"public": public, "private": private, "anonymous": anonymous}


class Verifier:
    def __init__(self, repo: Path, maps: list[str]):
        self.repo = repo.resolve()
        self.maps = []
        for item in maps:
            require("=" in item, "path map must be OLD=NEW")
            old, new = item.split("=", 1)
            require(Path(old).is_absolute() and Path(new).is_absolute(), "path maps must be absolute")
            self.maps.append((Path(old), Path(new)))
        self.maps.sort(key=lambda pair: len(pair[0].parts), reverse=True)
        self.hash_cache: dict[tuple[Any, ...], str] = {}
        self.watched: dict[Path, tuple[Any, ...]] = {}
        self.source_cache: dict[str, dict[str, Any]] = {}
        self.closure_cache: dict[str, dict[str, str]] = {}
        self.inventory: dict[str, Any] = {}

    def mapped(self, path: str | Path) -> Path:
        path = Path(path)
        for old, new in self.maps:
            try:
                return new / path.relative_to(old)
            except ValueError:
                pass
        return path

    @staticmethod
    def stamp(path: Path) -> tuple[Any, ...]:
        stat, link = path.stat(), path.lstat()
        return (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns,
                link.st_dev, link.st_ino, link.st_mtime_ns, link.st_ctime_ns,
                os.readlink(path) if path.is_symlink() else None)

    def digest(self, path: Path, expected: str | None = None) -> str:
        require(path.is_file(), "missing file: " + str(path))
        before = self.stamp(path)
        key = (str(path.resolve()), before[:5])
        if key not in self.hash_cache:
            with path.open("rb") as stream:
                self.hash_cache[key] = hashlib.file_digest(stream, "sha256").hexdigest()
        require(before == self.stamp(path), "file changed while hashing: " + str(path))
        self.watched.setdefault(path, before)
        value = self.hash_cache[key]
        if expected is not None:
            require(valid_sha(expected), "malformed expected SHA-256 for " + str(path))
            require(value == expected, "SHA-256 differs: " + str(path))
        return value

    def read_json(self, path: Path, watch: bool = True) -> tuple[Any, str]:
        # A live strict-results.json may acquire more records after this read.
        # Save its exact snapshot and individual record hashes; it is not treated
        # as an immutable build artifact. Other qualification inputs are watched.
        before = self.stamp(path)
        data = path.read_bytes()
        require(before == self.stamp(path), "JSON changed while reading: " + str(path))
        if watch:
            self.watched.setdefault(path, before)
        return json.loads(data), hashlib.sha256(data).hexdigest()

    def source(self, module: str) -> dict[str, Any]:
        if module not in self.source_cache:
            path = self.repo / (module.replace(".", "/") + ".lean")
            digest = self.digest(path)
            clean = strip_lean_comments_and_strings(path.read_text())
            self.source_cache[module] = {
                "path": path, "sha256": digest, "clean": clean, "imports": imports_of(clean),
            }
        return self.source_cache[module]

    def closure(self, module: str) -> dict[str, str]:
        if module not in self.closure_cache:
            found = {}
            def visit(name: str) -> None:
                if name in found:
                    return
                source = self.source(name)
                found[name] = source["sha256"]
                for dep in source["imports"]:
                    if dep == "JainFirst" or dep.startswith("JainFirst."):
                        visit(dep)
            visit(module)
            self.closure_cache[module] = dict(sorted(found.items()))
        return self.closure_cache[module]

    def check_inventory(self) -> dict[str, Any]:
        manifest_path = self.repo / "ci/lean/contributions/disc-preglue-closeness-4b50.json"
        self.digest(manifest_path, MANIFEST_SHA256)
        manifest, _ = self.read_json(manifest_path)
        require(manifest == {"action": ACTION, "roots": list(EXPECTED), "audits": [AUDIT]},
                "contribution manifest differs from the reviewed 36+1 inventory")
        audit = self.source(AUDIT)
        require(audit["sha256"] == AUDIT_SHA256,
                "Audit4b50 source differs from the reviewed actual-origin traversal; re-review before updating pin")
        public_imports = set(re.findall(r"(?m)^\s*public\s+import\s+([\w.]+)\s*$", audit["clean"]))
        all_imports = set(re.findall(r"(?m)^\s*import\s+all\s+([\w.]+)\s*$", audit["clean"]))
        require(set(EXPECTED) <= public_imports & all_imports, "audit must directly public-import and import-all all 36 origins")
        source_inventory = {}
        for module, public in EXPECTED.items():
            source = self.source(module)
            found = declarations_of(source["clean"])
            require(found["public"] == public, "source-named public inventory differs: " + module)
            source_inventory[module] = found
        module_dir = self.repo / PREFIX.replace(".", "/")
        require({PREFIX + "." + p.stem for p in module_dir.glob("*.lean")} == set(EXPECTED) | {AUDIT},
                "implementation directory contains an unlisted Lean root")
        self.inventory = source_inventory
        contract_path = self.repo / "docs/validation/disc-preglue-closeness-4b50/original-action.json"
        self.digest(contract_path, CONTRACT_SHA256)
        original, _ = self.read_json(contract_path)
        require(original["source_commit"] == BASELINE, "original contract baseline changed")
        old_nodes = {node["id"]: node for node in original["nodes"]}
        require(len(old_nodes) == 4 and ACTION in old_nodes, "original four-node snapshot is incomplete")
        milestones, _ = self.read_json(self.repo / "blueprint/milestones.json")
        current = {node["id"]: node for node in milestones["nodes"]}
        require(len(current) == len(milestones["nodes"]), "duplicate blueprint node identifiers")
        target_metadata_changes = {}
        for key, old in old_nodes.items():
            require(key in current, "original blueprint node missing: " + key)
            if key != ACTION:
                require(current[key] == old, "original prerequisite node changed: " + key)
                require(current[key]["status"] == "proved", "original prerequisite is no longer proved: " + key)
                continue
            publication = {"status", "files", "evidence"}
            require({k: v for k, v in current[key].items() if k not in publication} ==
                    {k: v for k, v in old.items() if k not in publication},
                    "original action statement, assumptions, needs or other contract fields changed")
            target_metadata_changes = {
                k: {"before": old.get(k), "current": current[key].get(k)}
                for k in publication if old.get(k) != current[key].get(k)
            }
        for path, digest in COMMON_HASHES.items():
            self.digest(self.repo / path, digest)
        return {
            "implementation_origins": len(EXPECTED), "required_public_heads": len(REQUIRED),
            "manifest_sha256": MANIFEST_SHA256, "reviewed_audit_sha256": AUDIT_SHA256,
            "original_contract_sha256": CONTRACT_SHA256, "baseline_commit": BASELINE,
            "original_action_contract_unchanged": True, "original_prerequisite_records_unchanged": True,
            "current_action_status": current[ACTION]["status"],
            "target_publication_metadata_changes": target_metadata_changes,
            "implementation_source_sha256": {m: self.source(m)["sha256"] for m in EXPECTED},
            "source_named_private_helpers": sum(len(v["private"]) for v in source_inventory.values()),
            "source_anonymous_instances": sum(v["anonymous"] for v in source_inventory.values()),
            "common_checker_and_configuration_sha256": COMMON_HASHES,
        }

    def check_run(self, run: Path) -> dict[str, Any]:
        qualification, qsha = self.read_json(run / "qualification.json")
        plan, psha = self.read_json(run / "plan.json")
        require(plan["schema"] == "jain-lean-checkpoint-v1" and plan["action"] == ACTION,
                "wrong run schema or action")
        require(len(plan["roots"]) == len(set(plan["roots"])), "duplicate fresh plan roots")
        require(plan["roots"] == qualification["fresh_modules"], "plan/qualification fresh roots differ")
        require(set(plan["source_sha256"]) == set(plan["roots"]), "fresh plan source inventory is incomplete")
        require(AUDIT not in plan["roots"] or AUDIT in plan["audits"],
                "Audit4b50 fresh run is not classified as an audit in its plan")
        require(qualification["compiler_sha256"] == COMPILER_SHA256, "qualification compiler differs")
        require(qualification["common_checker_sha256"] == COMMON_HASHES["tools/lean/ci.py"], "common checker differs")
        self.digest(run / "driver.py", qualification["driver_sha256"])
        environment = qualification["environment"]
        self.digest(self.mapped(environment["JAIN_REAL_LEAN"]), COMPILER_SHA256)
        self.digest(self.mapped(environment["LEAN"]), COMMON_HASHES["tools/lean/lean_gate.py"])
        require(environment["JAIN_LEAN_JOBS"] == "1", "private worker was not constrained to one Lean job")
        require(environment["JAIN_LEAN_MEMORY_MIB"] in ALLOWED_MEMORY_MIB,
                "unreviewed private-worker memory cap")
        require(self.mapped(environment["LEAN_PATH"].split(os.pathsep)[0]).absolute() == (run / "strict").absolute(),
                "fresh namespace is not first in recorded LEAN_PATH")
        checkpoint = self.mapped(qualification["checkpoint"])
        self.digest(checkpoint / "control/source-graph.json", qualification["source_graph_sha256"])
        self.digest(checkpoint / "run/strict-inherited.json", qualification["inventory_sha256"])
        provenance, _ = self.read_json(checkpoint / "control/provenance.json")
        require(provenance["common_helpers"] == COMMON_HASHES, "checkpoint configuration/checker qualification differs")
        packages, _ = self.read_json(self.repo / "lake-manifest.json")
        expected_revisions = {pkg["name"]: pkg["rev"] for pkg in packages["packages"]}
        require(qualification["package_revisions"] == expected_revisions, "external package revisions differ from manifest")
        source_roots = [self.mapped(p) for p in environment["LEAN_SRC_PATH"].split(os.pathsep)]
        actual_revisions = {}
        for package, revision in expected_revisions.items():
            choices = [p for p in source_roots if p.name == package and (p / ".git").exists()]
            require(len(choices) == 1, "cannot locate exact external package checkout: " + package)
            result = subprocess.run(["git", "-C", str(choices[0]), "rev-parse", "HEAD"],
                                    capture_output=True, text=True, check=False)
            require(result.returncode == 0 and result.stdout.strip() == revision,
                    "current external package HEAD differs: " + package)
            actual_revisions[package] = revision
        if (run / "summary.json").exists():
            summary, _ = self.read_json(run / "summary.json")
            require(summary.get("inherited_inputs_stable") is True, "run final inherited inputs were not stable")
        return {"qualification": qualification, "plan": plan, "qualification_sha256": qsha,
                "plan_sha256": psha, "package_revisions": actual_revisions}

    def current_imports(self, module: str, environment: dict[str, str]) -> dict[str, str]:
        roots = environment["LEAN_PATH"].split(os.pathsep)
        compiler = Path(environment["JAIN_REAL_LEAN"])
        roots.append(str(compiler.parent.parent / "lib/lean"))
        found = {}
        for imported in self.source(module)["imports"]:
            relative = imported.replace(".", "/") + ".olean"
            original = next((Path(p) / relative for p in roots if self.mapped(Path(p) / relative).is_file()), None)
            require(original is not None, "missing current imported module: " + imported)
            mapped = self.mapped(original)
            companions = [p for p in mapped.parent.glob(mapped.stem + ".*") if p.is_file()]
            require(companions, "missing imported companions: " + str(mapped))
            for path in companions:
                found[str(original.parent / path.name)] = self.digest(path)
        return dict(sorted(found.items()))

    def check_record(self, run: Path, record: dict[str, Any], run_data: dict[str, Any],
                     receipt_sha: str) -> dict[str, Any]:
        module = record["module"]
        qualification, plan = run_data["qualification"], run_data["plan"]
        require(record["status"] == "passed" and record["exit_code"] == 0, "record is not a successful fresh pass")
        require(record["inputs_stable"] is True, "recorded inputs were not stable")
        require(module in plan["roots"] and module in qualification["fresh_modules"], "record was not a fresh root")
        require(record["compiler_sha256"] == COMPILER_SHA256, "record compiler differs")
        source = self.source(module)
        require(source["sha256"] == record["source_sha256"] == plan["source_sha256"][module], "current root source differs")
        closure = self.closure(module)
        recorded_sources = qualification["all_project_sources_sha256"]
        for name, digest in closure.items():
            require(recorded_sources.get(name) == digest, "current dependency source differs or is unrecorded: " + name)
            for source_map in (plan["source_sha256"], qualification["inherited_module_sources_sha256"]):
                require(name not in source_map or source_map[name] == digest, "inconsistent dependency source qualification: " + name)
        environment = qualification["environment"]
        invocation, command = record["command"], record["compiler_command"]
        require(isinstance(command, list) and len(command) == 9, "unexpected compiler command shape")
        require(command[0] == environment["JAIN_REAL_LEAN"], "record compiler executable differs")
        require(invocation == [environment["LEAN"], *command[1:]], "record gate command differs from compiler command")
        require(command[1:4] == ["-DwarningAsError=true", "-j1", "-M" + environment["JAIN_LEAN_MEMORY_MIB"]],
                "strict warning/error or resource flags differ")
        stem = module.replace(".", "/")
        require(command[4] == "-o" and command[6] == "-i", "compiler output flags differ")
        require(self.mapped(command[5]).absolute() == (run / "strict" / (stem + ".olean")).absolute(), "wrong .olean output")
        require(self.mapped(command[7]).absolute() == (run / "strict" / (stem + ".ilean")).absolute(), "wrong .ilean output")
        require(self.mapped(command[8]).absolute() == source["path"].absolute(), "wrong compiler source file")
        outputs = record["outputs_sha256"]
        require(set(outputs) == {"strict/" + stem + ext for ext in SUFFIXES}, "fresh six-file output inventory differs")
        for relative, digest in outputs.items():
            require(not (run / relative).is_symlink(), "fresh root output is an inherited symlink: " + relative)
            self.digest(run / relative, digest)
        imports = self.current_imports(module, environment)
        require(imports == record["imports_sha256"], "actual current direct-import paths/companions/bytes differ")
        log_path = run / "logs" / (module + ".log")
        self.digest(log_path, record["log_sha256"])
        return {
            "module": module, "status": "passed", "exit_code": 0,
            "run": str(run), "record_sha256": canonical_sha(record),
            "receipt_snapshot_sha256": receipt_sha, "qualification_sha256": run_data["qualification_sha256"],
            "plan_sha256": run_data["plan_sha256"], "source_sha256": source["sha256"],
            "project_source_closure_count": len(closure), "project_source_closure_sha256": canonical_sha(closure),
            "compiler_sha256": COMPILER_SHA256, "warning_as_error": True, "inputs_stable": True,
            "command": invocation, "compiler_command": command,
            "imports_sha256": imports, "outputs_sha256": outputs,
            "log_path": str(log_path), "log_sha256": record["log_sha256"],
            "started_unix": record["started_unix"], "elapsed_seconds": record["elapsed_seconds"],
            "audit_bound": False,
        }

    def check_audit(self, candidate: dict[str, Any]) -> dict[str, Any]:
        log = Path(candidate["log_path"]).read_text()
        parsed: dict[str, list[Any]] = {kind: [] for kind in ("AXIOMS", "ORIGIN", "SUMMARY", "DEFINITION")}
        for line in log.splitlines():
            for kind in parsed:
                marker = "DISC_PREGLUE_CLOSENESS_" + kind + " "
                if marker in line:
                    parsed[kind].append(json.loads(line.split(marker, 1)[1]))
        require(len(parsed["SUMMARY"]) == 1, "audit must have exactly one complete summary")
        rows = parsed["AXIOMS"]
        names = [row["name"] for row in rows]
        require(len(names) == len(set(names)), "duplicate actual-origin declaration rows")
        require(all(row["module"] in EXPECTED for row in rows), "unlisted actual declaration origin")
        origins = {row["module"]: row for row in parsed["ORIGIN"]}
        require(len(origins) == len(parsed["ORIGIN"]) == 36 and set(origins) == set(EXPECTED), "audit actual-origin inventory differs")
        public = {}
        observed_axioms = set()
        for row in rows:
            require(isinstance(row["private"], bool) and isinstance(row["required_public"], bool), "invalid audit declaration flags")
            require(row["private"] == row["name"].startswith("_private."), "private name flag differs")
            require(isinstance(row["axioms"], list) and set(row["axioms"]) <= ALLOWED_AXIOMS,
                    "nonstandard recursive axiom in " + row["name"])
            observed_axioms.update(row["axioms"])
            if row["required_public"]:
                require(not row["private"] and row["name"] in REQUIRED, "unexpected required public declaration")
                require((row["module"], row["kind"]) == REQUIRED[row["name"]], "wrong public-head origin or kind")
                required_type = row["required_type"]
                require(isinstance(required_type, str) and bool(required_type.strip()), "missing complete required public type")
                public[row["name"]] = {"module": row["module"], "kind": row["kind"],
                    "type_sha256": hashlib.sha256(required_type.encode()).hexdigest(),
                    "type_utf8_bytes": len(required_type.encode())}
            else:
                require(row["required_type"] is None, "unexpected required type on nonrequired declaration")
        require(set(public) == set(REQUIRED) and len(public) == 51, "missing required public theorem types")
        private_helper_rows = {}
        for module, source_inventory in self.inventory.items():
            members = [row for row in rows if row["module"] == module]
            require(origins[module] == {"module": module, "declarations": len(members),
                "private": sum(row["private"] for row in members), "required_public": len(EXPECTED[module])},
                "actual-origin summary differs from declaration rows: " + module)
            require(len(members) >= len(EXPECTED[module]) + len(source_inventory["private"]) + source_inventory["anonymous"],
                    "source private or anonymous declarations are absent from actual-origin enumeration: " + module)
            for helper, kind in source_inventory["private"].items():
                matches = [row for row in members if row["private"] and row["name"].endswith("." + helper) and row["kind"] == kind]
                require(len(matches) == 1, "source-named private helper not uniquely audited: " + helper)
                private_helper_rows[helper] = matches[0]["name"]
        summary = parsed["SUMMARY"][0]
        require(summary == {"origins": 36, "declarations": len(rows),
            "private": sum(row["private"] for row in rows), "required_public": 51,
            "distinct_axioms": summary.get("distinct_axioms")}, "audit summary counts differ")
        require(len(summary["distinct_axioms"]) == len(set(summary["distinct_axioms"])) and
                set(summary["distinct_axioms"]) == observed_axioms, "audit summary recursive axiom union differs")
        definitions = {row["name"]: row for row in parsed["DEFINITION"]}
        require(len(definitions) == len(parsed["DEFINITION"]) == 6 and set(definitions) == DEFINITIONS,
                "six original definition dumps are missing, duplicated or different")
        definition_digests = {}
        for name, row in definitions.items():
            require(all(isinstance(row.get(k), str) and row[k].strip() for k in ("type", "body")), "empty original definition dump: " + name)
            definition_digests[name] = {
                k + "_sha256": hashlib.sha256(row[k].encode()).hexdigest() for k in ("type", "body")
            } | {k + "_utf8_bytes": len(row[k].encode()) for k in ("type", "body")}
        return {"summary": summary, "actual_origin_summaries": origins, "required_public_types": public,
            "private_helper_rows": private_helper_rows, "original_definition_dumps": definition_digests,
            "reviewed_audit_source_sha256": AUDIT_SHA256, "raw_log_sha256": candidate["log_sha256"],
            "raw_log_path": candidate["log_path"], "permitted_recursive_axioms": sorted(ALLOWED_AXIOMS),
            "all_private_and_generated_declarations": "enumerated by the pinned full-environment actual-origin audit"}

    def check_stability(self) -> None:
        for path, stamp in self.watched.items():
            require(path.is_file() and self.stamp(path) == stamp, "verification input changed during this invocation: " + str(path))


def bind_to_audit(candidate: dict[str, Any], audit: dict[str, Any]) -> bool:
    stem = candidate["module"].replace(".", "/")
    for suffix in SUFFIXES:
        tail = "/" + stem + suffix
        matches = [digest for path, digest in audit["imports_sha256"].items() if path.endswith(tail)]
        if matches != [candidate["outputs_sha256"]["strict/" + stem + suffix]]:
            return False
    return True


def authenticate_hosted_packet(v: Verifier, args: argparse.Namespace) -> tuple[dict[str, Any], dict[str, Any]]:
    """Authenticate supplied GitHub API snapshots and every exported packet byte.

    API snapshots are independent-review inputs: this utility does not contact
    GitHub or pretend that a local JSON file is a cryptographic API signature.
    The downloaded artifact must match the service's recorded SHA-256 exactly.
    """
    packet = args.hosted_evidence.resolve()
    manifest, manifest_sha = v.read_json(packet / "manifest.json")
    run, run_sha = v.read_json(args.hosted_run_metadata)
    artifact, artifact_sha = v.read_json(args.hosted_artifact_metadata)
    require(manifest["schema"] == HOSTED_SCHEMA and manifest["action"] == ACTION,
            "wrong hosted packet schema or action")
    producer = manifest["producer"]
    require(producer["GITHUB_REPOSITORY"] == REPOSITORY, "hosted producer repository differs")
    require(run["repository"]["full_name"] == REPOSITORY and
            run["head_repository"]["full_name"] == REPOSITORY, "GitHub run repository differs")
    require(str(run["id"]) == producer["GITHUB_RUN_ID"] and
            str(run["run_attempt"]) == producer["GITHUB_RUN_ATTEMPT"], "GitHub producer run/attempt differs")
    require(run["event"] == producer["GITHUB_EVENT_NAME"] == "pull_request", "wrong hosted event")
    workflow = ".github/workflows/disc-preglue-closeness-check-4b50.yml"
    require(run["path"].split("@", 1)[0] == workflow, "wrong hosted workflow")
    require(run["head_branch"] == producer["PR_HEAD_REF"] ==
            "codex/disc-preglue-closeness-20261209-4b50", "wrong checked contribution branch")
    source_commit = manifest["source_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", source_commit) is not None, "invalid integration SHA")
    require(producer["GITHUB_SHA"] == source_commit, "producer/packet checked integration differs")
    require(run["head_sha"] in {source_commit, producer["PR_HEAD_SHA"]},
            "run head is neither the recorded PR head nor its checked integration")
    require(producer["GITHUB_WORKFLOW_SHA"] in {source_commit, producer["PR_HEAD_SHA"]},
            "workflow revision is unrelated to the checked contribution")
    expected_artifact_name = f"disc-preglue-closeness-check-4b50-{run['id']}-{run['run_attempt']}"
    require(artifact["name"] == expected_artifact_name and
            artifact["workflow_run"]["id"] == run["id"] and
            artifact["workflow_run"]["head_sha"] == run["head_sha"], "artifact producer differs")
    zip_sha = v.digest(args.hosted_artifact_zip)
    require(artifact["digest"] == "sha256:" + zip_sha and
            artifact["size_in_bytes"] == args.hosted_artifact_zip.stat().st_size,
            "downloaded GitHub artifact bytes differ from API integrity metadata")
    inventory = manifest["files"]
    require(isinstance(inventory, dict) and inventory, "missing packet file inventory")
    for name, row in inventory.items():
        parts = Path(name).parts
        require(not Path(name).is_absolute() and ".." not in parts and parts and
                parts[0] in {"run", "source", "provenance"}, "unsafe/unexpected packet member: " + name)
        require(isinstance(row["bytes"], int) and row["bytes"] >= 0 and valid_sha(row["sha256"]),
                "malformed packet member inventory: " + name)
        path = packet / name
        require(not path.is_symlink() and path.is_file() and path.stat().st_size == row["bytes"],
                "extracted packet member missing, linked, or incorrectly sized: " + name)
        v.digest(path, row["sha256"])
    total = sum(row["bytes"] for row in inventory.values())
    require(total == manifest["uncompressed_bytes"] and total <= 384 * 1024**2,
            "packet uncompressed size differs or exceeds its bound")
    # Authenticate the extracted files against the actual downloaded archive,
    # not merely against an unauthenticated adjacent manifest.
    with zipfile.ZipFile(args.hosted_artifact_zip) as archive:
        names = archive.namelist()
        require(len(names) == 3 and set(names) == {"manifest.json", "evidence.tar.gz", "evidence.sha256"},
                "unexpected GitHub artifact ZIP inventory")
        require(archive.getinfo("manifest.json").file_size <= 16 * 1024**2 and
                archive.getinfo("evidence.sha256").file_size <= 256 and
                archive.getinfo("evidence.tar.gz").file_size <= 128 * 1024**2,
                "GitHub artifact member exceeds its bound")
        require(hashlib.sha256(archive.read("manifest.json")).hexdigest() == manifest_sha,
                "extracted manifest differs from authenticated ZIP")
        checksum = archive.read("evidence.sha256").decode("ascii").split()
        require(len(checksum) == 2 and valid_sha(checksum[0]) and checksum[1] == "evidence.tar.gz",
                "malformed inner evidence checksum")
        with archive.open("evidence.tar.gz") as stream:
            require(hashlib.file_digest(stream, "sha256").hexdigest() == checksum[0],
                    "inner evidence archive digest differs")
        observed = set()
        with archive.open("evidence.tar.gz") as stream, tarfile.open(fileobj=stream, mode="r|gz") as tar:
            for entry in tar:
                require(entry.isfile() and entry.name not in observed, "nonregular or duplicate tar member")
                require(entry.name == "manifest.json" or entry.name in inventory,
                        "unlisted tar member: " + entry.name)
                expected_sha = manifest_sha if entry.name == "manifest.json" else inventory[entry.name]["sha256"]
                expected_size = (packet / "manifest.json").stat().st_size if entry.name == "manifest.json" else inventory[entry.name]["bytes"]
                require(entry.size == expected_size, "tar member size differs: " + entry.name)
                member = tar.extractfile(entry)
                require(member is not None, "unreadable tar member")
                with member:
                    require(hashlib.file_digest(member, "sha256").hexdigest() == expected_sha,
                            "tar member SHA-256 differs: " + entry.name)
                observed.add(entry.name)
        require(observed == set(inventory) | {"manifest.json"}, "tar inventory is incomplete")
    return manifest, {
        "run_metadata_sha256": run_sha, "artifact_metadata_sha256": artifact_sha,
        "artifact_zip_sha256": zip_sha, "inner_archive_sha256": checksum[0],
        "manifest_sha256": manifest_sha, "run_id": run["id"], "run_attempt": run["run_attempt"],
        "artifact_id": artifact["id"], "run_status": run["status"], "run_conclusion": run["conclusion"],
        "run_head_sha": run["head_sha"], "source_commit": source_commit,
        "api_snapshot_authenticity_requires_independent_review": True,
    }


def verify_hosted(args: argparse.Namespace) -> tuple[dict[str, Any], int]:
    """Verify the unchanged common-ci/Lake route, without a second cache engine."""
    v = Verifier(args.repo, args.path_map)
    report: dict[str, Any] = {
        "schema": "jain-disc-preglue-closeness-hosted-verification-v1", "action": ACTION,
        "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "acceptance": "scoped-compiler-evidence-only-independent-axiom-original-contract-and-provenance-review-required",
        "lean_invocations": 0, "blueprint_modified_by_verifier": False,
        "expected_implementation_roots": 36, "expected_audit_roots": 1,
        "expected_public_heads": 51, "expected_original_definition_dumps": 6,
        "borrowed_binaries_locally_rehashed": False,
        "transitive_provenance_review_required": True,
        "provenance_method": "authenticated-hosted-Lake-validation-and-unchanged-common-strict-namespace-checker",
        "recorded_nonpasses": [], "rejected_candidates": [],
    }
    try:
        report["inventory"] = v.check_inventory()
        manifest, authentication = authenticate_hosted_packet(v, args)
        report["authentication"] = authentication
        report["producer"] = manifest["producer"]
        packet = args.hosted_evidence.resolve()
        owned = set(EXPECTED) | {AUDIT}
        require(manifest["owned_roots"] == sorted(owned) and manifest["audit_roots"] == [AUDIT],
                "hosted packet does not contain the exact 36 implementation roots and audit")
        require(manifest["borrowed_dependency_files_included"] is False, "unexpected borrowed-binary packaging mode")
        for path, digest in {**COMMON_HASHES, **HOSTED_HASHES}.items():
            v.digest(packet / "source" / path, digest)
        v.digest(packet / "source/ci/lean/contributions/disc-preglue-closeness-4b50.json", MANIFEST_SHA256)
        v.digest(packet / "source/docs/validation/disc-preglue-closeness-4b50/original-action.json", CONTRACT_SHA256)
        for module in owned:
            v.digest(packet / "source" / (module.replace(".", "/") + ".lean"), v.source(module)["sha256"])
        plan, plan_sha = v.read_json(packet / "run/plan.json")
        summary, summary_sha = v.read_json(packet / "run/summary.json")
        require(plan["schema"] == "jain-lean-checkpoint-v1" and plan["action"] == ACTION and
                plan["roots"] == sorted(owned) and plan["audits"] == [AUDIT], "hosted owned plan differs")
        require(plan["source_commit"] == manifest["source_commit"] and summary["plan"] == plan,
                "checked integration or summary plan differs")
        require(plan["base"] == plan["comparison_base"] == manifest["producer"]["CHECKED_BASE_SHA"],
                "verified integration base differs from plan")
        require(plan["source_sha256"] == {m: v.source(m)["sha256"] for m in owned},
                "hosted plan source hashes differ from current reviewed roots")
        identity = manifest["identity"]
        require(identity == summary["identity"] and identity["compiler_sha256"] == COMPILER_SHA256 and
                identity["configuration"] == {k: COMMON_HASHES[k] for k in (
                    "lean-toolchain", "lakefile.toml", "lake-manifest.json")}, "hosted compiler/configuration identity differs")
        require(identity["schema"] == "jain-lean-checkpoint-v1" and identity["platform"] == "Linux" and
                identity["architecture"] == "x86_64", "hosted platform identity differs")
        require(manifest["build_status"] == summary["status"], "packet/build status differs")
        report["plan_sha256"], report["summary_sha256"] = plan_sha, summary_sha
        report["build_status"] = summary["status"]
        # The pinned hosted workflow checks these parents before executing Lean.
        # Independently check the integration object too when supplied or local.
        parents = None
        if args.hosted_integration_metadata:
            commit, commit_sha = v.read_json(args.hosted_integration_metadata)
            require(commit["sha"] == manifest["source_commit"], "integration API snapshot SHA differs")
            parents = [entry["sha"] for entry in commit["parents"]]
            report["integration_metadata_sha256"] = commit_sha
        else:
            result = subprocess.run(["git", "show", "-s", "--format=%P", manifest["source_commit"]],
                cwd=v.repo, capture_output=True, text=True, timeout=30,
                env={**os.environ, "GIT_NO_LAZY_FETCH": "1"}, check=False)
            if result.returncode == 0:
                parents = result.stdout.strip().split()
        if parents is not None:
            require(parents == [plan["base"], manifest["producer"]["PR_HEAD_SHA"]], "actual integration parents differ")
        report["integration_parents_independently_checked"] = parents is not None
        report["integration_parent_boundary"] = (
            "actual Git/API integration object checked" if parents is not None else
            "checked by pinned hosted workflow; independent reviewer must obtain the integration object")
        inherited_path = packet / "run/strict-inherited.json"
        receipts_path = packet / "run/strict-results.json"
        require(manifest["borrowed_inventory_present"] == inherited_path.is_file() and
                manifest["strict_results_present"] == receipts_path.is_file(), "packet presence flags differ")
        inherited = v.read_json(inherited_path)[0] if inherited_path.is_file() else None
        receipts = v.read_json(receipts_path)[0] if receipts_path.is_file() else {"records": [], "audits": [AUDIT]}
        require(receipts["audits"] == [AUDIT], "hosted strict receipt audit roots differ")
        require(len({r["module"] for r in receipts["records"]}) == len(receipts["records"]), "duplicate hosted module receipts")
        require(all(r["module"] in owned for r in receipts["records"]), "unowned hosted strict receipt")
        if inherited is not None:
            require(inherited["owned_roots"] == sorted(owned), "inherited inventory owned roots differ")
            require(all(valid_sha(row.get("sha256")) and isinstance(row.get("source"), str)
                        for row in inherited["borrowed"].values()), "malformed inherited byte inventory")
        selected = {}
        original_run = None
        for record in receipts["records"]:
            module = record["module"]
            if record["status"] != "passed":
                report["recorded_nonpasses"].append({"module": module, "status": record["status"], "exit_code": record.get("exit_code")})
                continue
            try:
                require(record["exit_code"] == 0 and record["inputs_stable"] is True and
                        record["compiler_sha256"] == COMPILER_SHA256, "unsuccessful/unstable/wrong-compiler strict record")
                require(record["source_sha256"] == plan["source_sha256"][module], "record source differs")
                command, invocation = record["compiler_command"], record["command"]
                require(len(command) == 9 and command[1:4] == ["-DwarningAsError=true", "-j1", "-M10000"] and
                        command[4] == "-o" and command[6] == "-i", "hosted strict compiler flags differ")
                require(len(invocation) == 9 and invocation[1:] == command[1:], "hosted gate/compiler arguments differ")
                stem = module.replace(".", "/")
                suffix = "/strict/" + stem + ".olean"
                require(command[5].endswith(suffix), "wrong hosted .olean destination")
                run_prefix = command[5][:-len(suffix)]
                require(original_run is None or original_run == run_prefix, "hosted records mix strict runs")
                original_run = run_prefix
                state = Path(run_prefix).parent.parent
                abi = hashlib.sha256(json.dumps(identity, sort_keys=True).encode()).hexdigest()[:32]
                require(invocation[0] == str(state / "toolchains" / abi / "bin/lean"),
                        "hosted invocation does not use the unchanged common gate's private overlay")
                require(command[0].endswith("/bin/lean") and command[0] != invocation[0],
                        "hosted compiler is not the recorded real Lean executable")
                require(command[7] == run_prefix + "/strict/" + stem + ".ilean" and
                        command[8] == str(state.parent / (stem + ".lean")), "wrong hosted source/ilean destination")
                require(all(Path(p).is_absolute() and ".." not in Path(p).parts for p in
                            (command[0], invocation[0], command[5], command[7], command[8])), "noncanonical hosted command path")
                outputs = record["outputs_sha256"]
                require(set(outputs) == {"strict/" + stem + ext for ext in SUFFIXES}, "hosted six-file output inventory differs")
                for relative, digest in outputs.items():
                    v.digest(packet / "run" / relative, digest)
                imports = record["imports_sha256"]
                require(imports and all(valid_sha(digest) for digest in imports.values()), "malformed hosted imported byte hashes")
                direct = v.source(module)["imports"]
                oleans = [path for path in imports if path.endswith(".olean")]
                require(len(oleans) == len(direct) and all(sum(
                    path.endswith("/" + dep.replace(".", "/") + ".olean") for path in oleans) == 1 for dep in direct),
                    "recorded direct imports differ from current reviewed source")
                require(inherited is not None, "strict pass has no inherited namespace inventory")
                for path, digest in imports.items():
                    if path.startswith(run_prefix + "/strict/"):
                        relative = path.removeprefix(run_prefix + "/")
                        included = packet / "run" / relative
                        if included.is_file():
                            v.digest(included, digest)
                        else:
                            require(path in inherited["borrowed"] and
                                    inherited["borrowed"][path]["sha256"] == digest,
                                    "project import is neither an exact owned output nor a qualified inherited artifact")
                log_path = packet / "run/logs" / (module + ".log")
                v.digest(log_path, record["log_sha256"])
                selected[module] = {**record, "record_sha256": canonical_sha(record),
                    "run": str(packet / "run"), "log_path": str(log_path),
                    "fresh_owned_outputs_locally_rehashed": True,
                    "borrowed_import_bytes_verified_by": "authenticated unchanged common checker at producer"}
            except (EvidenceError, KeyError, ValueError, OSError, TypeError) as error:
                report["rejected_candidates"].append({"module": module, "reason": str(error)})
        audit_evidence = None
        if AUDIT in selected:
            require(all(m in selected and bind_to_audit(selected[m], selected[AUDIT]) for m in EXPECTED),
                    "hosted audit does not import the exact 36 freshly checked implementation bundles")
            audit_evidence = v.check_audit(selected[AUDIT])
        missing = sorted(owned - set(selected))
        stable = inherited is not None and inherited["inputs_stable"] is True
        report.update(selected_fresh_receipts=selected, missing_coverage=missing, audit=audit_evidence,
            covered_implementation_roots=len(set(selected) & set(EXPECTED)),
            producer_inherited_inputs_stable=stable,
            inherited_artifact_inventory_count=len(inherited["borrowed"]) if inherited is not None else 0,
            exact_owned_audit_bundle=audit_evidence is not None)
        passed = (not missing and audit_evidence is not None and stable and summary["exit_code"] == 0 and
                  summary["status"] == "strict-roots-passed-review-required")
        complete = (passed and authentication["run_status"] == "completed" and
                    authentication["run_conclusion"] == "success" and parents is not None)
        report["scoped_strict_compiler_evidence_complete"] = passed
        report["complete"] = complete
        report["status"] = "complete-hosted-scoped-evidence" if complete else "partial-hosted-scoped-evidence"
        report["proof_acceptance"] = False
        v.check_stability()
        report["verification_inputs_stable"] = True
        return report, 0 if complete else 2
    except (EvidenceError, KeyError, ValueError, OSError, TypeError, subprocess.TimeoutExpired,
            zipfile.BadZipFile, tarfile.TarError) as error:
        report.update(status="invalid-hosted-inventory-or-evidence", complete=False, error=str(error))
        return report, 1


def verify(args: argparse.Namespace) -> tuple[dict[str, Any], int]:
    verifier = Verifier(args.repo, args.path_map)
    report: dict[str, Any] = {
        "schema": "jain-disc-preglue-closeness-machine-evidence-v1", "action": ACTION,
        "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "repository": str(verifier.repo), "build_root": str(args.build_root.absolute()),
        "path_maps": [{"old": str(a), "new": str(b)} for a, b in verifier.maps],
        "acceptance": "machine-checks-only-independent-original-contract-and-evidence-review-required",
        "blueprint_modified_by_verifier": False, "lean_invocations": 0,
        "transitive_provenance_review_required": True,
        "transitive_artifact_chain_reconstructed": False,
        "provenance_boundary": "private direct-call imports and complete project source closures checked; inherited transitive artifact provenance still requires independent reconstruction/review",
        "expected_implementation_roots": 36, "expected_audit_roots": 1,
        "expected_public_heads": 51, "expected_original_definition_dumps": 6,
        "rejected_candidates": [], "recorded_nonpasses": [], "run_errors": [],
    }
    try:
        report["inventory"] = verifier.check_inventory()
        runs = sorted(args.build_root.glob("*/strict-results.json"))
        report["receipt_files_discovered"] = len(runs)
        candidates: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
        audit_evidence = {}
        for receipt_file in runs:
            run = receipt_file.parent
            try:
                receipt, receipt_sha = verifier.read_json(receipt_file, watch=False)
                data = verifier.check_run(run)
                require(receipt["audits"] == data["plan"]["audits"], "receipt/plan audit roots differ")
                names = [record["module"] for record in receipt["records"]]
                require(len(names) == len(set(names)), "duplicate module records within one strict run")
            except (EvidenceError, KeyError, ValueError, OSError, TypeError) as error:
                report["run_errors"].append({"run": str(run), "reason": str(error)})
                continue
            for record in receipt["records"]:
                module = record.get("module")
                if module not in EXPECTED and module != AUDIT:
                    continue
                if record.get("status") != "passed":
                    report["recorded_nonpasses"].append({"run": str(run), "module": module,
                        "status": record.get("status"), "exit_code": record.get("exit_code")})
                    continue
                try:
                    candidate = verifier.check_record(run, record, data, receipt_sha)
                    if module == AUDIT:
                        audit_evidence[candidate["record_sha256"]] = verifier.check_audit(candidate)
                    candidates[module].append(candidate)
                except (EvidenceError, KeyError, ValueError, OSError, TypeError) as error:
                    report["rejected_candidates"].append({"run": str(run), "module": module, "reason": str(error)})
        for values in candidates.values():
            values.sort(key=lambda item: (item["started_unix"], item["run"]), reverse=True)
        selected = {module: values[0] for module, values in candidates.items() if module != AUDIT and values}
        final_audit = None
        audit_bindings = []
        for audit in candidates.get(AUDIT, []):
            compatible = {}
            for module in EXPECTED:
                match = next((item for item in candidates.get(module, []) if bind_to_audit(item, audit)), None)
                if match is not None:
                    compatible[module] = match
            audit_bindings.append({"run": audit["run"], "record_sha256": audit["record_sha256"],
                "matching_fresh_implementation_bundles": len(compatible),
                "missing_matching_bundles": sorted(set(EXPECTED) - set(compatible))})
            if len(compatible) == 36:
                final_audit = audit
                selected = compatible
                for item in selected.values():
                    item["audit_bound"] = True
                final_audit["audit_bound"] = True
                selected[AUDIT] = final_audit
                break
        missing = sorted((set(EXPECTED) | {AUDIT}) - set(selected))
        report["audit_bundle_bindings"] = audit_bindings
        report["selected_fresh_receipts"] = dict(sorted(selected.items()))
        report["covered_implementation_roots"] = len(set(selected) & set(EXPECTED))
        report["successful_audit_candidates"] = len(candidates.get(AUDIT, []))
        report["audit_candidates_by_record_sha256"] = audit_evidence
        report["audit_bound_complete_bundle"] = final_audit is not None
        report["missing_coverage"] = missing
        report["audit"] = audit_evidence.get(final_audit["record_sha256"]) if final_audit else None
        report["valid_candidate_count"] = sum(map(len, candidates.values()))
        verifier.check_stability()
        report["verification_inputs_stable"] = True
        report["unique_current_files_hashed"] = len(verifier.hash_cache)
        report["scoped_strict_compiler_evidence_complete"] = final_audit is not None and not missing
        report["status"] = "partial-machine-evidence"
        report["complete"] = False
        return report, 2
    except (EvidenceError, KeyError, ValueError, OSError, TypeError) as error:
        report["status"] = "invalid-current-inventory-or-evidence"
        report["complete"] = False
        report["error"] = str(error)
        return report, 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument("--build-root", type=Path, help="directory containing saved private build-run directories")
    parser.add_argument("--path-map", action="append", default=[], metavar="OLD=NEW")
    parser.add_argument("--output", type=Path, help="also save the full machine-readable report here")
    parser.add_argument("--hosted-evidence", type=Path, help="extracted authenticated scoped evidence packet")
    parser.add_argument("--hosted-run-metadata", type=Path, help="raw GitHub run/attempt API JSON")
    parser.add_argument("--hosted-artifact-metadata", type=Path, help="raw GitHub artifact API JSON")
    parser.add_argument("--hosted-artifact-zip", type=Path, help="downloaded GitHub Actions artifact ZIP")
    parser.add_argument("--hosted-integration-metadata", type=Path, help="raw Git commit API JSON for the integration, if absent locally")
    args = parser.parse_args()
    args.build_root = (args.build_root or args.repo.parent / "build").absolute()
    if args.hosted_evidence:
        if not all((args.hosted_run_metadata, args.hosted_artifact_metadata, args.hosted_artifact_zip)):
            parser.error("hosted mode requires run metadata, artifact metadata and the artifact ZIP")
        report, code = verify_hosted(args)
    else:
        if any((args.hosted_run_metadata, args.hosted_artifact_metadata, args.hosted_artifact_zip,
                args.hosted_integration_metadata)):
            parser.error("hosted metadata requires --hosted-evidence")
        report, code = verify(args)
    rendered = json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered)
        print(json.dumps({key: report[key] for key in (
            "status", "complete", "covered_implementation_roots", "expected_implementation_roots",
            "successful_audit_candidates", "audit_bound_complete_bundle", "exact_owned_audit_bundle",
            "producer_inherited_inputs_stable", "scoped_strict_compiler_evidence_complete",
            "missing_coverage", "error") if key in report},
            indent=2, sort_keys=True))
        print("Full report: " + str(args.output))
    else:
        sys.stdout.write(rendered)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
