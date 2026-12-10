#!/usr/bin/env python3
"""Independent source-bound raw-disc hosted packet reconciliation.

Derived from the previously reviewed streaming packet checker 4ecd4b4a.
The immutable source/runtime/donor/native/fresh/import/facet predicates remain;
the exact repaired scope is ten fresh roots and 84 requalified historical prerequisites. A separately
pinned finite-ledger reader replaces the former unshared Expr text protocol.
All actual packet bytes and finite declaration/certificate rows are retained.
The actual batch controller and run were independently observed through GitHub.
Historical prerequisite receipts remain explicit; no prior owned output is admitted.
This checker grants no mathematical or blueprint acceptance.
"""
from __future__ import annotations

import argparse
import hashlib
import gzip
from collections.abc import Mapping
import json
import math
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile
import zipfile

PROOF = 'cf54ead3f85dcc25709e95a5079e4182fee5bf8a'
CONTROLLER = '54980114c20a427bb8938b4cfd0ff940f9c6811e'
RUN = 48629908147
ATTEMPT = 1
PREFIX = 'JainFirst.Unconditional.DiscRawFullConvergence.'
ACTION = 'collar-coverage--disc-raw-full-convergence'
OWNED = ['JainFirst.Unconditional.DiscRawFullConvergence.Assembly', 'JainFirst.Unconditional.DiscRawFullConvergence.Audit', 'JainFirst.Unconditional.DiscRawFullConvergence.Configuration', 'JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit', 'JainFirst.Unconditional.DiscRawFullConvergence.EnergyClass', 'JainFirst.Unconditional.DiscRawFullConvergence.Faces', 'JainFirst.Unconditional.DiscRawFullConvergence.NativeRecovery', 'JainFirst.Unconditional.DiscRawFullConvergence.Paper', 'JainFirst.Unconditional.DiscRawFullConvergence.PhysicalDiscJets', 'JainFirst.Unconditional.DiscRawFullConvergence.SameMap']
EXTRA = ['JainFirst.Analysis.DirectionalDerivativeLpEqOn', 'JainFirst.Floer.GraphStageSphereArea', 'JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw', 'JainFirst.Floer.V4.PairExistence.StripProductCommonComplexFrames', 'JainFirst.Native.NativeDiscFacePreglueTrineFibre', 'JainFirst.Native.StripAnalysis.StripInvertibleWeightNeighborhood', 'JainFirst.Native.StripAnalysis.StripPlaneProjectionTransport', 'JainFirst.Native.StripAnalysis.StripProjectorTailC1', 'JainFirst.Pairwise.GraphVertexEndReadEquiv', 'JainFirst.Pairwise.GraphVertexNativeEnergy', 'JainFirst.Pairwise.MixedStageRelativeClosedClassIndex', 'JainFirst.Pairwise.MixedStageRelativeCompatibleCoreProjectorTail', 'JainFirst.Pairwise.MixedStageRelativeEndpointPlanes', 'JainFirst.Pairwise.MixedStageRelativeEuclideanReadout', 'JainFirst.Pairwise.MixedStageRelativeNativeFrame', 'JainFirst.Pairwise.MixedStageRelativeNativeMaslovLoop', 'JainFirst.Pairwise.NativeBaseStageLocalRegularity', 'JainFirst.Pairwise.NativeBaseStagePacketEndInverse', 'JainFirst.Pairwise.NativeBaseStagePacketLocalFredholm', 'JainFirst.Pairwise.NativeBaseStageProductDerivative', 'JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov', 'JainFirst.Pairwise.NativeBaseStageRelativeStationaryIndex', 'JainFirst.Pairwise.NativeSelectedStageBubbleClasses', 'JainFirst.Pairwise.NativeSelectedStageChainClass', 'JainFirst.Pairwise.NativeSelectedStageChainEnergy', 'JainFirst.Pairwise.NativeSelectedStageChainMaslov', 'JainFirst.Pairwise.NativeSelectedStageEnergyDegree', 'JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergy', 'JainFirst.Pairwise.NativeSelectedStageFixedIndexEnergyEuclidean', 'JainFirst.Pairwise.NativeSelectedStageRelativeIndex', 'JainFirst.Pairwise.OrdinaryStageBaseStripCarriers', 'JainFirst.Pairwise.OrdinaryStageBaseStripProductSection', 'JainFirst.Pairwise.TrineHeightCriticalClassBody', 'JainFirst.Pairwise.TrineHeightCriticalClassSource', 'JainFirst.Pairwise.TrineHeightCriticalDiscClasses', 'JainFirst.Pairwise.TrineHeightCriticalDiscSelection', 'JainFirst.Pairwise.TrineHeightCriticalNeckMass', 'JainFirst.Pairwise.TrineSpatialSectionFromDecay', 'JainFirst.Pairwise.TrineSpatialSectionHeight', 'JainFirst.PaperFaithful.Pearl2.JointSmoothConvergence', 'JainFirst.Unconditional.DiscFaceBuildings.ConsumerFit', 'JainFirst.Unconditional.DiscFaceBuildings.Data', 'JainFirst.Unconditional.DiscFaceBuildings.DiscStabilizer', 'JainFirst.Unconditional.DiscFaceBuildings.Face', 'JainFirst.Unconditional.DiscFaceBuildings.Independence', 'JainFirst.Unconditional.DiscFaceBuildings.Main', 'JainFirst.Unconditional.DiscFaceBuildings.Normalize', 'JainFirst.Unconditional.DiscFaceIndex.ClassIndexTwo', 'JainFirst.Unconditional.DiscFaceIndex.Interfaces', 'JainFirst.Unconditional.DiscFaceIndex.SmoothingTrineIndex', 'JainFirst.Unconditional.DiscFaceIndex.StationaryIndexZero', 'JainFirst.Unconditional.DiscFiniteEnergy.Consumer', 'JainFirst.Unconditional.DiscFiniteEnergy.Family', 'JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryCentre', 'JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryEnergy', 'JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryGeometry', 'JainFirst.Unconditional.DiscGaugeClauses.Collapse', 'JainFirst.Unconditional.DiscGaugeClauses.ConsumerFit', 'JainFirst.Unconditional.DiscGaugeClauses.Interfaces', 'JainFirst.Unconditional.DiscGaugeClauses.Main', 'JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeightedWeakCR', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCentreLongitudinalEnergy', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeZeroEnergy', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeZeroGeometry', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeZeroRecovery', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroFiniteEnergy', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroRegularity', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceWMeasuredZeroStrip', 'JainFirst.Unconditional.DiscVertexMapClauses.Analytic', 'JainFirst.Unconditional.DiscVertexMapClauses.Core', 'JainFirst.Unconditional.DiscVertexMapClauses.Identify', 'JainFirst.Unconditional.DiscVertexMapClauses.Main', 'JainFirst.Unconditional.DiscWindowData.BoundaryWindows', 'JainFirst.Unconditional.DiscWindowData.ConsumerFit', 'JainFirst.Unconditional.DiscWindowData.General', 'JainFirst.Unconditional.DiscWindowData.Interfaces', 'JainFirst.Unconditional.DiscWindowData.Members', 'JainFirst.Unconditional.EquationData.Interfaces', 'JainFirst.Unconditional.EquationData.Translation', 'JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage', 'JainFirst.Unconditional.OrdinaryStage.BaseStage', 'JainFirst.Unconditional.PuncturedLevels.Interfaces', 'JainFirst.Unconditional.PuncturedLevels.Jets', 'JainFirst.Unconditional.PuncturedLevels.MapClause']
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
BASELINE_ROOTS = ['JainFirst.Floer.V4.PairExistence.StripTransportConstantEnd', 'JainFirst.Pairwise.NativeRestoredStageEnergyAdd', 'JainFirst.Pairwise.NativeRestoredTrineGeometry', 'JainFirst.Pairwise.OrdinaryStageBaseEndApplication', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceLiteralAmbientTube', 'JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceMeasuredScaledFiniteEquation', 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW', 'JainFirst.Unconditional.DiscWindowData.Jets', 'JainFirst.Unconditional.EquationPassage.Interfaces', 'JainFirst.Unconditional.Extraction.LevelChartConvergence', 'JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine', 'JainFirst.Unconditional.OrderedLevels.Nondegenerate', 'JainFirst.Unconditional.StageRegularity.Stationary.Main']
EXTERNAL_ROOTS = ['Mathlib.Analysis.Calculus.ContDiff.Bounds', 'Mathlib.Analysis.Calculus.ContDiff.Operations', 'Mathlib.Analysis.Calculus.DSlope', 'Mathlib.Analysis.Calculus.Deriv.Basic', 'Mathlib.Analysis.Calculus.TangentCone.Prod', 'Mathlib.Analysis.Complex.CauchyIntegral', 'Mathlib.Analysis.Complex.RemovableSingularity', 'Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional', 'Mathlib.Analysis.Normed.Module.FiniteDimension', 'Mathlib.Analysis.Normed.Operator.Basic', 'Mathlib.Analysis.SpecialFunctions.Complex.Analytic', 'Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv', 'Mathlib.MeasureTheory.Function.LpSeminorm.Indicator', 'Mathlib.MeasureTheory.Integral.Bochner.Set', 'Mathlib.Tactic.Group', 'Mathlib.Topology.UniformSpace.LocallyUniformConvergence', 'TauCeti.Analysis.Calculus.TangentCone.Basic', 'TauCeti.Analysis.Complex.UpperHalfPlane.Cayley', 'TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph']
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
RUNTIME = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
ABI = "46bc52e7df9951794fac271d46a5013a"
HELPER = 'tools/lean/disc_raw_full_convergence_ea06_hosted.py'
BASE_WORKFLOW = '.github/workflows/disc-raw-full-convergence-ea06.yml'
STAGED_HELPER = 'tools/lean/disc_raw_full_convergence_ea06_staged.py'
WORKFLOW = '.github/workflows/disc-raw-full-convergence-ea06.yml'
# The base records its helper and the common scoped workflow.
CONTROLLER_HASHES = {'tools/lean/disc_raw_full_convergence_ea06_hosted.py': '0aef98a9141d0e42fa599e11f48a8742b3b2a20daf2b8fa15cd1bab540ac8afe', '.github/workflows/disc-raw-full-convergence-ea06.yml': '018af24315ab98bd4acb7e11246568bae204c581bce74751cbdf84233d4fb21c'}
# Bind the independently reviewed, actually activated staged source and workflow.
STAGED_CONTROLLER_HASHES = {'tools/lean/disc_raw_full_convergence_ea06_staged.py': 'a6d14015bb25acb48cfdeb265c4805aa1d881041e6b85c5b2f38bd14cd7097e4', '.github/workflows/disc-raw-full-convergence-ea06.yml': '018af24315ab98bd4acb7e11246568bae204c581bce74751cbdf84233d4fb21c', 'tools/lean/disc_raw_full_convergence_ea06_native_retry.json': 'b2386d37f5a2ee713e15e2b088069bd560963f3f584c56c2ccc632170634d3d7', 'tools/lean/disc_raw_full_convergence_ea06_prerequisite_cache.py': 'aa5270c01051b41bbc35c5491786a84967619e0531f3987832282f1649b2d714'}
ALL_CONTROLLER_HASHES = {**CONTROLLER_HASHES, **STAGED_CONTROLLER_HASHES}
CONTROLS = {
    "AGENTS.md": "403ef4f2862ac2d094e7c4c25f04362bfad9e77d5cf5fd17ffbbfd17b814defc",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "tools/lean/local_ci.py": "860f0aad1ddbd02554b12c5e6e2a49aa8452995cf1857aec63a7f77666a2ab28"}
MANIFEST = 'ci/lean/contributions/disc-raw-full-convergence-ea06.json'
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

AUDITS = ['JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit', 'JainFirst.Unconditional.DiscRawFullConvergence.Audit']
DONOR = '8dff0128950400292d98f16e584be93e058ac31e'
LEDGER_READER_SHA256 = 'aabce0beefae74fb7b725299c097bc7a2cc9dad9c670e993553f258f3b43de73'
CRITERIA_SHA256 = 'd285557afe5271e820ff21f09aea32b70f77fa1b6803ac9f9efe834990e590d1'
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*")


CACHE_PROOF = '3f4cd63c712dabeff4ffd54984a564ac830c0130'
CACHE_CONTROLLER = 'dcebffb96e055320bb9b537bcf2e28e6681c0c9e'
CACHE_RUN = 48540454678
CACHE_ARTIFACT = 16405319570
CACHE_ZIP_SHA256 = '604f825e78056a98c9b9bc75a854af21f5686ecaefa5cafcb377d01651a1e1d6'
CACHE_ARCHIVE_SHA256 = 'f719f5911660ea3aae5a70f3318266550849030456ae90a464ce8568d6b3551a'
CACHE_MANIFEST_SHA256 = 'cfa281830e1c3ad87c6e1b7a158df47080788afc59f94143fc91c8a40be538e7'
CACHE_GRAPH_SHA256 = 'ec891c3b34673a93542fca5301252397b021c8d4ea7b4885dbed275432a8b0e4'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def source_path(module):
    require(MODULE.fullmatch(module), "Invalid project module " + module)
    return module.replace(".", "/") + ".lean"


def literal_imports(text):
    """Read only Lean's module/prelude/import header; one module per import.

    The optional public/meta/import-all grammar was independently checked
    against Lean v4.36.0 src/Lean/Parser/Module.lean. Header whitespace can
    include nested block comments and line comments.
    """
    pos = 0

    def token():
        nonlocal pos
        while True:
            while pos < len(text) and text[pos].isspace():
                pos += 1
            if text.startswith("--", pos):
                end = text.find("\n", pos)
                pos = len(text) if end < 0 else end + 1
                continue
            if text.startswith("/-", pos):
                pos += 2
                depth = 1
                while depth:
                    require(pos < len(text), "Unterminated Lean header comment")
                    if text.startswith("/-", pos):
                        depth += 1
                        pos += 2
                    elif text.startswith("-/", pos):
                        depth -= 1
                        pos += 2
                    else:
                        pos += 1
                continue
            match = re.match(r"[A-Za-z_][A-Za-z_0-9'.]*", text[pos:])
            if match is None:
                return None
            pos += len(match.group())
            return match.group()

    current = token()
    if current == "module":
        current = token()
    if current == "prelude":
        current = token()
    result = []
    while current is not None:
        if current == "public":
            current = token()
        if current == "meta":
            current = token()
        if current != "import":
            break
        current = token()
        if current == "all":
            current = token()
        require(current is not None, "Missing Lean import module")
        result.append(current)
        current = token()
    return sorted(set(result))


def git_blobs(repo, paths):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1")
    process = subprocess.Popen(
        ["git", "--no-optional-locks", "-C", str(repo), "cat-file", "--batch"],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    result = {}
    try:
        for path in sorted(set(paths)):
            process.stdin.write((PROOF + ":" + path + "\n").encode())
            process.stdin.flush()
            header = process.stdout.readline().decode().split()
            require(len(header) == 3 and header[1] == "blob", "Missing pinned Git blob " + path)
            size = int(header[2])
            require(size <= 16 * 1024**2, "Unexpectedly large pinned source")
            data = process.stdout.read(size)
            require(len(data) == size and process.stdout.read(1) == b"\n", "Truncated Git blob")
            require(hashlib.sha1(b"blob " + str(size).encode() + b"\0" + data).hexdigest() == header[0],
                    "Git object hash mismatch")
            result[path] = {"sha256": digest(data), "git_blob": header[0]}
            if path.startswith("JainFirst") and path.endswith(".lean"):
                result[path]["literal_imports"] = literal_imports(data.decode())
    finally:
        process.stdin.close()
        process.stdout.close()
        error = process.stderr.read()
        code = process.wait()
    require(code == 0, "Read-only Git source lookup failed: " + error.decode(errors="replace"))
    return result


MAX_RAW_BYTES = 8 * 1024**3
MAX_MANIFEST_BYTES = 16 * 1024**2
MAX_ARCHIVE_BYTES = 2 * 1024**3
MAX_OUTER_BYTES = MAX_ARCHIVE_BYTES + MAX_MANIFEST_BYTES + 1024**2
MAX_MATERIALIZED_MEMBER_BYTES = 1024**3
MAX_LOCAL_SPOOL_BYTES = 3 * 1024**3


def stream_digest(stream):
    h = hashlib.sha256()
    count = 0
    while True:
        block = stream.read(1024 * 1024)
        if not block:
            break
        h.update(block)
        count += len(block)
    return h.hexdigest(), count


def file_digest(path):
    with path.open("rb") as stream:
        return stream_digest(stream)[0]


class SpoolBudgetWriter:
    """Bound actual local compressed writes; does not change packet scope."""
    def __init__(self, stream, owner):
        self.stream, self.owner = stream, owner
        self.name = stream.name

    def write(self, data):
        require(self.owner.compressed_bytes + len(data) <= MAX_LOCAL_SPOOL_BYTES,
                "Local compressed review spool exceeds its finite bound")
        written = self.stream.write(data)
        self.owner.compressed_bytes += written
        return written

    def tell(self):
        return self.stream.tell()

    def flush(self):
        return self.stream.flush()


class PacketMembers(Mapping):
    """Hash every actual member while retaining lossless compressed local bytes."""
    def __init__(self, root):
        self.root = root
        root.mkdir(mode=0o700, parents=True, exist_ok=False)
        (root / "members").mkdir()
        self.records = {}
        self.compressed_bytes = 0

    def __len__(self):
        return len(self.records)

    def __iter__(self):
        return iter(self.records)

    def __contains__(self, name):
        return name in self.records

    def __getitem__(self, name):
        row = self.records[name]
        require(row["bytes"] <= MAX_MATERIALIZED_MEMBER_BYTES,
                "Member requires a dedicated streaming reader: " + name)
        with self.open(name) as stream:
            raw = stream.read()
        require(len(raw) == row["bytes"] and digest(raw) == row["sha256"],
                "Lossless local member spool changed: " + name)
        return raw

    def open(self, name):
        return gzip.open(self.root / self.records[name]["gzip_path"], "rb")

    def sha(self, name):
        return self.records[name]["sha256"]

    def byte_count(self, name):
        return self.records[name]["bytes"]

    def inventory(self, name):
        return {key: self.records[name][key] for key in ("bytes", "sha256")}

    def add(self, name, size, source):
        require(name not in self.records, "Duplicate raw member")
        relative = "members/" + str(len(self.records)).zfill(6) + ".gz"
        path = self.root / relative
        h = hashlib.sha256()
        count = 0
        with path.open("xb") as raw_output:
            bounded = SpoolBudgetWriter(raw_output, self)
            with gzip.GzipFile(fileobj=bounded, mode="wb", compresslevel=1, mtime=0) as output:
                while count < size:
                    block = source.read(min(1024 * 1024, size - count))
                    require(bool(block), "Truncated raw tar member: " + name)
                    h.update(block)
                    count += len(block)
                    output.write(block)
                require(source.read(1) == b"", "Raw member length differs: " + name)
        self.records[name] = {"bytes": count, "sha256": h.hexdigest(),
                              "gzip_path": relative}



def donor_tree(repo):
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1",
               GIT_NO_LAZY_FETCH="1")
    raw = subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), "ls-tree", "-r", "-z", DONOR], env=env)
    result = {}
    for item in raw.split(b"\0"):
        if item:
            metadata, name = item.split(b"\t", 1)
            mode, kind, oid = metadata.decode("ascii").split()
            path = name.decode("utf-8", errors="strict")
            require(path not in result, "Duplicate immutable donor tree path")
            result[path] = (mode, kind, oid)
    return result


def finite_ledger(files, reader_path, criteria_path):
    reader_bytes = reader_path.read_bytes()
    require(digest(reader_bytes) == LEDGER_READER_SHA256
            and file_digest(criteria_path) == CRITERIA_SHA256,
            "Independently reviewed finite reader or criteria differs")
    namespace = {"__name__": "ea06_pinned_finite_ledger", "__file__": str(reader_path)}
    exec(compile(reader_bytes, str(reader_path), "exec"), namespace)
    destination = files.root / "finite-ledger-inputs"
    destination.mkdir()
    selected = {
        "audit.log": ("run/logs/" + PREFIX + "Audit.log", 64 * 1024**2),
        "Audit.lean": ("source/" + source_path(PREFIX + "Audit"), 1024**2),
        "ContractAudit.lean": ("source/" + source_path(PREFIX + "ContractAudit"), 1024**2),
    }
    for leaf, (member, limit) in selected.items():
        require(member in files and 0 < files.byte_count(member) <= limit,
                "Unexpected finite ledger input scope or size")
        with files.open(member) as src, (destination / leaf).open("xb") as out:
            while block := src.read(65536):
                out.write(block)
        require(file_digest(destination / leaf) == files.sha(member),
                "Finite ledger input is not the authenticated packet member")
    report = namespace["reconcile"](destination / "audit.log", destination / "Audit.lean",
                                    destination / "ContractAudit.lean", criteria_path)
    require(file_digest(reader_path) == LEDGER_READER_SHA256
            and file_digest(criteria_path) == CRITERIA_SHA256,
            "Reviewed finite ledger controls changed during execution")
    report["reader_sha256"] = LEDGER_READER_SHA256
    report_path = files.root / "finite-ledger-reconciliation.json"
    with report_path.open("x") as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write("\n")
    return report, report_path


def reconcile_prerequisite_reuse(files, graph, prerequisites, prerequisite_order):
    """Bind historical successful dependency compiles to current exact inputs.

    The earlier producer failed only in owned roots. Its outer ZIP, inner
    archive and manifest identities below were independently acquired before
    this retry. Current owned roots still require their fresh common receipts.
    """
    prefix = "control/prerequisite-cache/"
    names = {prefix + name for name in ("authority.json", "manifest.json", "qualification.json",
                                      "source-graph.json", "prerequisite-results.json")}
    names.update(prefix + "receipts/" + module + ".json" for module in EXTRA)
    require({name for name in files if name.startswith(prefix)} == names,
            "Unexpected or incomplete historical prerequisite cache evidence")
    read = lambda name: json.loads(files[name])
    require(files.sha(prefix + "manifest.json") == CACHE_MANIFEST_SHA256
            and files.byte_count(prefix + "manifest.json") == 207185,
            "Historical prerequisite manifest is not the independently authenticated bytes")
    manifest = read(prefix + "manifest.json")
    require(manifest["schema"] == "disc-raw-full-convergence-hosted-raw-evidence-ea06/v1"
            and manifest["proof_commit"] == CACHE_PROOF and manifest["controller_commit"] == CACHE_CONTROLLER
            and manifest["action"] == ACTION and manifest["owned_roots"] == OWNED
            and manifest["audit_roots"] == AUDITS and manifest["allowed_prerequisites"] == EXTRA
            and manifest["borrowed_dependency_bodies_included"] is False,
            "Historical prerequisite manifest scope differs")
    inventory = manifest["files"]
    require(len(inventory) == 1074 and sum(row["bytes"] for row in inventory.values()) == 160277607,
            "Historical prerequisite raw inventory differs")
    authority = read(prefix + "authority.json")
    run, artifact = authority["run"], authority["artifact"]
    producer = artifact["workflow_run"]
    require(authority["schema"] == "ea06-prerequisite-cache-authority/v1"
            and authority["download"] == {"method": "gh api", "artifact_id": CACHE_ARTIFACT}
            and authority["acceptance"] == "historical-dependency-progress-only"
            and run["id"] == CACHE_RUN and run["run_attempt"] == 1
            and run["head_sha"] == CACHE_CONTROLLER and run["head_branch"] == "codex/disc-raw-full-convergence-ea06"
            and run["event"] == "push" and run["path"] == WORKFLOW
            and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean"
            and run["head_repository"]["full_name"] == "gexahedron/unit-vector-flows-lean",
            "Historical prerequisite run identity differs")
    require(artifact["id"] == CACHE_ARTIFACT and artifact["size_in_bytes"] == 41295671
            and artifact["name"] == "disc-raw-full-convergence-ea06-raw-48540454678-1"
            and artifact["digest"] == "sha256:" + CACHE_ZIP_SHA256 and artifact["expired"] is False
            and producer["id"] == CACHE_RUN and producer["head_sha"] == CACHE_CONTROLLER
            and producer["head_branch"] == "codex/disc-raw-full-convergence-ea06"
            and producer["repository_id"] == run["repository"]["id"]
            and producer["head_repository_id"] == run["head_repository"]["id"],
            "Historical prerequisite artifact identity differs")

    def historical_member(current, previous):
        require(previous in inventory and files.inventory(current) == inventory[previous],
                "Reused evidence bytes differ from the authenticated historical manifest: " + previous)

    historical_member(prefix + "source-graph.json", "control/source-graph.json")
    require(files.sha(prefix + "source-graph.json") == CACHE_GRAPH_SHA256,
            "Historical prerequisite source graph differs")
    old_graph = read(prefix + "source-graph.json")
    require(old_graph["proof_commit"] == CACHE_PROOF and old_graph["owned"] == graph["owned"]
            and old_graph["extra"] == graph["extra"]
            and old_graph["baseline_modules"] == graph["baseline_modules"]
            and set(old_graph["modules"]) == set(graph["modules"])
            and all(old_graph["modules"][module] == row for module, row in graph["modules"].items()
                    if module not in OWNED),
            "Historical/current non-owned source and direct-import graphs differ")
    stable_names = ("runtime-qualification.json", "identity.json", "inherited-artifacts.json",
                    "external-library-artifacts.json")
    for name in stable_names:
        historical_member("control/" + name, "control/" + name)
    qualification = read(prefix + "qualification.json")
    expected_qualification = {"schema": "ea06-prerequisite-cache-qualification/v1",
        "source_proof": CACHE_PROOF, "source_controller": CACHE_CONTROLLER,
        "source_run": CACHE_RUN, "source_attempt": 1, "source_artifact": CACHE_ARTIFACT,
        "zip_sha256": CACHE_ZIP_SHA256, "archive_sha256": CACHE_ARCHIVE_SHA256,
        "manifest_sha256": CACHE_MANIFEST_SHA256, "authority_sha256": files.sha(prefix + "authority.json"),
        "historical_graph_sha256": CACHE_GRAPH_SHA256,
        "current_graph_sha256": files.sha("control/source-graph.json"),
        "current_proof": PROOF, "current_inputs_equal": {name: files.sha("control/" + name) for name in stable_names},
        "prerequisites": EXTRA, "owned_outputs_admitted": [],
        "acceptance": "dependency-cache-only-all-owned-roots-still-fresh"}
    require(qualification == expected_qualification, "Prerequisite cache current-input qualification differs")
    historical_member(prefix + "prerequisite-results.json", "control/prerequisite-results.json")
    previous_results = read(prefix + "prerequisite-results.json")
    require(previous_results["exact_allowlist"] == EXTRA
            and [row["module"] for row in previous_results["records"]] == prerequisite_order,
            "Historical prerequisite result scope/order differs")
    prior_by_name = {row["module"]: row for row in previous_results["records"]}
    require(len(prior_by_name) == 84, "Historical prerequisite results are not unique and complete")
    for row in prerequisites["records"]:
        module = row["module"]
        previous = prior_by_name[module]
        old_member = prefix + "receipts/" + module + ".json"
        historical_member(old_member, "control/prerequisite-receipts/" + module + ".json")
        require(read(old_member) == previous and "reused_from" not in previous,
                "Historical individual prerequisite receipt differs")
        unchanged = dict(row)
        reuse = unchanged.pop("reused_from", None)
        require(unchanged == previous and isinstance(reuse, dict),
                "Current prerequisite does not preserve the complete historical compiler receipt")
        duration = reuse.get("elapsed_seconds")
        require(isinstance(duration, (int, float)) and not isinstance(duration, bool)
                and math.isfinite(duration) and duration >= 0,
                "Prerequisite requalification duration is invalid")
        require(reuse == {"run": CACHE_RUN, "attempt": 1, "artifact": CACHE_ARTIFACT,
            "proof_commit": CACHE_PROOF, "controller_commit": CACHE_CONTROLLER,
            "receipt_sha256": files.sha(old_member), "manifest_sha256": CACHE_MANIFEST_SHA256,
            "qualification_sha256": files.sha(prefix + "qualification.json"),
            "current_inputs_stable": True, "elapsed_seconds": duration,
            "acceptance": "historical-dependency-compile-requalified-no-owned-proof-acceptance"},
            "Current prerequisite reuse provenance differs")
        historical_member("source/" + source_path(module), "source/" + source_path(module))
        historical_member("control/prerequisite-logs/" + module + ".log",
                          "control/prerequisite-logs/" + module + ".log")
        for suffix in PARTS:
            member = "prerequisites/" + module.replace(".", "/") + suffix
            historical_member(member, member)
    return {"source_run": CACHE_RUN, "source_attempt": 1, "source_proof": CACHE_PROOF,
        "source_controller": CACHE_CONTROLLER, "artifact_id": CACHE_ARTIFACT,
        "zip_sha256": CACHE_ZIP_SHA256, "archive_sha256": CACHE_ARCHIVE_SHA256,
        "manifest_sha256": CACHE_MANIFEST_SHA256, "qualification_sha256": files.sha(prefix + "qualification.json"),
        "historical_compilations": 84, "current_requalifications": 84, "owned_outputs_admitted": [],
        "authority_basis": "Earlier independent acquisition fixed the exact ZIP/archive/manifest identities; the current source-bound producer requalified every dependency receipt and artifact",
        "acceptance": "dependency-cache reconciliation only; all ten owned fresh roots and finite audits remain mandatory"}


def reconcile_prerequisite_batches(files, prerequisite_order, environment):
    """Bind every completed batch to the independently reconciled packet inputs."""
    firsts = list(range(1, 85, 12))
    prefix = "control/prerequisite-batches/"
    expected_members = {prefix + str(first) + ".json" for first in firsts}
    require({name for name in files if name.startswith(prefix)} == expected_members,
            "Exact seven prerequisite batch receipts are required")
    logs = {"control/staged-prerequisite-batch-" + str(first) + ".log" for first in firsts}
    require({name for name in files if name.startswith("control/staged-prerequisite-")
             and name.endswith(".log")} == logs,
            "Expected seven complete outer batch logs instead of per-module process logs")
    names = ("runtime-qualification.json", "source-graph.json", "staged-binding.json",
        "native-hydration.json", "inherited-artifacts.json", "external-library-artifacts.json",
        "donor-source-equality.json", "native-retry-scope.json", "identity.json")
    expected_boundary = {
        "files_sha256": {name: files.sha("control/" + name) for name in names},
        "plan_sha256": files.sha("run/plan.json"),
        "controller_files": ALL_CONTROLLER_HASHES,
        "stage_environment": environment}
    rows = []
    fields = {"schema", "proof_commit", "controller_commit", "run_id", "run_attempt",
        "first", "last", "indices", "modules", "before", "after",
        "prefix_output_facets_rechecked", "receipts_sha256", "acceptance"}
    for first in firsts:
        row = json.loads(files[prefix + str(first) + ".json"])
        modules = prerequisite_order[first - 1:first + 11]
        require(set(row) == fields
                and row["schema"] == "ea06-disc-raw-prerequisite-batch/v1"
                and row["proof_commit"] == PROOF and row["controller_commit"] == CONTROLLER
                and row["run_id"] == str(RUN) and row["run_attempt"] == str(ATTEMPT)
                and type(row["first"]) is int and type(row["last"]) is int
                and row["first"] == first and row["last"] == first + 11
                and all(type(i) is int for i in row["indices"])
                and row["indices"] == list(range(first, first + 12))
                and row["modules"] == modules and len(modules) == 12
                and row["prefix_output_facets_rechecked"] == (first + 11) * len(PARTS)
                and row["acceptance"] == "dependency-cache-progress-only-no-owned-proof-acceptance",
                "Prerequisite batch identity, exact order or facet prefix differs")
        require(row["before"] == expected_boundary and row["after"] == expected_boundary,
                "Batch boundary differs from actual authenticated input bytes or environment")
        require(row["receipts_sha256"] == {
            module: files.sha("control/prerequisite-receipts/" + module + ".json") for module in modules},
            "Batch individual receipt hashes differ")
        rows.append({"first": first, "last": first + 11, "modules": modules,
            "receipt_sha256": files.sha(prefix + str(first) + ".json"),
            "prefix_output_facets_rechecked": row["prefix_output_facets_rechecked"]})
    return {"schema": "ea06-disc-raw-batch-reconciliation/v1", "batches": rows,
        "global_before_after_input_boundary": expected_boundary,
        "per_module_receipts": 84, "final_prerequisite_facets": 504,
        "actual_control_plan_controller_environment_hashes_checked": True,
        "acceptance": "dependency-cache boundary only; all ten fresh roots and finite audits remain mandatory"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--authority-json", type=Path, required=True)
    parser.add_argument("--outer-zip", type=Path, required=True)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--checksum-file", type=Path, required=True)
    parser.add_argument("--outside-manifest", type=Path, required=True)
    parser.add_argument("--git-repo", type=Path, required=True)
    parser.add_argument("--ledger-reader", type=Path, required=True)
    parser.add_argument("--criteria", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    immutable_inputs = {
        str(path.resolve()): file_digest(path) for path in
        (args.authority_json, args.outer_zip, args.archive, args.checksum_file,
         args.outside_manifest, args.ledger_reader, args.criteria, Path(__file__))}
    require(isinstance(RUN, int) and not isinstance(RUN, bool) and RUN > 0
            and isinstance(ATTEMPT, int) and not isinstance(ATTEMPT, bool) and ATTEMPT > 0
            and re.fullmatch(r"[0-9a-f]{40}", CONTROLLER)
            and all(re.fullmatch(r"[0-9a-f]{64}", value)
                    for value in STAGED_CONTROLLER_HASHES.values()),
            "Unbound staged producer: this draft cannot reconcile any packet")
    require(not args.output.exists(), "Use a new immutable report destination")
    require(0 < args.archive.stat().st_size <= MAX_ARCHIVE_BYTES, "Raw archive exceeds compressed bound")
    archive_sha = file_digest(args.archive)
    # This file must be acquired separately through the authenticated GitHub
    # connector. Its API snapshots are the caller's explicit trust input.
    authority_bytes = args.authority_json.read_bytes()
    authority = json.loads(authority_bytes)
    require(authority["schema"] == "jain-disc-raw-ea06-authenticated-github-acquisition/v1",
            "Missing independent GitHub acquisition authority")
    api_root = "https://api.github.com/repos/gexahedron/unit-vector-flows-lean"
    require(authority["source_urls"]["run"] == api_root + "/actions/runs/" + str(RUN) + "/attempts/" + str(ATTEMPT)
            and authority["source_urls"]["artifacts"] == api_root + "/actions/runs/" + str(RUN) + "/artifacts?per_page=100",
            "Acquisition source URLs do not name the pinned run/attempt")
    live_run, live_artifact = authority["run"], authority["artifact"]
    require(live_run["id"] == RUN and live_run["run_attempt"] == ATTEMPT
            and live_run["head_sha"] == CONTROLLER and live_run["status"] == "completed"
            and live_run["conclusion"] == "success"
            and live_run["event"] == "push" and live_run["head_branch"] == "codex/ea06-disc-paper-validation"
            and live_run["path"] == WORKFLOW
            and live_run["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean"
            and live_run["head_repository"]["full_name"] == "gexahedron/unit-vector-flows-lean",
            "Independent live producer metadata does not bind the expected controller")
    require(live_artifact["name"] == "disc-raw-full-convergence-ea06-raw-" + str(RUN) + "-" + str(ATTEMPT)
            and live_artifact["expired"] is False and live_artifact["workflow_run"]["id"] == RUN
            and live_artifact["workflow_run"]["head_sha"] == CONTROLLER
            and live_artifact["workflow_run"]["repository_id"] == 1477884363
            and live_artifact["workflow_run"]["head_repository_id"] == 1477884363
            and authority["download"]["artifact_id"] == live_artifact["id"]
            and authority["download"]["method"] == "github_actions_rest_artifact_download",
            "Independent artifact acquisition metadata differs")
    require(0 < args.outer_zip.stat().st_size == live_artifact["size_in_bytes"] <= MAX_OUTER_BYTES,
            "Outer artifact byte size differs or exceeds review bound")
    outer_sha = file_digest(args.outer_zip)
    require(live_artifact["digest"] == "sha256:" + outer_sha,
            "Outer artifact digest differs from independently fetched GitHub metadata")
    with zipfile.ZipFile(args.outer_zip) as zipped:
        infos = zipped.infolist()
        names = [i.filename for i in infos]
        require(len(names) == len(set(names)), "Duplicate outer ZIP entry")
        for info in infos:
            path = PurePosixPath(info.filename.rstrip("/"))
            require(not path.is_absolute() and ".." not in path.parts
                    and path.as_posix() == info.filename.rstrip("/") and not info.flag_bits & 1,
                    "Unsafe or encrypted outer ZIP entry")
        require(sum(i.file_size for i in infos) <= MAX_ARCHIVE_BYTES + MAX_MANIFEST_BYTES + 1024,
                "Outer artifact expands beyond review bound")

        require(set(names) == {"evidence.tar.gz", "manifest.json", "evidence.sha256"}
                and len(names) == 3, "Final staged artifact must contain exactly three root packet files")

        def exact_small_packet_member(leaf, maximum):
            info = zipped.getinfo(leaf)
            require(not info.is_dir() and info.file_size <= maximum, "Unexpected packet ZIP member")
            return zipped.read(leaf)

        archive_info = zipped.getinfo("evidence.tar.gz")
        require(not archive_info.is_dir() and archive_info.file_size == args.archive.stat().st_size
                and archive_info.file_size <= MAX_ARCHIVE_BYTES, "Unexpected raw archive ZIP member")
        with zipped.open("evidence.tar.gz") as member_stream:
            zipped_archive_sha, zipped_archive_bytes = stream_digest(member_stream)
        require(zipped_archive_sha == archive_sha and zipped_archive_bytes == archive_info.file_size
                and exact_small_packet_member("manifest.json", MAX_MANIFEST_BYTES) == args.outside_manifest.read_bytes()
                and exact_small_packet_member("evidence.sha256", 1024) == args.checksum_file.read_bytes(),
                "Raw packet files are not the authenticated outer ZIP members")
    require(args.checksum_file.read_text().split() == [archive_sha, "evidence.tar.gz"],
            "Raw archive checksum differs")
    files = PacketMembers(args.output.with_name(args.output.name + ".streamed"))
    total = 0
    with tarfile.open(args.archive, "r|gz") as tar:
        for member in tar:
            p = PurePosixPath(member.name)
            require(member.isfile() and not p.is_absolute() and ".." not in p.parts
                    and p.as_posix() == member.name and member.name not in files
                    and member.size >= 0,
                    "Unsafe, duplicate, or nonregular archive member")
            total += member.size
            require(total <= MAX_RAW_BYTES + MAX_MANIFEST_BYTES, "Raw archive exceeds reviewed bound")
            if member.name == "manifest.json":
                require(member.size <= MAX_MANIFEST_BYTES, "Raw manifest exceeds reviewed bound")
            else:
                require(member.size <= MAX_RAW_BYTES, "Raw member exceeds reviewed bound")
            with tar.extractfile(member) as member_stream:
                files.add(member.name, member.size, member_stream)
    require("manifest.json" in files and total - files.byte_count("manifest.json") <= MAX_RAW_BYTES,
            "Raw non-manifest member total exceeds reviewed bound")
    require(files.get("manifest.json") == args.outside_manifest.read_bytes(),
            "Internal and external packet manifests differ")
    manifest = json.loads(files["manifest.json"])
    require(set(files) == set(manifest["files"]) | {"manifest.json"}, "Packet inventory differs")
    for name, row in manifest["files"].items():
        require(row == files.inventory(name),
                "Packet member byte inventory differs: " + name)
    require(manifest["schema"] == "disc-raw-full-convergence-hosted-raw-evidence-ea06/v1"
            and manifest["proof_commit"] == PROOF and manifest["controller_commit"] == CONTROLLER
            and manifest["action"] == ACTION and manifest["owned_roots"] == OWNED
            and manifest["audit_roots"] == AUDITS
            and manifest["allowed_prerequisites"] == EXTRA
            and manifest["borrowed_dependency_bodies_included"] is False,
            "Raw packet scope or producer pin differs")

    def read(name):
        require(name in files, "Required packet record absent: " + name)
        return json.loads(files[name])

    checkpoint = read("control/staged-checkpoint.json")
    require(checkpoint["schema"] == "ea06-staged-checkpoint/v1"
            and checkpoint["label"] == "final" and checkpoint["proof_commit"] == PROOF
            and checkpoint["controller_commit"] == CONTROLLER
            and checkpoint["run_id"] == str(RUN) and checkpoint["run_attempt"] == str(ATTEMPT)
            and checkpoint["acceptance"] == "diagnostic-and-dependency-progress-only-no-action-acceptance",
            "Not the exact final staged checkpoint from the independently bound run")
    for path, expected in CONTROLLER_HASHES.items():
        require(files.sha("controller/" + path) == expected, "Reviewed controller byte mismatch")
    staged_sources = read("control/staged-controller-source.json")
    require(staged_sources["schema"] == "ea06-staged-controller-source/v1"
            and staged_sources["acceptance"] == "raw-source-only"
            and set(staged_sources["files"]) == set(STAGED_CONTROLLER_HASHES),
            "Staged controller source scope differs")
    embedded_members = set()
    for path, expected in STAGED_CONTROLLER_HASHES.items():
        row = staged_sources["files"][path]
        require(isinstance(row["text"], str), "Staged controller source must be literal UTF-8 text")
        raw = row["text"].encode("utf-8")
        member = "control/controller-source/" + path + ".log"
        require(row["packet_member"] == member and row["bytes"] == len(raw)
                and row["sha256"] == expected and digest(raw) == expected
                and files.get(member) == raw, "Exact embedded staged controller bytes differ")
        embedded_members.add(member)
    require({name for name in files if name.startswith("control/controller-source/")} == embedded_members,
            "Unexpected staged controller source member")
    for path, expected in CONTROLS.items():
        require(files.sha("source/" + path) == expected, "Pinned common control mismatch")
    contribution = read("source/" + MANIFEST)
    require(contribution["action"] == ACTION and contribution["audits"] == AUDITS
            and sorted(contribution["roots"] + contribution["audits"]) == OWNED,
            "Contribution scope mismatch")
    provenance = read("control/runner-provenance.json")
    require(provenance["proof_commit"] == PROOF and provenance["controller_commit"] == CONTROLLER
            and provenance["controller_files"] == CONTROLLER_HASHES
            and provenance["common_controls"] == CONTROLS
            and provenance["compiler_sha256"] == COMPILER
            and provenance["owned_roots"] == OWNED
            and provenance["allowed_new_prerequisites"] == EXTRA,
            "Runner provenance differs from reviewed identities")
    workflow = provenance["workflow"]
    require(workflow["GITHUB_REPOSITORY"] == "gexahedron/unit-vector-flows-lean"
            and workflow["GITHUB_SHA"] == CONTROLLER and workflow["GITHUB_WORKFLOW_SHA"] == CONTROLLER
            and workflow["GITHUB_RUN_ID"] == str(RUN) and workflow["GITHUB_RUN_ATTEMPT"] == str(ATTEMPT)
            and workflow["GITHUB_EVENT_NAME"] == "push", "Actual hosted run binding differs")

    runtime = read("control/runtime-qualification.json")
    require(files.sha("control/runtime-qualification.json") == provenance["runtime_qualification_sha256"]
            and runtime["official_archive_sha256"] == RUNTIME
            and runtime["official_archive_bytes"] == 607649028 and runtime["release_asset"] == 755416458,
            "Authenticated runtime qualification binding differs")
    runtime_root = PurePosixPath(runtime["root"])
    require(runtime_root.is_absolute() and runtime_root.name == "lean-4.36.0-linux", "Unexpected runtime root")
    entries = runtime["entries"]
    for name, row in entries.items():
        path = PurePosixPath(name)
        require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
                "Invalid runtime inventory path")
        require(row["kind"] in ("file", "symlink"), "Unknown runtime entry kind")
        if row["kind"] == "file":
            require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) and 0 <= row["mode"] <= 0o777,
                    "Invalid runtime file identity")
    require(entries["bin/lean"]["kind"] == "file" and entries["bin/lean"]["sha256"] == COMPILER
            and "bin/lake" in entries, "Executed runtime binary inventory incomplete")

    def runtime_digest(relative, seen=()):
        require(relative not in seen and relative in entries, "Missing or cyclic runtime file alias")
        row = entries[relative]
        if row["kind"] == "file":
            return row["sha256"]
        target = PurePosixPath(row["target"])
        if target.is_absolute():
            require(target.is_relative_to(runtime_root), "Runtime alias escapes authenticated installation")
            parts = list(target.relative_to(runtime_root).parts)
        else:
            parts = list(PurePosixPath(relative).parent.parts)
            for component in target.parts:
                if component == "..":
                    require(bool(parts), "Runtime alias escapes authenticated installation")
                    parts.pop()
                elif component != ".":
                    parts.append(component)
        return runtime_digest(PurePosixPath(*parts).as_posix(), (*seen, relative))

    locked_packages = read("source/lake-manifest.json")["packages"]
    locked_names = {p["name"] for p in locked_packages}
    require(len(locked_names) == len(locked_packages)
            and all(p["type"] == "git" and re.fullmatch(r"[0-9a-f]{40}", p["rev"]) for p in locked_packages),
            "Pinned package manifest is not an exact Git revision inventory")
    identity = read("control/identity.json")
    require(identity["compiler_sha256"] == COMPILER and identity["platform"] == "Linux"
            and identity["architecture"] == "x86_64"
            and identity["configuration"] == {p: CONTROLS[p] for p in
                ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}
            and digest(json.dumps(identity, sort_keys=True).encode())[:32] == ABI,
            "Official runtime/configuration ABI mismatch")
    donor_run = read("control/donor-run.json")
    donor_artifact = read("control/donor-artifact.json")
    donor_marker = read("control/donor-checkpoint.json")
    donor_sha = DONOR
    require(donor_run["id"] == 48169698680 and donor_run["run_attempt"] == 1
            and donor_run["head_sha"] == donor_sha and donor_run["conclusion"] == "success"
            and donor_run["status"] == "completed" and donor_run["event"] == "push"
            and donor_run["head_branch"] == "main" and donor_run["path"] == ".github/workflows/lean-ci.yml"
            and donor_run["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean"
            and donor_run["head_repository"]["full_name"] == "gexahedron/unit-vector-flows-lean",
            "Authenticated donor run mismatch")
    require(donor_artifact["id"] == 16223281123 and donor_artifact["expired"] is False
            and donor_artifact["name"] == "lean-checkpoint-1"
            and donor_artifact["workflow_run"]["repository_id"] == 1477884363
            and donor_artifact["workflow_run"]["head_repository_id"] == 1477884363
            and donor_artifact["size_in_bytes"] == 3599096777
            and donor_artifact["digest"] == "sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"
            and donor_artifact["workflow_run"]["id"] == 48169698680
            and donor_artifact["workflow_run"]["head_sha"] == donor_sha, "Authenticated donor artifact mismatch")
    require(donor_marker["schema"] == "jain-lean-checkpoint-v1"
            and donor_marker["identity"] == identity and donor_marker["source_commit"] == donor_sha
            and donor_marker["producer"] == {
                "GITHUB_REPOSITORY": "gexahedron/unit-vector-flows-lean",
                "GITHUB_RUN_ID": "48169698680", "GITHUB_RUN_ATTEMPT": "1",
                "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": donor_sha,
                "GITHUB_WORKFLOW_SHA": donor_sha}
            and len(donor_marker["files_sha256"]) == 101476
            and donor_marker["acceptance"] == "cache-and-progress-only", "Donor marker binding mismatch")
    restore = read("control/donor-restore.json")
    require(restore["exit_code"] == 0
            and restore["archive_sha256"] == "3d6f3eb2457059362a4cea43697333472e2b4df61c75aff7db2b14aab979b051"
            and restore["zip_sha256"] == donor_artifact["digest"].split(":")[1], "Donor restoration failed")

    del donor_marker, donor_run, donor_artifact, restore

    graph = read("control/source-graph.json")
    nodes = graph["modules"]
    baseline = set(graph["baseline_modules"])
    require(graph["proof_commit"] == PROOF and graph["owned"] == OWNED and graph["extra"] == EXTRA
            and len(baseline) == 2851 and not baseline.intersection(OWNED + EXTRA)
            and set(nodes) == baseline | set(OWNED) | set(EXTRA), "Closed source graph scope mismatch")
    retry = read("control/native-retry-scope.json")
    require(files.sha("control/native-retry-scope.json") ==
            STAGED_CONTROLLER_HASHES["tools/lean/disc_raw_full_convergence_ea06_native_retry.json"]
            and retry["schema"] == "ea06-disc-raw-native-retry-scope/v1"
            and retry["proof_commit"] == PROOF and retry["owned_roots"] == OWNED
            and retry["prerequisites"] == EXTRA and retry["baseline_roots"] == BASELINE_ROOTS
            and retry["external_roots"] == EXTERNAL_ROOTS,
            "Reviewed native retry source/provenance scope differs")
    original_extra = set(retry["original_prerequisites"])
    original_baseline = set(nodes) - set(OWNED) - original_extra
    observed = retry["observed_missing_modules"]
    require(len(original_extra) == 5 and len(original_baseline) == 2930
            and retry["original_baseline_count"] == 2930
            and retry["unaffected_baseline_count"] == 2851
            and observed == sorted(set(observed)) and len(observed) == 27
            and set(observed) <= original_baseline,
            "Original source partition or observed native misses differ")
    affected = set(observed)
    while True:
        extended = affected | {m for m in original_baseline
                               if set(nodes[m]["project_imports"]) & affected}
        if extended == affected:
            break
        affected = extended
    unaffected = original_baseline - affected
    maximal = sorted(unaffected - {d for m in unaffected for d in nodes[m]["project_imports"]})
    require(len(affected) == 79 and sorted(affected) == retry["affected_inherited_modules"]
            and retry["affected_source_sha256"] == {m: nodes[m]["source_sha256"] for m in sorted(affected)}
            and baseline == unaffected and len(baseline) == 2851
            and all(set(nodes[m]["project_imports"]) <= unaffected for m in unaffected)
            and maximal == BASELINE_ROOTS and len(BASELINE_ROOTS) == 13
            and sorted(original_extra | affected) == EXTRA and len(EXTRA) == 84
            and len(EXTERNAL_ROOTS) == 19,
            "Observed native misses do not yield the independently checked closed retry scope")
    retry_failure = retry["observed_failure"]
    del retry, original_extra, original_baseline, observed, affected, unaffected, maximal, extended
    paths = [source_path(m) for m in nodes] + list(CONTROLS) + [MANIFEST]
    git = git_blobs(args.git_repo, paths)
    equality = read("control/donor-source-equality.json")
    require(equality["schema"] == "ea06-disc-raw-donor-source-equality/v1"
            and equality["proof_commit"] == PROOF and equality["donor_commit"] == DONOR
            and set(equality["modules"]) == baseline
            and equality["acceptance"] == "source-identity-only-native-no-build-qualification-still-required",
            "Inherited donor source identity scope differs")
    original_tree = donor_tree(args.git_repo)
    for module, row in equality["modules"].items():
        path = source_path(module)
        require(row == {"source": path, "donor_git_blob": git[path]["git_blob"],
                        "source_sha256": git[path]["sha256"]}
                and original_tree.get(path) == ("100644", "blob", git[path]["git_blob"]),
                "Inherited source differs from independently read immutable donor tree")
    del equality, original_tree
    for module, row in nodes.items():
        require(row["source"] == source_path(module)
                and row["source_sha256"] == git[row["source"]]["sha256"]
                and set(row["project_imports"]).issubset(nodes), "Pinned transitive source graph differs")
        literal = git[row["source"]]["literal_imports"]
        project = sorted(n for n in literal if n == "JainFirst" or n.startswith("JainFirst."))
        packages_direct = sorted(n for n in literal
            if n.split(".")[0] not in {"JainFirst", "Init", "Lean", "Std", "Lake"})
        require(row["project_imports"] == project and row["package_imports"] == packages_direct,
                "Compiler source graph differs from pinned literal import header")

    def reachable(roots):
        reached, pending = set(), list(roots)
        while pending:
            module = pending.pop()
            require(module in nodes, "Source graph contains missing dependency")
            if module not in reached:
                reached.add(module)
                pending.extend(nodes[module]["project_imports"])
        return reached

    require(reachable(BASELINE_ROOTS) == baseline and reachable(OWNED) == set(nodes),
            "Source graph baseline/owned reachability does not reconcile")
    query_record = read("control/dependency-graph-queries.json")
    queries = query_record["queries"]
    require(query_record["compiler_sha256"] == COMPILER
            and query_record["parser"] == "unchanged frozen hosted graph"
            and query_record["acceptance"] == "compiler-source-query-observation-only"
            and len(queries) == len(nodes), "Compiler source-query observation scope differs")
    source_nodes = {row["source"]: row for row in nodes.values()}
    require(len(source_nodes) == len(nodes)
            and {row["source"] for row in queries} == set(source_nodes),
            "Source-query observations do not cover the exact source graph")
    for index, row in enumerate(queries, 1):
        require(row["query"] == index and row["source_sha256"] == source_nodes[row["source"]]["source_sha256"]
                and row["acceptance"] == "compiler-source-query-observation-only"
                and re.fullmatch(r"[0-9a-f]{64}", row["compiler_returned_text_sha256"])
                and isinstance(row["elapsed_seconds"], (int, float))
                and math.isfinite(row["elapsed_seconds"]) and row["elapsed_seconds"] >= 0,
                "Invalid or mismatched compiler source-query observation")
    progress_rows = [json.loads(line) for line in
                     files["control/dependency-graph-progress.log"].decode("utf-8").splitlines()]
    require(progress_rows == queries, "Source-query progress log and complete observation record differ")
    source_query_observations = len(queries)
    del progress_rows, queries, query_record, source_nodes
    # Returned-text hashes are observations. Literal imports and pinned Git bytes
    # above independently establish the actual source graph; raw compiler text
    # is not present, so this script does not claim to reconstruct those hashes.
    require(sorted({n for m in OWNED + EXTRA for n in nodes[m]["package_imports"]}) == EXTERNAL_ROOTS,
            "Source graph package target scope differs")
    for module in OWNED + EXTRA:
        path = source_path(module)
        require(files.sha("source/" + path) == git[path]["sha256"], "Archived proof source differs from pinned Git")
    for path in list(CONTROLS) + [MANIFEST]:
        require(files.sha("source/" + path) == git[path]["sha256"], "Archived control differs from pinned Git")
    hydration = read("control/native-hydration.json")
    require(hydration["exit_code"] == 0 and hydration["project_compilation_permitted"] is False
            and hydration["command"] == ["lake", "--no-build", "--rehash", "--no-ansi", "--wfail", "build",
                *["+" + m + ":olean" for m in [*BASELINE_ROOTS, *EXTERNAL_ROOTS]]],
            "Native source-qualified hydration failed or permits cold compilation")

    plan = read("run/plan.json")
    summary = read("run/summary.json")
    require(plan["schema"] == "jain-lean-checkpoint-v1" and summary["schema"] == "jain-lean-checkpoint-v1"
            and plan["roots"] == OWNED and plan["audits"] == AUDITS
            and plan["action"] == ACTION and plan["source_commit"] == PROOF
            and plan["whole_project"] is False
            and plan["source_sha256"] == {m: nodes[m]["source_sha256"] for m in OWNED}, "Fresh plan differs")
    require(summary["plan"] == plan and summary["identity"] == identity
            and summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0,
            "Final full-boundary common strict run is not successful")
    strict_result = read("run/strict-results.json")
    require(strict_result["audits"] == AUDITS, "Common strict audit scope differs")
    strict = strict_result["records"]
    prerequisites = read("control/prerequisite-results.json")
    require(len(strict) == 10 and {r["module"] for r in strict} == set(OWNED), "Fresh root result inventory differs")
    require(prerequisites["exact_allowlist"] == EXTRA and len(prerequisites["records"]) == 84
            and {r["module"] for r in prerequisites["records"]} == set(EXTRA), "Prerequisite result inventory differs")
    first = strict[0]
    actual_source = PurePosixPath(first["compiler_command"][-1])
    proof_repo = actual_source
    for _ in PurePosixPath(source_path(first["module"])).parts:
        proof_repo = proof_repo.parent
    require(proof_repo.is_absolute() and proof_repo.name == "proof", "Unexpected proof checkout path")
    run_path = proof_repo / ".lean-ci/runs" / ("disc-raw-full-convergence-ea06-" + PROOF)
    gate = proof_repo / ".lean-ci/toolchains" / ABI / "bin/lean"
    compiler = runtime_root / "bin/lean"
    require(read("control/active-run.json") == {"run": str(run_path), "proof_commit": PROOF}, "Active run path binding differs")

    admission = read("control/staged-binding.json")
    require(admission["schema"] == "ea06-staged-admission/v1"
            and admission["proof_commit"] == PROOF
            and admission["controller_files"] == ALL_CONTROLLER_HASHES
            and admission["run_id"] == str(RUN) and admission["run_attempt"] == str(ATTEMPT)
            and admission["repo"] == str(proof_repo)
            and admission["output"] == str(proof_repo.parent / "export")
            and admission["jobs"] == 1 and admission["memory_mib"] == 10000
            and admission["owned_roots"] == OWNED and admission["prerequisites"] == EXTRA
            and admission["runtime_qualification_sha256"] == files.sha("control/runtime-qualification.json")
            and admission["source_graph_sha256"] == files.sha("control/source-graph.json")
            and admission["donor_source_equality_sha256"] == files.sha("control/donor-source-equality.json")
            and admission["native_retry_scope_sha256"] == files.sha("control/native-retry-scope.json")
            and admission["plan_sha256"] == files.sha("run/plan.json")
            and admission["acceptance"] == "admission-progress-only",
            "Staged admission identity or immutable input binding differs")
    environment = admission["stage_environment"]
    require(set(environment) == {
        "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS", "LAKE_CACHE_DIR",
        "LEAN", "LEAN_SYSROOT", "LEAN_PATH", "LAKE_OVERRIDE_LEAN", "JAIN_REAL_LEAN",
        "JAIN_LEAN_SLOTS", "JAIN_LEAN_JOBS", "JAIN_LEAN_MEMORY_MIB",
        "JAIN_RAWDISC_RUNTIME_ROOT", "JAIN_RAWDISC_RUNTIME_QUAL_SHA256"},
        "Staged compiler/cache environment scope differs")
    fixed_environment = {
        "LAKE_ARTIFACT_CACHE": "true", "LAKE_RESTORE_ARTIFACTS": "true",
        "LAKE_OVERRIDE_LEAN": "true", "LEAN": str(gate),
        "LEAN_SYSROOT": str(gate.parent.parent), "JAIN_REAL_LEAN": str(compiler),
        "JAIN_LEAN_JOBS": "1", "JAIN_LEAN_MEMORY_MIB": "10000",
        "JAIN_RAWDISC_RUNTIME_ROOT": str(runtime_root),
        "JAIN_RAWDISC_RUNTIME_QUAL_SHA256": files.sha("control/runtime-qualification.json")}
    require(all(environment[k] == v for k, v in fixed_environment.items()),
            "Staged execution environment differs from authenticated compiler/recipe")
    cache_root = PurePosixPath(environment["LAKE_CACHE_DIR"])
    require(cache_root.is_absolute() and cache_root.name == ABI
            and cache_root.as_posix() == environment["LAKE_CACHE_DIR"] and ".." not in cache_root.parts
            and environment["JAIN_LEAN_SLOTS"] == str(cache_root / "worker-slots")
            and isinstance(environment["LEAN_PATH"], str) and bool(environment["LEAN_PATH"]),
            "Staged cache/worker/import environment binding is incomplete")

    hydration_binding = read("control/staged-hydration-binding.json")
    require(hydration_binding["acceptance"] == "qualified-dependency-progress-only",
            "Unexpected native hydration binding disposition")
    for key, member in (("admission_sha256", "control/staged-binding.json"),
                        ("native_hydration_sha256", "control/native-hydration.json"),
                        ("inherited_sha256", "control/inherited-artifacts.json"),
                        ("external_sha256", "control/external-library-artifacts.json")):
        require(hydration_binding[key] == files.sha(member),
                "Staged hydration input identity chain differs: " + member)

    prerequisite_order, visiting = [], set()
    def visit_prerequisite(module):
        require(module not in visiting, "Cyclic admitted prerequisite order")
        if module in prerequisite_order:
            return
        visiting.add(module)
        for dependency in nodes[module]["project_imports"]:
            require(dependency not in OWNED, "Prerequisite depends on an owned proof")
            if dependency in EXTRA:
                visit_prerequisite(dependency)
        visiting.remove(module)
        prerequisite_order.append(module)
    for module in EXTRA:
        visit_prerequisite(module)
    require(admission["prerequisite_order"] == prerequisite_order
            and [row["module"] for row in prerequisites["records"]] == prerequisite_order,
            "Actual prerequisite receipts differ from the admitted topological order")
    individual_receipts = set()
    for row in prerequisites["records"]:
        member = "control/prerequisite-receipts/" + row["module"] + ".json"
        require(read(member) == row, "Individual prerequisite receipt differs from aggregate")
        individual_receipts.add(member)
    require({name for name in files if name.startswith("control/prerequisite-receipts/")} == individual_receipts,
            "Unexpected prerequisite receipt scope")

    prerequisite_cache = reconcile_prerequisite_reuse(files, graph, prerequisites, prerequisite_order)

    prerequisite_batches = reconcile_prerequisite_batches(files, prerequisite_order, environment)

    stages = ["admit", "hydrate", *["prerequisite-" + str(i) for i in range(1, 85)],
              *["prerequisite-batch-" + str(i) for i in range(1, 85, 12)], "strict"]
    stage_members = {"control/staged-" + kind + "/" + stage + ".json"
                     for kind in ("starts", "finishes") for stage in stages}
    require({name for name in files if name.startswith(("control/staged-starts/", "control/staged-finishes/"))}
            == stage_members, "Incomplete or unexpected recorded stage sequence")
    for stage in stages:
        started = read("control/staged-starts/" + stage + ".json")
        finished = read("control/staged-finishes/" + stage + ".json")
        require(started["stage"] == stage and started["acceptance"] == "observation-only"
                and isinstance(started["started_unix"], (int, float))
                and math.isfinite(started["started_unix"])
                and finished["stage"] == stage and finished["exit_code"] == 0
                and finished["acceptance"] == "recorded-stage-result-only"
                and isinstance(finished["elapsed_seconds"], (int, float))
                and math.isfinite(finished["elapsed_seconds"]) and finished["elapsed_seconds"] >= 0,
                "Required staged invocation did not finish successfully: " + stage)
        for resource in (started["resources"], finished["resources"]):
            require(resource["lean_jobs"] == 1 and resource["lean_memory_mib"] == 10000,
                    "Stage resource declaration differs from exact compiler recipe")
    swap = read("control/runner-resources.json")
    require(isinstance(swap["available_bytes"], int) and swap["available_bytes"] >= 0
            and swap["reserved_for_build_gib"] == 6
            and swap["swap_gib"] == min(4, max(0, swap["available_bytes"] // 1024**3 - 6))
            and isinstance(swap["meminfo_before"], str),
            "Bounded disposable swap resource observation differs from frozen workflow")

    for module, row in nodes.items():
        for input_path, input_sha in row["source_inputs"].items():
            path = PurePosixPath(input_path)
            require(path.is_absolute() and path.as_posix() == input_path and ".." not in path.parts,
                    "Noncanonical compiler source input path")
            if path.is_relative_to(proof_repo):
                relative = path.relative_to(proof_repo)
                if relative.parts[0] == "JainFirst" or relative.as_posix() == "JainFirst.lean":
                    require(relative.as_posix() in git
                            and input_sha == git[relative.as_posix()]["sha256"],
                            "Direct project source input differs from pinned Git bytes")
                elif relative.parts[:2] == (".lake", "packages"):
                    require(len(relative.parts) >= 4 and relative.parts[2] in locked_names,
                            "Direct package source input is outside the pinned package names")
            elif path.is_relative_to(runtime_root):
                require(input_sha == runtime_digest(path.relative_to(runtime_root).as_posix()),
                        "Direct stock source input differs from authenticated runtime bytes")
        for dependency in row["project_imports"]:
            require(row["source_inputs"].get(str(proof_repo / source_path(dependency)))
                    == git[source_path(dependency)]["sha256"],
                    "Direct project source input inventory is incomplete")

    inherited = read("run/strict-inherited.json")
    require(inherited["owned_roots"] == OWNED and inherited["inputs_stable"] is True, "Borrowed fresh inputs unstable")
    expected_outputs = set()
    output_map = {}
    for rows, fresh in ((prerequisites["records"], False), (strict, True)):
        for row in rows:
            m = row["module"]
            stem = (run_path / "strict" if fresh else proof_repo / ".lake/build/lib/lean") / m.replace(".", "/")
            full_outputs = {str(stem) + s for s in PARTS}
            recorded_outputs = {str(run_path / p): h for p, h in row["outputs_sha256"].items()} if fresh else row["outputs_sha256"]
            recipe = [str(compiler), "-DwarningAsError=true", "-j1", "-M10000", "-o", str(stem) + ".olean",
                      "-i", str(stem) + ".ilean", str(proof_repo / source_path(m))]
            require(row["status"] == "passed" and row["exit_code"] == 0 and row["inputs_stable"] is True
                    and row["source_sha256"] == nodes[m]["source_sha256"]
                    and row["compiler_sha256"] == COMPILER and set(recorded_outputs) == full_outputs
                    and row["command"] == [str(gate), *recipe[1:]], "Strict recipe/source/facet binding differs: " + m)
            if fresh:
                require(row["compiler_command"] == recipe, "Actual fresh compiler differs")
            log = ("run/logs/" if fresh else "control/prerequisite-logs/") + m + ".log"
            require(files.sha(log) == row["log_sha256"], "Compiler log binding differs")
            for suffix in PARTS:
                name = ("run/strict/" if fresh else "prerequisites/") + m.replace(".", "/") + suffix
                require(files.sha(name) == recorded_outputs[str(stem) + suffix], "Exact compiled facet bytes differ")
                expected_outputs.add(name)
                output_map[str(stem) + suffix] = recorded_outputs[str(stem) + suffix]
    require({p for p in files if p.startswith(("run/strict/", "prerequisites/"))} == expected_outputs,
            "Unexpected borrowed bodies or missing private output facets")

    inherited_artifacts = read("control/inherited-artifacts.json")
    require(set(inherited_artifacts) == baseline, "Inherited project inventory differs")
    known = dict(output_map)
    for m, artifacts in inherited_artifacts.items():
        stem = proof_repo / ".lake/build/lib/lean" / m.replace(".", "/")
        require(set(artifacts) == {str(stem) + s for s in PARTS}, "Inherited six-facet scope differs")
        known.update(artifacts)
    del inherited_artifacts, artifacts
    packages = read("control/external-library-artifacts.json")
    for relative, row in packages.items():
        path = PurePosixPath(relative)
        require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == relative
                and len(path.parts) >= 7 and path.parts[:2] == (".lake", "packages")
                and path.parts[2] in locked_names and path.parts[3:6] == (".lake", "build", "lib"),
                "External library path escapes the pinned package library directories")
        known[str(proof_repo / path)] = row["sha256"]
    external_library_entries = len(packages)
    del packages
    for relative, row in entries.items():
        if row["kind"] == "file":
            known[str(runtime_root / relative)] = row["sha256"]
    borrowed = inherited["borrowed"]
    metadata_facets = {".trace", *[suffix + ".hash" for suffix in PARTS]}
    metadata_borrowed = {}
    for destination, row in borrowed.items():
        absolute = PurePosixPath(destination)
        require(absolute.is_absolute() and absolute.as_posix() == destination and ".." not in absolute.parts,
                "Noncanonical borrowed destination")
        relative = absolute.relative_to(run_path / "strict")
        owner = ".".join((*relative.parts[:-1], relative.name.split(".", 1)[0]))
        require(owner not in OWNED, "Owned root artifact was borrowed")
        require(row["source"] == str(proof_repo / ".lake/build/lib/lean" / relative),
                "Borrowed source and destination namespace mapping differs")
        if row["source"] in known:
            require(known[row["source"]] == row["sha256"], "Borrowed original artifact digest differs")
        facet = relative.name[len(relative.name.split(".", 1)[0]):]
        if row["source"] in known:
            known[destination] = row["sha256"]
        elif owner in nodes and facet in metadata_facets:
            # Explicit native metadata only; never invent a semantic proof-facet
            # identity from the borrowed receipt itself.
            known[row["source"]] = row["sha256"]
            known[destination] = row["sha256"]
            metadata_borrowed[destination] = row
        elif owner in nodes and facet in PARTS:
            raise ValueError("Borrowed semantic facet lacks independent qualified identity")
    del inherited, borrowed
    unresolved = []
    fresh_modules = {r["module"] for r in strict}
    for row in prerequisites["records"] + strict:
        imports = row["imports_sha256"]
        require(bool(imports), "Compiler receipt has an empty dependency artifact map")
        project_namespace = run_path / "strict" if row["module"] in fresh_modules else proof_repo / ".lake/build/lib/lean"
        for dependency in nodes[row["module"]]["project_imports"]:
            for suffix in PARTS:
                required_path = str(project_namespace / (dependency.replace(".", "/") + suffix))
                require(required_path in imports and required_path in known
                        and imports[required_path] == known[required_path],
                        "Complete direct project dependency facets are missing")
        overlay = proof_repo / ".lean-ci/toolchains" / ABI
        runtime_direct = {"Init"} | {
            m for m in git[source_path(row["module"])]["literal_imports"]
            if m.split(".")[0] in {"Init", "Lean", "Std", "Lake"}}
        for dependency in runtime_direct:
            stem = PurePosixPath("lib/lean") / dependency.replace(".", "/")
            companions = [name for name in entries if PurePosixPath(name).parent == stem.parent
                          and PurePosixPath(name).name.startswith(stem.name + ".")]
            require(str(stem) + ".olean" in companions, "Authenticated direct runtime module is absent")
            for relative in companions:
                runtime_path = str(runtime_root / relative)
                overlay_path = str(overlay / relative)
                present = [p for p in (runtime_path, overlay_path) if p in imports]
                expected_runtime_sha = runtime_digest(relative)
                known[runtime_path] = expected_runtime_sha
                require(present and all(imports[p] == expected_runtime_sha for p in present),
                        "Direct runtime module or authenticated companion is missing from compiler imports")
        for dependency in nodes[row["module"]]["package_imports"]:
            candidates = []
            for input_path in nodes[row["module"]]["source_inputs"]:
                source = PurePosixPath(input_path)
                package_base = proof_repo / ".lake/packages"
                if source.is_relative_to(package_base):
                    relative = source.relative_to(package_base)
                    require(len(relative.parts) >= 2 and relative.parts[0] in locked_names,
                            "Direct package module uses an unpinned package name")
                    if PurePosixPath(*relative.parts[1:]).as_posix() == dependency.replace(".", "/") + ".lean":
                        candidates.append(package_base / relative.parts[0] / ".lake/build/lib/lean" / dependency.replace(".", "/"))
            require(len(candidates) == 1, "Direct package source identity is missing or ambiguous")
            for suffix in PARTS:
                required_path = str(candidates[0]) + suffix
                require(required_path in imports and required_path in known
                        and imports[required_path] == known[required_path],
                        "Complete direct package dependency facets are missing")
        for path, expected in imports.items():
            canonical = PurePosixPath(path)
            require(canonical.is_absolute() and canonical.as_posix() == path and ".." not in canonical.parts,
                    "Noncanonical compiler import artifact path")
            for project_root in (proof_repo / ".lake/build/lib/lean", run_path / "strict"):
                if PurePosixPath(path).is_relative_to(project_root):
                    relative = PurePosixPath(path).relative_to(project_root)
                    owner = ".".join((*relative.parts[:-1], relative.name.split(".", 1)[0]))
                    require(owner in nodes, "Imported project artifact lies outside the qualified source graph")
            candidates = [path]
            # The common toolchain overlay points back to the authenticated runtime.
            overlay = proof_repo / ".lean-ci/toolchains" / ABI
            if PurePosixPath(path).is_relative_to(overlay):
                candidates.append(str(runtime_root / PurePosixPath(path).relative_to(overlay)))
            matches = [known[p] for p in candidates if p in known]
            if not matches:
                unresolved.append({"module": row["module"], "path": path, "sha256": expected})
            else:
                require(all(h == expected for h in matches), "Imported artifact digest conflicts with authority map")
    require(not unresolved, "Unresolved compiler import artifact identities: " + json.dumps(unresolved[:8]))

    runtime_entries = len(entries)
    project_source_graph_modules = len(nodes)
    inherited_project_modules = len(baseline)
    del known, runtime, entries, graph, nodes, baseline, strict_result, strict, prerequisites, first, rows, row, imports, output_map

    ledger, ledger_path = finite_ledger(files, args.ledger_reader, args.criteria)
    audit = ledger["summary"]
    required_heads = {row["name"]: {"module": row["module"], "kind": row["kind"]}
                      for row in ledger["declarations"] if row["required_public"]}

    member_index = {
        "schema": "ea06-lossless-streamed-member-index/v1",
        "archive_sha256": archive_sha, "manifest_sha256": files.sha("manifest.json"),
        "members": files.records,
        "finite_ledger_report": ledger_path.name,
        "finite_ledger_report_sha256": file_digest(ledger_path),
        "compressed_local_bytes": files.compressed_bytes,
        "scope": "Every authenticated raw member and every actual Audit declaration retained losslessly",
        "acceptance": "raw-byte-index-only"}
    index_path = files.root / "index.json"
    index_path.write_text(json.dumps(member_index, indent=2, sort_keys=True) + "\n")
    report = {
        "schema": "jain-disc-raw-ea06-independent-packet-reconciliation/v1",
        "streamed_member_index_sha256": file_digest(index_path),
        "finite_actual_declarations": len(ledger["declarations"]),
        "finite_ledger_report_sha256": file_digest(ledger_path),
        "finite_ledger_reader_sha256": LEDGER_READER_SHA256,
        "finite_ledger_criteria_sha256": CRITERIA_SHA256,
        "exact_contract_certificate_rows": ledger["contracts"],
        "transport_limits": {"raw_excluding_manifest": MAX_RAW_BYTES,
                             "manifest": MAX_MANIFEST_BYTES,
                             "compressed_archive": MAX_ARCHIVE_BYTES,
                             "outer_zip": MAX_OUTER_BYTES},
        "finite_source_bound_audit_ledger_checked": True,
        "disposition": "Compiler and provenance reconciliation only; independent semantic review remains required and no mathematical acceptance is granted",
        "external_authority_sha256": digest(authority_bytes),
        "external_authority_assumption": "Live run/artifact API snapshots separately acquired through authenticated GitHub connector",
        "outer_zip_sha256": outer_sha,
        "github_artifact_id": live_artifact["id"],
        "github_run_conclusion": live_run["conclusion"],
        "archive_sha256": archive_sha,
        "archive_bytes": args.archive.stat().st_size,
        "manifest_sha256": files.sha("manifest.json"),
        "member_count": len(files),
        "uncompressed_member_bytes": total,
        "proof_commit": PROOF,
        "controller_commit": CONTROLLER,
        "controller_files": ALL_CONTROLLER_HASHES,
        "staged_final_checkpoint": checkpoint,
        "complete_stages": stages,
        "source_query_observations": source_query_observations,
        "source_query_text_hashes_are_observations_only": True,
        "staged_admission_sha256": files.sha("control/staged-binding.json"),
        "native_retry_scope_sha256": files.sha("control/native-retry-scope.json"),
        "observed_prior_native_failure": retry_failure,
        "staged_hydration_binding_sha256": files.sha("control/staged-hydration-binding.json"),
        "hosted_run": RUN,
        "attempt": ATTEMPT,
        "runtime_entries": runtime_entries,
        "project_source_graph_modules": project_source_graph_modules,
        "inherited_project_modules": inherited_project_modules,
        "external_library_entries": external_library_entries,
        "eighty_four_prerequisites_passed": True,
        "prerequisite_cache_reconciliation": prerequisite_cache,
        "prerequisite_batch_reconciliation": prerequisite_batches,
        "ten_owned_fresh_roots_passed": True,
        "exact_output_facets": len(expected_outputs),
        "all_compiler_import_artifacts_reconciled": True,
        "complete_direct_project_package_and_stock_runtime_companions_checked": True,
        "borrowed_metadata_companions": metadata_borrowed,
        "exact_pinned_audit_required_heads": required_heads,
        "audit_summary": audit,
        "pinned_git_sources": git,
        "review_script_sha256": immutable_inputs[str(Path(__file__).resolve())],
        "immutable_input_files_sha256": immutable_inputs,
        "acceptance": "none; independent original-contract and final integration reviews remain required"}
    require(all(file_digest(Path(path)) == expected for path, expected in immutable_inputs.items()),
            "Acquisition, packet, criteria or verifier inputs changed during reconciliation")
    report["input_boundary_stable"] = True
    args.output.parent.mkdir(parents=True, exist_ok=True)
    require(not args.output.exists(), "Use a new immutable report destination")
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: report[key] for key in ("schema", "proof_commit", "hosted_run",
        "attempt", "member_count", "inherited_project_modules", "project_source_graph_modules",
        "eighty_four_prerequisites_passed", "ten_owned_fresh_roots_passed", "finite_actual_declarations",
        "audit_summary", "input_boundary_stable", "acceptance")}, indent=2))


if __name__ == "__main__":
    main()
