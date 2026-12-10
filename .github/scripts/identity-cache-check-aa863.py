#!/usr/bin/env python3
"""Check exact PR205 sources only after their native dependency cache probes pass."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

SOURCE = "05a9f6cc5567cedc657d198e3fe5fbe8c3b1aaee"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/identity-cache-transport-20261210-aa863"
ABI = "46bc52e7df9951794fac271d46a5013a"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
CONTRIBUTION = "ci/lean/contributions/relative-identity-regularity-20261210-aa86.json"
CONTRIBUTION_BLOB = "52e84a51324e3c36036c8d381c3f5004c44e502e"
EXPECTED = {
    "action": "continuation-analysis--identity-face-regularity",
    "roots": [
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization",
        "JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout",
        "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection",
        "JainFirst.Unconditional.RelativeIdentityRegularity.SameTube"
    ],
    "audits": [
        "JainFirst.Unconditional.RelativeIdentityRegularity.Audit"
    ]
}
IMPORTS = {
    "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity": [
        "JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius",
        "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection",
        "JainFirst.Unconditional.RelativeIdentityRegularity.SameTube"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity": [
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer": [
        "JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection",
        "JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart",
        "JainFirst.Floer.V4.PairExistence.SpatialStripTube",
        "JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity",
        "JainFirst.NativeInterface.Sobolev",
        "JainFirst.NativeInterface.V2.StripSectionChartRelative",
        "JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm",
        "JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative",
        "JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents",
        "JainFirst.Pairwise.CobordismFixedBoundaryParameterizedStateReadout",
        "JainFirst.Pairwise.CobordismFixedBoundaryVerticalFrameBounds",
        "JainFirst.Unconditional.CrossBlock.Interface"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity": [
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures": [
        "JainFirst.Floer.V4.PairExistence.CompactFiberDerivative",
        "JainFirst.Native.BlockF2TraceBound",
        "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCoefficients"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients": [
        "JainFirst.Pairwise.NativeRelativeContinuationSectionMoving",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction": [
        "JainFirst.Floer.ContinuationCore",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative": [
        "JainFirst.Floer.ContinuationCore",
        "JainFirst.NativeInterface.V2.Strips",
        "JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain",
        "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization": [
        "JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization",
        "JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm",
        "JainFirst.Pairwise.CobordismFixedBoundaryActualChart",
        "JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame",
        "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity": [
        "JainFirst.Pairwise.NativeCylindricalAdmissibleFamily",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity": [
        "JainFirst.Pairwise.NativeRelativeContinuationSectionMoving",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge",
        "JainFirst.Unconditional.RelativeIdentityRegularity.SameTube"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge": [
        "JainFirst.Floer.V4.PairExistence.SpatialStripTube",
        "JainFirst.Pairwise.NativeRelativeContinuationSectionGaugeLocal",
        "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving": [
        "JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius": [
        "JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout": [
        "JainFirst.Floer.StripDomain",
        "JainFirst.Floer.V4.PairExistence.CompactFiberDerivative",
        "JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionData",
        "JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity": [
        "JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity": [
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection": [
        "JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.SameTube": [
        "JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative"
    ],
    "JainFirst.Unconditional.RelativeIdentityRegularity.Audit": [
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative",
        "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization",
        "JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius",
        "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout",
        "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity",
        "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection",
        "JainFirst.Unconditional.RelativeIdentityRegularity.SameTube",
        "Lean"
    ]
}
SOURCE_BLOBS = {
    "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedIdentity": "f6e00a6c4d2da6e372325e0bfc2f853bd520cb78",
    "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedMovingIdentity": "e78dcf09a34ad3721960c05f07a8e22fc14b7eff",
    "JainFirst.Unconditional.RelativeIdentityRegularity.CertifiedTransfer": "f693c701c0ba352d1a304f5199cc3a86d38e2941",
    "JainFirst.Unconditional.RelativeIdentityRegularity.ConstructedIdentity": "8d579cca5e87a9845fe1348d446d87a2f3843638",
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficientFeatures": "2b854f4c4288baa6740a262017a8aaa8401e7a3b",
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityCoefficients": "44f819193bdb88b6e6a582d115ebbcc43f9a4f2e",
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityConstruction": "15a456d2c7062c952d370dcddf53c4045f4bdc16",
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative": "683ec7cbc43e4a40611d1913e079c52e83ee4e31",
    "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNormalization": "0264d58525c9b87403e098f929da28ae83d539b1",
    "JainFirst.Unconditional.RelativeIdentityRegularity.LevelConstructedIdentity": "b9c743a13d1100cd8ca22317b623ee4c26a9d376",
    "JainFirst.Unconditional.RelativeIdentityRegularity.MovingIdentity": "f820e4a59c42a8045fbf1a9524fd11abb77e88d4",
    "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGauge": "e63b098109c50a0b435c490e0f8e88781a81a245",
    "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving": "064b517e1d31030f075a9d42f7ea686f5a68f85f",
    "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius": "1e872c1e9bf9adaf3a7f1f79518f17579048685f",
    "JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceReadout": "7b4995cfc1b4a6b1f8a617a78e8b45368df94961",
    "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedConstructedIdentity": "01039dcb5cae78d6d40afb7c426cdae882be5d5b",
    "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedIdentity": "3ee1bfa318aa4e2e1de6a27142d30b221675f6dd",
    "JainFirst.Unconditional.RelativeIdentityRegularity.RetainedSelection": "cfebff8d59e1fb780ef2239778db30c1a61b73ca",
    "JainFirst.Unconditional.RelativeIdentityRegularity.SameTube": "5e6b0e47dd3321a08edfb9c14aa76660ddba8b23",
    "JainFirst.Unconditional.RelativeIdentityRegularity.Audit": "a7eedfff52294fdb80153e7017c61a93f84c87b4"
}
IDENTITY = "JainFirst.Unconditional.RelativeIdentityRegularity.IdentityNative"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def logged(command, source, env, log, timeout):
    with log.open("xb") as stream:
        process = subprocess.Popen(command, cwd=source, env=env, stdout=stream, stderr=subprocess.STDOUT,
                                   start_new_session=True)
        try:
            return process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            import signal
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            raise


def main():
    workspace = Path(os.environ["GITHUB_WORKSPACE"])
    output = workspace / "identity-cache-aa863" / "proof-evidence"
    output.mkdir(exist_ok=False)
    report = {"schema": "identity-source-cache-guard-aa863/v1", "source_commit": SOURCE,
              "requested_roots": EXPECTED["roots"], "requested_audits": EXPECTED["audits"],
              "status": "preflight", "acceptance": "none", "probes": [], "started_unix": time.time()}
    try:
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
                os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Unexpected helper repository/branch")
        source = workspace / "source"
        require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip() == SOURCE,
                "Proof checkout does not match exact requested commit")
        spec_path = source / CONTRIBUTION
        require(subprocess.check_output(["git", "hash-object", str(spec_path)], cwd=source, text=True).strip()
                == CONTRIBUTION_BLOB and json.loads(spec_path.read_text()) == EXPECTED,
                "Reviewed contribution manifest differs")
        require(set(IMPORTS) == set(EXPECTED["roots"] + EXPECTED["audits"]) and
                len(EXPECTED["roots"]) == 19 and len(EXPECTED["audits"]) == 1, "Owned root inventory differs")
        source_hashes = {}
        for module, expected_blob in SOURCE_BLOBS.items():
            path = source.joinpath(*module.split(".")).with_suffix(".lean")
            require(subprocess.check_output(["git", "hash-object", str(path)], cwd=source, text=True).strip()
                    == expected_blob, "Owned source changed: " + module)
            declared = set(re.findall(r"(?m)^(?:public )?import (?:all )?([A-Za-z0-9_'.]+)\s*$",
                                      path.read_text()))
            require(declared == set(IMPORTS[module]), "Owned import boundary changed: " + module)
            require(all(name.startswith("JainFirst.") or name == "Lean" or
                        name == "TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family"
                        for name in declared),
                    "Unexpected external import requires an explicit cache guard")
            source_hashes[module] = sha(path)
        sys.path.insert(0, str(source / "tools/lean"))
        import ci
        current = ci.identity(source)
        require(current["compiler_sha256"] == COMPILER and ci.abi_key(current) == ABI,
                "Compiler/platform/configuration differs from authenticated baseline")
        report.update(identity=current, source_sha256=source_hashes,
                      source_git_blobs=SOURCE_BLOBS, action=EXPECTED["action"])
        cache = Path(os.environ["RUNNER_TEMP"]) / "identity-cache-aa863" / "cache"
        env = dict(os.environ, LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
                   LAKE_CACHE_DIR=str(cache / ABI))
        owned = set(IMPORTS)
        boundary = sorted({dependency for dependencies in IMPORTS.values() for dependency in dependencies
                           if dependency not in owned and dependency != "Lean"})

        def probe(label, modules):
            command = ["lake", "--no-ansi", "--wfail", "--no-build", "build",
                       *["+" + module + ":olean" for module in modules]]
            log = output / (label + ".log")
            code = logged(command, source, env, log, 1200)
            report["probes"].append({"name": label, "modules": modules, "command": command,
                                     "exit_code": code, "log_sha256": sha(log)})
            write(output / "guard.json", report)
            return code == 0

        complete = probe("complete-owned-import-boundary", boundary)
        if complete:
            mode = "full-contribution-fresh"
            modules = sorted(owned)
        elif probe("identity-native-import-boundary", IMPORTS[IDENTITY]):
            mode = "identity-native-incremental-feedback"
            modules = [IDENTITY]
        else:
            report.update(status="blocked-by-incomplete-dependency-cache", acceptance="none",
                          message="No source compilation started; both native no-build guards lacked dependencies.")
            return 0
        # The unchanged common driver is allowed to compile only this reviewed
        # owned scope, after native Lake has proved every non-owned import cached.
        state = output / "state"
        driver = [sys.executable, "tools/lean/local_ci.py", "--cache-dir", str(cache), "--state", str(state)]
        plan = driver + ["plan"]
        if complete:
            plan += ["--contribution", CONTRIBUTION]
        else:
            plan += ["--module", IDENTITY]
        code = logged(plan, source, env, output / "plan.log", 120)
        require(code == 0, "Common contribution planning failed")
        planned = json.loads((state / "plan.json").read_text())
        require(planned["roots"] == modules and planned["source_commit"] == SOURCE,
                "Common driver planned outside the cache-guarded scope")
        require(planned["audits"] == (EXPECTED["audits"] if complete else []),
                "Common driver audit scope changed")
        command = driver + ["build", "--plan", str(state / "plan.json"),
                            "--jobs", "1", "--memory-mib", "6000"]
        if complete:
            command.append("--fresh")
        report.update(status="compiling-cache-guarded-owned-scope", mode=mode,
                      compiled_roots=modules, build_command=command)
        write(output / "guard.json", report)
        code = logged(command, source, env, output / "common-driver.log", 1800)
        stable = all(sha(source.joinpath(*module.split(".")).with_suffix(".lean")) == digest
                     for module, digest in source_hashes.items())
        require(stable and ci.identity(source) == current, "Sources or compiler/configuration changed during check")
        report.update(exit_code=code, inputs_stable=stable,
                      status="compiler-passed" if code == 0 else "compiler-failed",
                      acceptance=("compiler-results-only-independent-audit-review-required" if complete
                                  else "incremental-identity-feedback-only-full-action-unchecked") if code == 0 else "none")
        return code
    except Exception as error:
        report.update(status="guard-or-check-error", error=str(error), acceptance="none")
        raise
    finally:
        report["finished_unix"] = time.time()
        write(output / "guard.json", report)
        print(json.dumps({key: report.get(key) for key in ("source_commit", "status", "mode", "acceptance")}),
              flush=True)


if __name__ == "__main__":
    sys.exit(main())
