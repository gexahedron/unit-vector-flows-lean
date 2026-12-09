#!/usr/bin/env python3
"""Independent, read-only verifier of the original hosted residual artifact.

This program reads the provider ZIP directly. It neither edits nor translates
its evidence. A zero exit status establishes the listed mechanical checks;
the actual full types/bodies still need independent mathematical review.

Provider JSON must have been obtained independently through authenticated
GitHub API access. Supplying self-authored metadata does not authenticate it.
Missing provider run/jobs metadata is an error, even for an otherwise valid
packet. Diagnostic packets may be inspected and will return a nonzero status.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REPOSITORY_ID = 1477884363
ACTION = "continuation-maps--breaking-preglue-error"
PREFIX = "JainFirst.Unconditional.ContinuationPreglueResidual."
NAMES = ("Window", "Frame", "Norm", "Core", "Compact", "Moving", "EndJets",
         "CoordinateJets", "Paper", "Main", "Consumer")
OWNERS = {PREFIX + name for name in NAMES}
AUDIT = PREFIX + "Audit"
OWNED = OWNERS | {AUDIT}
PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
EXTRA_PARTS = tuple(part + ".hash" for part in PARTS) + (".trace",)
STD3 = {"propext", "Classical.choice", "Quot.sound"}
MANIFEST_PATH = "ci/lean/contributions/continuation-preglue-residual-20261209-39a2.json"
ORIGINAL_PATH = "blueprint/evidence/continuation-preglue-residual-39a2/original-action.json"
MANUSCRIPT_PATH = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
ORIGINAL_SHA = "dcf3a1cbffa2da455e3dedb27dbfa8b2520b8cc146851fc048fc277aa13b6c93"
BASELINE = "804bd3bfcb4e96560a10115512de775ca4e94565"
AUDIT_SHA = "cf741344e3c1553ce7ba6b2d710c9d8a22548d868cd6cfc2e35de3964f88e61b"
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
COMMON = {
    "tools/lean/ci.py": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
}
HELPER = "tools/lean/continuation_residual_cache_39a2.py"
CONTROLLER = "tools/lean/continuation_residual_verify_39a2.py"
WORKFLOW = ".github/workflows/continuation-residual-verify-39a2.yml"
HELPER_SHA = "223c873c82978c5f4877b138aefe671a65dc428a51ee3c4448275fd7d87ad416"
# Only the explicitly selected proof pin may differ from the independently
# inspected controller/workflow. All executable gates are otherwise pinned.
NORMALIZED = {
    CONTROLLER: "3ff17d39ed44f8f80a2d96f0f49f280bbfad86cbbeeb6ccf912cd17050d75a99",
    WORKFLOW: "65b78d9d29535917238b00bf52cb53a5f4b4273fb2416c86b045b19cb332e3ef",
}
INHERITED_ROOTS = [
    "JainFirst.Unconditional.ContinuationBreakingFrames.Paper",
    "JainFirst.Unconditional.ContinuationBreakingPreglue.Paper",
    "JainFirst.Unconditional.ContinuationChordEnds.Families",
    "JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactSelected",
    "JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedEndJets",
    "JainFirst.Unconditional.ContinuationActualIndex.ActualCompactFirstJetComposition",
    "JainFirst.Analysis.CompactRangeSuperposition",
]
DONOR = "8dff0128950400292d98f16e584be93e058ac31e"
DONOR_RUN = 48169698680
DONOR_ARTIFACT = 16223281123
DONOR_DIGEST = "sha256:c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f"

# Explicit independent inventory, rather than a count inferred from the log.
HEADS = {
    "Window": ("residualWindow:d measurableSet_residualWindow measure_residualWindow "
               "mem_residualWindow_iff norm_le_of_residualWindow weighted_window_decay "
               "norm_weighted_residual_le residual_rate_pos"),
    "Frame": "readout_vertical_tube_frame exists_uniform_tube_centre_frame_bound",
    "Norm": ("readout_vertical_centre_frame section_zero_norm_le "
             "exists_uniform_centre_frame_bound exists_restoredResidual_bound_of_ambient"),
    "Core": ("ambientChordTube:d contDiffOn_ambientChordTube "
             "ambient_residual_eq_chart_derivatives exists_ambient_residual_chart_bound"),
    "Compact": ("cutoffCoordinate:d eventually_cutoffCoordinate_C1 "
                "coordinate_differentiableAt_of_physical_germ negativeCoordinate:d "
                "negative_coordinate_germ exists_negative_ambient_residual_exp "
                "positiveCoordinate:d positive_coordinate_germ exists_positive_ambient_residual_exp"),
    "Moving": "negative_retained_residual_exp positive_retained_residual_exp",
    "EndJets": ("EndpointRateSupplier:d endJetsAt_mono_rate negative_matchedEndJets "
                "positive_matchedEndJets BreakingRateSuppliers:d"),
    "CoordinateJets": ("ambient_relativeFirstJet_of_endJets "
                       "exists_smooth_originalCoordinateReadout coordinate_endJets"),
    "Paper": ("ordinary_endpointRateSupplier physical_endpointRateSupplier "
              "final_endpointRateSupplier selectedCompact_endpointRateSupplier "
              "retainedProfile_endpointRateSupplier selectedMoving_rateSuppliers "
              "PaperRateSuppliers:d paperRateSuppliers"),
    "Main": ("ResidualDecay:d negative_residual_of_original_weight "
             "positive_residual_of_original_weight CompactResidualBounds:d compactResidualBounds "
             "MovingResidualBounds:d movingResidualBounds PaperResidualBounds:d "
             "paperResidualBounds retainedPaperResidualBounds"),
    "Consumer": "CentreEstimate:d ResidualDecay.centreEstimate ResidualDecay.mono",
}
REQUIRED = {
    PREFIX + token.removesuffix(":d"):
        (PREFIX + owner, "definition" if token.endswith(":d") else "theorem")
    for owner, tokens in HEADS.items() for token in tokens.split()
}
CONTRACTS = {PREFIX + name for name in ("ResidualDecay", "CompactResidualBounds",
            "MovingResidualBounds", "PaperResidualBounds", "CentreEstimate")}


def sha(body: bytes) -> str:
    return hashlib.sha256(body).hexdigest()


def file_sha(path: Path) -> str:
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(body):
    def reject_constant(value):
        raise ValueError("Non-JSON numeric constant: " + value)
    return json.loads(body, object_pairs_hook=unique_object, parse_constant=reject_constant)


def safe(name):
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or str(path) != name or "\\" in name:
        raise ValueError("Unsafe archive path: " + name)
    return name


class GitBodies:
    """Read exact committed blobs, without checking out or mutating anything."""
    def __init__(self, repo):
        self.proc = subprocess.Popen(["git", "cat-file", "--batch"], cwd=repo,
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def get(self, commit, path):
        safe(path)
        self.proc.stdin.write((commit + ":" + path + "\n").encode())
        self.proc.stdin.flush()
        header = self.proc.stdout.readline().decode().strip().split()
        if len(header) != 3 or header[1] != "blob":
            raise ValueError("Missing committed blob: " + commit + ":" + path)
        body = self.proc.stdout.read(int(header[2]))
        if self.proc.stdout.read(1) != b"\n":
            raise ValueError("Malformed git object response")
        return body

    def close(self):
        self.proc.stdin.close()
        self.proc.stdout.close()
        self.proc.wait()


class Review:
    def __init__(self, args):
        self.args = args
        self.errors = []
        self.facts = {}
        self.files = {}
        self.git = GitBodies(args.repo)
        self.controller_git = GitBodies(args.controller_repo or args.repo)

    def check(self, condition, message):
        if not condition:
            self.errors.append(message)
        return condition

    def read(self, name):
        if name not in self.files:
            raise ValueError("Required original evidence member absent: " + name)
        return decode(self.files[name])

    def stage(self, name, function):
        before = len(self.errors)
        try:
            function()
        except (ValueError, KeyError, TypeError, OSError, StopIteration, IndexError,
                AttributeError, tarfile.TarError, zipfile.BadZipFile) as error:
            self.errors.append(name + ": " + str(error))
        self.facts[name] = "passed" if len(self.errors) == before else "failed"

    def transport(self):
        a = self.args
        metadata = decode(a.provider_artifacts.read_bytes())
        candidates = metadata.get("artifacts", [metadata])
        candidates = [row for row in candidates if row.get("id") == a.artifact_id]
        if len(candidates) != 1:
            raise ValueError("Provider metadata does not identify exactly one requested artifact")
        artifact = candidates[0]
        expected_digest = artifact["digest"]
        if expected_digest != "sha256:" + file_sha(a.archive):
            raise ValueError("Provider outer ZIP digest mismatch")
        self.check(artifact["size_in_bytes"] == a.archive.stat().st_size, "Provider ZIP size mismatch")
        self.check(artifact["name"] == f"continuation-residual-raw-39a2-{a.attempt}", "Wrong artifact name")
        self.check(artifact.get("expired") is False, "Provider artifact was expired at retrieval")
        provider_run = artifact["workflow_run"]
        for key, expected in {"id": a.run_id, "head_sha": a.controller,
                "repository_id": REPOSITORY_ID, "head_repository_id": REPOSITORY_ID,
                "head_branch": "codex/continuation-residual-verify-20261209-39a2"}.items():
            self.check(provider_run.get(key) == expected, "Provider artifact binding: " + key)
        self.check(artifact["url"] == f"https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{a.artifact_id}",
                   "Provider artifact repository URL mismatch")
        outer = {}
        with zipfile.ZipFile(a.archive) as archive:
            if sum(item.file_size for item in archive.infolist()) > 512 * 1024**2:
                raise ValueError("Outer evidence exceeds bounded transport")
            for item in archive.infolist():
                if item.is_dir():
                    continue
                name = safe(item.filename)
                if name in outer or stat.S_ISLNK(item.external_attr >> 16):
                    raise ValueError("Duplicate or linked outer artifact member")
                outer[name] = archive.read(item)
        manifest = decode(outer["packet/manifest.json"])
        inner = outer["packet/evidence.tar.gz"]
        if sha(inner) != outer["packet/evidence.sha256"].decode().split()[0]:
            raise ValueError("Inner evidence archive digest mismatch")
        inventory = manifest["files"]
        with tarfile.open(fileobj=io.BytesIO(inner), mode="r:gz") as archive:
            members = archive.getmembers()
            if sum(member.size for member in members) > 385 * 1024**2:
                raise ValueError("Inner evidence exceeds bounded transport")
            for member in members:
                name = safe(member.name)
                if not member.isreg() or name in self.files:
                    raise ValueError("Duplicate or nonregular inner evidence member")
                body = archive.extractfile(member).read()
                if name == "manifest.json":
                    if body != outer["packet/manifest.json"]:
                        raise ValueError("Inner/outer manifest bytes differ")
                elif name not in inventory or inventory[name] != {"bytes": len(body), "sha256": sha(body)}:
                    raise ValueError("Inventory/body mismatch: " + name)
                self.files[name] = body
        if set(self.files) != set(inventory) | {"manifest.json"}:
            raise ValueError("Missing original archive member")
        for name, body in outer.items():
            if not name.startswith("packet/"):
                self.check(self.files.get("control/" + name) == body,
                           "Outer/inner control bytes differ: " + name)
        self.check(manifest["uncompressed_bytes"] == sum(row["bytes"] for row in inventory.values()),
                   "Manifest byte count mismatch")
        self.check(manifest["schema"] == "continuation-residual-scoped-raw-evidence-39a2/v1", "Wrong evidence schema")
        self.check(manifest["action"] == ACTION and manifest["proof_commit"] == a.proof
                   and manifest["controller_commit"] == a.controller, "Wrong artifact action or commits")
        self.check(manifest["owned_roots"] == sorted(OWNED) and manifest["audit_roots"] == [AUDIT], "Wrong owned roots")
        for key, expected in {"borrowed_dependency_files_included": False,
                "strict_results_present": True, "borrowed_inventory_present": True}.items():
            self.check(manifest.get(key) is expected, "Missing evidence boundary: " + key)
        for name in self.files:
            if name.startswith("run/strict/"):
                rel = name.removeprefix("run/strict/")
                self.check(any(rel == m.replace(".", "/") + ext for m in OWNED for ext in PARTS),
                           "Unexpected/borrowed compiled body in packet: " + name)
        if a.evidence_root:
            disk = {p.relative_to(a.evidence_root).as_posix(): p for p in a.evidence_root.rglob("*") if p.is_file()}
            self.check(set(disk) == set(self.files), "Extracted evidence inventory differs from original ZIP")
            for name in set(disk) & set(self.files):
                self.check(not disk[name].is_symlink() and file_sha(disk[name]) == sha(self.files[name]),
                           "Extracted evidence changed: " + name)
        self.facts.update(outer_sha256=expected_digest, inner_sha256=sha(inner),
                          original_files=len(inventory), artifact_id=a.artifact_id)

    def provider(self):
        a = self.args
        if not a.provider_run or not a.provider_jobs:
            raise ValueError("Independently retrieved provider run and jobs JSON are required")
        run = decode(a.provider_run.read_bytes())
        for key, expected in {"id": a.run_id, "run_attempt": a.attempt, "head_sha": a.controller,
                "path": WORKFLOW, "event": "push", "status": "completed", "conclusion": "success",
                "head_branch": "codex/continuation-residual-verify-20261209-39a2"}.items():
            self.check(run.get(key) == expected, "Provider run: " + key)
        self.check(run["repository"]["full_name"] == REPOSITORY and
                   run["head_repository"]["full_name"] == REPOSITORY, "Provider run repository mismatch")
        jobs = decode(a.provider_jobs.read_bytes())
        jobs = jobs if isinstance(jobs, list) else jobs.get("jobs", [])
        strict = [job for job in jobs if job.get("name") == "strict"]
        self.check(len(strict) == 1, "Expected one strict provider job")
        if len(strict) == 1:
            job = strict[0]
            self.check(job.get("run_id") == a.run_id and job.get("run_attempt") == a.attempt
                       and job.get("head_sha") == a.controller and job.get("status") == "completed"
                       and job.get("conclusion") == "success", "Provider strict job failed or differs")
            expected_steps = {
                "Verify and restore exact successful main checkpoint",
                "Restore locked package sources and official mathlib cache",
                "Require complete native cache and run unchanged common owned checks",
                "Package exact raw owned evidence on success or failure",
                "Upload complete scoped raw evidence and control diagnostics",
            }
            steps = {step["name"]: step for step in job.get("steps", [])}
            self.check(expected_steps <= set(steps), "Provider job omits a required gate")
            for name in expected_steps & set(steps):
                self.check(steps[name].get("conclusion") == "success", "Provider step failed: " + name)
            self.facts["job_id"] = job.get("id")

    def source_bindings(self):
        a = self.args
        original = self.git.get(a.proof, ORIGINAL_PATH)
        self.check(sha(original) == ORIGINAL_SHA, "Verbatim original action changed")
        self.check(self.git.get(a.proof, MANUSCRIPT_PATH) == self.git.get(BASELINE, MANUSCRIPT_PATH),
                   "Original reviewed manuscript changed")
        expected_sources = {"source/" + m.replace(".", "/") + ".lean" for m in OWNED}
        expected_sources |= {"source/" + p for p in COMMON} | {"source/" + MANIFEST_PATH}
        self.check({p for p in self.files if p.startswith("source/")} == expected_sources,
                   "Original packet source-file scope differs")
        self.check({p for p in self.files if p.startswith("controller/")} ==
                   {"controller/" + p for p in (CONTROLLER, WORKFLOW, HELPER)},
                   "Original packet controller-file scope differs")
        for name, body in self.files.items():
            if name.startswith("source/"):
                path = name.removeprefix("source/")
                self.check(body == self.git.get(a.proof, path), "Proof source differs from exact git commit: " + path)
            elif name.startswith("controller/"):
                path = name.removeprefix("controller/")
                self.check(body == self.controller_git.get(a.controller, path), "Controller differs from exact git commit: " + path)
        for name, digest in COMMON.items():
            self.check(sha(self.files["source/" + name]) == digest, "Original common checker/configuration changed: " + name)
        self.check(sha(self.files["source/" + AUDIT.replace(".", "/") + ".lean"]) == AUDIT_SHA,
                   "Independently reviewed exhaustive audit source changed")
        self.check(sha(self.files["controller/" + HELPER]) == HELPER_SHA, "Native-cache qualification helper changed")
        for name, digest in NORMALIZED.items():
            body = self.files["controller/" + name]
            self.check(body.count(a.proof.encode()) == (1 if name == CONTROLLER else 2), "Controller proof pin count: " + name)
            self.check(sha(body.replace(a.proof.encode(), b"<PROOF>")) == digest,
                       "Reviewed executable controller gates changed: " + name)
        specification = self.read("source/" + MANIFEST_PATH)
        self.check(specification == {"action": ACTION, "roots": [PREFIX + name for name in NAMES], "audits": [AUDIT]},
                   "Contribution manifest does not describe the original twelve roots")
        self.facts["original_action_sha256"] = sha(original)
        self.facts["source_sha256"] = {m: sha(self.files["source/" + m.replace(".", "/") + ".lean"]) for m in sorted(OWNED)}

    def provenance(self):
        a = self.args
        runner = self.read("control/runner-provenance.json")
        cache = self.read("control/provenance.json")
        summary = self.read("run/summary.json")
        expected_identity = {
            "schema": "jain-lean-checkpoint-v1", "platform": "Linux", "architecture": "x86_64",
            "compiler_sha256": COMPILER_SHA,
            "compiler_version": "Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)",
            "lake_version": "Lake version 5.0.0-src+611c117 (Lean version 4.36.0)",
            "configuration": {k: v for k, v in COMMON.items() if not k.startswith("tools/")},
        }
        for row in (runner, cache):
            self.check(row["proof_commit"] == a.proof and row["controller_commit"] == a.controller,
                       "Provenance commit binding differs")
            self.check(row["common_helpers"] == COMMON, "Provenance common helpers differ")
            for key, value in {"GITHUB_SHA": a.controller, "GITHUB_WORKFLOW_SHA": a.controller,
                    "GITHUB_RUN_ID": str(a.run_id), "GITHUB_RUN_ATTEMPT": str(a.attempt),
                    "GITHUB_EVENT_NAME": "push"}.items():
                self.check(row["workflow"].get(key) == value, "Workflow provenance mismatch: " + key)
        self.check(runner["workflow"].get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong workflow repository")
        self.check(runner["action"] == ACTION and runner["owned_roots"] == sorted(OWNED)
                   and runner["audit_roots"] == [AUDIT], "Runner scope differs")
        self.check(runner["cold_project_compilation_permitted"] is False and runner["jobs"] == 1
                   and runner["memory_mib"] == 10000, "Execution gates/resources differ")
        self.check(runner["controller_files"] == {p: sha(self.files["controller/" + p]) for p in (CONTROLLER, WORKFLOW, HELPER)},
                   "Runner/controller file digest binding differs")
        self.check(cache["identity"] == expected_identity == summary["identity"], "Compiler/platform/config identity differs")
        self.check(cache["donor_commit"] == DONOR and cache["donor_run"] == DONOR_RUN
                   and cache["controller_sha256"] == HELPER_SHA, "Wrong donor cache provenance")
        donor = self.read("control/producer-run.json")
        self.check(donor["id"] == DONOR_RUN and donor["head_sha"] == DONOR and donor["run_attempt"] == 1
                   and donor["head_repository"]["full_name"] == REPOSITORY and donor["head_branch"] == "main"
                   and donor["path"] == ".github/workflows/lean-ci.yml" and donor["event"] == "push"
                   and donor["status"] == "completed" and donor["conclusion"] == "success", "Donor producer differs")
        donor_art = self.read("control/producer-artifact.json")
        self.check(donor_art["id"] == DONOR_ARTIFACT and donor_art["digest"] == DONOR_DIGEST
                   and donor_art["size_in_bytes"] == 3599096777 and donor_art["expired"] is False
                   and donor_art["workflow_run"]["id"] == DONOR_RUN
                   and donor_art["workflow_run"]["head_sha"] == DONOR, "Donor artifact binding differs")
        plan = self.read("run/plan.json")
        self.check(plan["schema"] == "jain-lean-checkpoint-v1" and plan["action"] == ACTION
                   and plan["source_commit"] == a.proof and plan["roots"] == sorted(OWNED)
                   and plan["audits"] == [AUDIT] and plan["whole_project"] is False,
                   "Fresh plan scope/source binding differs")
        self.check(plan["source_sha256"] == self.facts["source_sha256"], "Fresh plan source hashes differ")
        self.check(summary["plan"] == plan, "Summary plan differs from original plan")
        self.check(summary["status"] == "strict-roots-passed-review-required" and summary["exit_code"] == 0,
                   "Complete hosted strict run did not pass")
        self.check(summary["finished_unix"] >= summary["started_unix"] and summary["elapsed_seconds"] > 0,
                   "Invalid run timestamps")
        self.run = self.read("control/active-run.json")["run"]
        self.repo_prefix = self.run.split("/.lean-ci/", 1)[0]
        self.check(self.run == self.repo_prefix + "/.lean-ci/runs/continuation-residual-39a2-" + a.proof,
                   "Wrong fresh namespace")
        self.check(self.read("control/active-run.json")["proof_commit"] == a.proof, "Active run proof differs")
        self.identity = expected_identity

    def inherited(self):
        a = self.args
        graph = self.read("control/source-graph.json")
        modules = graph["modules"]
        self.check(graph["proof_commit"] == a.proof and graph["roots"] == INHERITED_ROOTS,
                   "Native source graph binding differs")
        self.check(bool(modules) and not any(m.startswith(PREFIX) for m in modules), "Owned or empty inherited source graph")
        self.check(set(INHERITED_ROOTS) <= set(modules), "An inherited qualification root is absent")
        reachable, pending = set(), list(INHERITED_ROOTS)
        while pending:
            module = pending.pop()
            if module in reachable:
                continue
            reachable.add(module)
            pending.extend(modules.get(module, {}).get("project_imports", []))
        self.check(reachable == set(modules), "Inherited graph differs from its declared-root dependency closure")
        lock = self.read("source/lake-manifest.json")
        self.check(graph["packages"] == [{"name": p["name"], "revision": p["rev"]} for p in lock["packages"]],
                   "Native graph packages differ from original lock")
        for module, row in modules.items():
            path = module.replace(".", "/") + ".lean"
            self.check(row["source"] == path, "Wrong inherited source path: " + module)
            body = self.git.get(a.proof, path)
            self.check(sha(body) == row["source_sha256"], "Inherited source differs from exact proof: " + module)
            self.check(body == self.git.get(BASELINE, path), "Previously reviewed inherited source changed: " + module)
            self.check(set(row["project_imports"]) <= set(modules), "Inherited project graph is not closed: " + module)
            observed = set()
            for source, digest in row["source_inputs"].items():
                self.check(re.fullmatch("[0-9a-f]{64}", digest) is not None, "Malformed source-input digest")
                project = source.removeprefix(self.repo_prefix + "/")
                if project.startswith("JainFirst/") or project == "JainFirst.lean":
                    name = project.removesuffix(".lean").replace("/", ".")
                    observed.add(name)
                    self.check(name in modules and modules[name]["source_sha256"] == digest,
                               "Native source import binding differs: " + source)
            self.check(observed == set(row["project_imports"]), "Native project source-import count differs: " + module)
        hydration = self.read("control/native-hydration.json")
        command = ["lake", "--no-build", "--rehash", "--no-ansi", "--wfail", "build"]
        command += ["+" + module + ":olean" for module in INHERITED_ROOTS]
        self.check(hydration["command"] == command and hydration["exit_code"] == 0
                   and hydration["project_compilation_permitted"] is False, "Native no-build/rehash gate failed or changed")
        coverage = self.read("control/inherited-coverage.json")
        self.check(coverage["qualified_modules"] == len(modules) and coverage["all_six_companions_present"] is True
                   and coverage["owned_modules_present"] is False
                   and coverage["qualification"] == "native source graph and Lake no-build rehash", "Inherited coverage mismatch")
        inherited = self.read("run/strict-inherited.json")
        self.check(inherited["owned_roots"] == sorted(OWNED) and inherited["inputs_stable"] is True,
                   "Borrowed namespace/source stability failed")
        by_module = defaultdict(set)
        borrowed = inherited["borrowed"]
        suffixes = sorted(PARTS + EXTRA_PARTS, key=len, reverse=True)
        for path, row in borrowed.items():
            relative = path.removeprefix(self.run + "/strict/")
            if relative == path:
                raise ValueError("Borrowed output outside the fresh namespace")
            ext = next(ext for ext in suffixes if relative.endswith(ext))
            module = relative[:-len(ext)].replace("/", ".")
            self.check(module in modules and module not in OWNED, "Unqualified or owned cached companion: " + path)
            self.check(row["source"] == self.repo_prefix + "/.lake/build/lib/lean/" + relative,
                       "Borrowed source namespace differs: " + path)
            self.check(re.fullmatch("[0-9a-f]{64}", row["sha256"]) is not None, "Malformed borrowed digest")
            by_module[module].add(ext)
        self.check(set(by_module) == set(modules), "Borrowed module set differs from native qualified graph")
        for module, parts in by_module.items():
            self.check(set(PARTS) <= parts, "Missing inherited companion: " + module)
        self.borrowed = borrowed
        self.facts.update(inherited_modules=len(modules), inherited_companions=len(borrowed))

    def fresh(self):
        results = self.read("run/strict-results.json")
        self.check(results["audits"] == [AUDIT], "Strict result audit roots differ")
        records = results["records"]
        self.check(Counter(row["module"] for row in records) == Counter(OWNED), "All twelve owned roots must occur exactly once")
        passed, outputs = set(), {}
        abi = sha(json.dumps(self.identity, sort_keys=True).encode())[:32]
        compiler = "/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
        gate = self.repo_prefix + "/.lean-ci/toolchains/" + abi + "/bin/lean"
        summary = self.read("run/summary.json")
        statuses = {}
        previous_end = summary["started_unix"]
        for row in records:
            module = row["module"]
            statuses[module] = row["status"]
            if not self.check(row["status"] == "passed", "Owned root did not pass fresh: " + module):
                continue
            path = module.replace(".", "/")
            self.check(row["exit_code"] == 0 and row["inputs_stable"] is True, "Fresh compiler/input failure: " + module)
            self.check(row["compiler_sha256"] == COMPILER_SHA, "Fresh compiler differs: " + module)
            self.check(row["source_sha256"] == self.facts["source_sha256"][module], "Fresh source hash differs: " + module)
            arguments = ["-DwarningAsError=true", "-j1", "-M10000", "-o", self.run + "/strict/" + path + ".olean",
                         "-i", self.run + "/strict/" + path + ".ilean", self.repo_prefix + "/" + path + ".lean"]
            self.check(row["compiler_command"] == [compiler] + arguments and row["command"] == [gate] + arguments,
                       "Fresh command weakens or changes common gates: " + module)
            self.check(row["started_unix"] >= previous_end and row["elapsed_seconds"] >= 0
                       and row["started_unix"] + row["elapsed_seconds"] <= summary["finished_unix"],
                       "Fresh command chronology differs: " + module)
            previous_end = row["started_unix"] + row["elapsed_seconds"]
            log = "run/logs/" + module + ".log"
            self.check(sha(self.files[log]) == row["log_sha256"], "Fresh raw log digest differs: " + module)
            expected = {"strict/" + path + ext for ext in PARTS}
            self.check(set(row["outputs_sha256"]) == expected, "Fresh six-companion output set differs: " + module)
            for name, digest in row["outputs_sha256"].items():
                self.check(sha(self.files["run/" + name]) == digest, "Fresh companion digest differs: " + name)
                outputs[self.run + "/" + name] = digest
            imports = row["imports_sha256"]
            self.check(bool(imports), "Missing fresh import receipt: " + module)
            body = self.files["source/" + path + ".lean"].decode()
            direct_project = set(re.findall(r"^(?:public\s+)?import\s+(?:all\s+)?"
                r"(JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*)\s*$", body, re.M))
            direct_owned = direct_project & OWNED
            self.check(direct_owned <= passed, "Owned import was not freshly checked first: " + module)
            for dependency in direct_owned:
                stem = self.run + "/strict/" + dependency.replace(".", "/")
                self.check(all(imports.get(stem + ext) == outputs.get(stem + ext) and stem + ext in outputs for ext in PARTS),
                           "Owned import does not use all fresh companions: " + module + " -> " + dependency)
            for dependency in direct_project - OWNED:
                stem = self.run + "/strict/" + dependency.replace(".", "/")
                self.check(all(stem + ext in self.borrowed and
                    imports.get(stem + ext) == self.borrowed[stem + ext]["sha256"] for ext in PARTS),
                    "Direct inherited import omits a qualified companion: " + module + " -> " + dependency)
            for name, digest in imports.items():
                self.check(re.fullmatch("[0-9a-f]{64}", digest) is not None, "Malformed imported-artifact digest")
                if "/JainFirst/" in name or name.endswith("/JainFirst.olean"):
                    if name in outputs:
                        self.check(outputs[name] == digest, "Fresh-owned import digest mismatch: " + name)
                    else:
                        self.check(name in self.borrowed and self.borrowed[name]["sha256"] == digest,
                                   "Unqualified, stale, or changed project import: " + name)
                else:
                    self.check(name.startswith("/home/runner/.elan/toolchains/leanprover--lean4---v4.36.0/lib/lean/")
                               or name.startswith(self.repo_prefix + "/.lake/packages/"), "Unexpected imported namespace: " + name)
            passed.add(module)
        self.check(passed == OWNED, "Complete fresh owned-root closure is absent")
        self.facts["owned_root_statuses"] = statuses
        self.facts["fresh_output_companions"] = len(outputs)

    def audit(self):
        log_path = "run/logs/" + AUDIT + ".log"
        if log_path not in self.files:
            raise ValueError("Complete raw Audit transcript is absent")
        rows = defaultdict(list)
        for line in self.files[log_path].decode().splitlines():
            match = re.search(r"CONTINUATION_PREGLUE_RESIDUAL_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (.+)$", line)
            if match:
                rows[match[1]].append(decode(match[2]))
        def keyed(kind, key):
            entries = rows[kind]
            result = {row[key]: row for row in entries}
            self.check(len(result) == len(entries), "Duplicate audit " + kind + " row")
            return result
        public = keyed("PUBLIC", "name")
        contracts = keyed("CONTRACT", "name")
        axioms = keyed("AXIOMS", "name")
        origins = keyed("ORIGIN", "module")
        self.check(len(REQUIRED) == 58 and set(public) == set(REQUIRED), "Audit required-public inventory differs from exact 58 heads")
        self.check(set(contracts) == CONTRACTS, "Audit must print all five contract definition bodies")
        self.check(set(origins) == OWNERS, "Audit must enumerate all eleven actual origins")
        self.check(len(rows["TOTAL"]) == 1, "Audit must have exactly one total row")
        if len(rows["TOTAL"]) != 1:
            raise ValueError("Missing unique final audit total")
        groups = defaultdict(list)
        union = set()
        for name, row in axioms.items():
            self.check(row["module"] in OWNERS, "Unexpected audit declaration origin: " + name)
            self.check(set(row["axioms"]) <= STD3 and len(row["axioms"]) == len(set(row["axioms"])),
                       "Non-Std3 recursive dependency: " + name)
            self.check(all(type(row[k]) is bool for k in ("private", "exported", "required_public")), "Audit declaration flags have wrong types")
            self.check(type(row["type_fingerprint"]) is int and row["required_public"] == (name in REQUIRED),
                       "Audit declaration/public cross-membership differs: " + name)
            groups[row["module"]].append(row)
            union.update(row["axioms"])
        for name, (module, kind) in REQUIRED.items():
            if name not in public or name not in axioms:
                self.check(False, "Required public head missing from complete origin inventory: " + name)
                continue
            row, ax = public[name], axioms[name]
            self.check(row["module"] == module and row["kind"] == kind and
                       ax["module"] == module and ax["kind"] == kind and ax["exported"] is True
                       and ax["private"] is False and ax["required_public"] is True,
                       "Required actual-origin/export/kind mismatch: " + name)
            self.check(row["type_fingerprint"] == ax["type_fingerprint"], "Full type/origin fingerprint mismatch: " + name)
            self.check(isinstance(row["type"], str) and len(row["type"]) > 0 and "⋯" not in row["type"],
                       "Missing or elided full public type: " + name)
        for name, row in contracts.items():
            self.check(name in REQUIRED and row["module"] == REQUIRED[name][0]
                       and type(row["body_fingerprint"]) is int and isinstance(row["body"], str)
                       and bool(row["body"]) and "⋯" not in row["body"], "Missing or elided contract body: " + name)
        def counts(entries, required):
            return {"declarations": len(entries), "private": sum(row["private"] for row in entries),
                "exported": sum(row["exported"] for row in entries), "required_public": len(required),
                "required_theorems": sum(kind == "theorem" for _, kind in required),
                "required_definitions": sum(kind == "definition" for _, kind in required),
                "required_inductives": sum(kind == "inductive" for _, kind in required)}
        for module in OWNERS:
            expected = counts(groups[module], [value for value in REQUIRED.values() if value[0] == module])
            self.check(bool(groups[module]), "Empty actual-origin audit: " + module)
            row = origins.get(module, {})
            self.check(all(row.get(k) == v for k, v in expected.items()), "Origin audit count mismatch: " + module)
            local_axioms = {axiom for declaration in groups[module] for axiom in declaration["axioms"]}
            self.check(set(row.get("distinct_axioms", [])) == local_axioms, "Origin recursive-axiom union mismatch: " + module)
        total = rows["TOTAL"][0]
        expected = counts(list(axioms.values()), list(REQUIRED.values()))
        self.check(total.get("modules") == 11 and all(total.get(k) == v for k, v in expected.items()), "Global audit count mismatch")
        self.check(set(total.get("allowed_axioms", [])) == STD3 and len(total.get("allowed_axioms", [])) == 3
                   and set(total.get("distinct_axioms", [])) == union
                   and len(total.get("distinct_axioms", [])) == len(union),
                   "Global Std3 union/allowlist mismatch")
        self.facts["audit_counts"] = expected | {"modules": 11, "contract_bodies": len(contracts), "distinct_axioms": sorted(union)}
        self.facts["full_type_sha256"] = {name: sha(row["type"].encode()) for name, row in sorted(public.items())}
        self.facts["contract_body_sha256"] = {name: sha(row["body"].encode()) for name, row in sorted(contracts.items())}

    def run_review(self):
        for name in ("transport", "provider", "source_bindings", "provenance", "inherited", "fresh", "audit"):
            self.stage(name, getattr(self, name))
        self.git.close()
        self.controller_git.close()
        return {"schema": "independent-original-residual-evidence-review-39a2/v1",
                "mechanical_checks_passed": not self.errors,
                "mathematical_acceptance": "requires separate independent review of full types, bodies, and original contract",
                "action": ACTION, "proof_commit": self.args.proof, "controller_commit": self.args.controller,
                "run_id": self.args.run_id, "attempt": self.args.attempt,
                "facts": self.facts, "errors": self.errors}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, required=True)
    parser.add_argument("--provider-artifacts", type=Path, required=True)
    parser.add_argument("--artifact-id", type=int, required=True)
    parser.add_argument("--provider-run", type=Path)
    parser.add_argument("--provider-jobs", type=Path)
    parser.add_argument("--proof", required=True)
    parser.add_argument("--controller", required=True)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--controller-repo", type=Path)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--attempt", type=int, default=1)
    parser.add_argument("--evidence-root", type=Path)
    parser.add_argument("--output", type=Path, help="Optional independent review JSON; never an evidence input path")
    args = parser.parse_args()
    for value in (args.proof, args.controller):
        if not re.fullmatch("[0-9a-f]{40}", value):
            parser.error("Proof and controller must be complete commit SHAs")
    result = Review(args).run_review()
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        # Refuse to overwrite any existing file or place a report in the
        # untouched extracted evidence tree.
        if args.evidence_root and args.output.resolve().is_relative_to(args.evidence_root.resolve()):
            parser.error("The report may not be written into original evidence")
        with args.output.open("x") as handle:
            handle.write(rendered)
    print(rendered, end="")
    return 0 if result["mechanical_checks_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
