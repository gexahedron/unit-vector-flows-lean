#!/usr/bin/env python3
"""Read-only acceptance gate for the aligned-disc packet (Python standard library).

Run after the scoped build and consumer check:
  python blueprint/evidence/disc-aligned-preglue/referee/check_receipts.py

Writes only JSON to stdout. Exit 0 means the stated gate passed; exit 2 means
PENDING, with missing/stale/invalid evidence listed. It never invokes a build,
changes a receipt, restores an archive, or upgrades inherited work to a fresh
compilation. The heavier dependency check starts only after all ten fresh
receipts pass. Package-cache provenance remains an explicit trust boundary.
"""

import argparse
import collections
import hashlib
import json
import pathlib
import re
import subprocess
import sys
import time


PREFIX = "JainFirst.Unconditional.DiscAlignedPreglue."
IMPLEMENTATIONS = tuple(PREFIX + x for x in (
    "Geometry", "Residual", "Class", "Index", "UniformIndex", "Selection",
    "NodeBounds", "UniformNodal"))
ROOTS = IMPLEMENTATIONS + (PREFIX + "Audit",)
CONSUMER = "DiscAlignedPreglueRefereeCheck"
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
COMPILER_SHA = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
CONSUMER_THEOREMS = {"selected_base_residual", "selected_residual_and_original_nodal_chart",
                     "selectedPreglue_common_index_two",
                     "selected_residual_and_original_nodal_chart_uniform_node"}


class Gate:
    def __init__(self, repo, workspace):
        self.repo, self.workspace = repo, workspace
        self.runtime, self.build = workspace / "lean-runtime", workspace / "build"
        self.compiler = self.runtime / "lean-4.36.0-linux/bin/lean"
        self.hashes, self.issues, self.nodes = {}, [], {}

    def issue(self, where, reason):
        self.issues.append({"where": str(where), "reason": str(reason)})

    def require(self, condition, where, reason):
        if not condition:
            self.issue(where, reason)
        return condition

    @staticmethod
    def signature(path):
        s = path.stat()
        return s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns

    def sha(self, path):
        path = pathlib.Path(path)
        before = self.signature(path)
        if path in self.hashes and self.hashes[path][0] == before:
            return self.hashes[path][1]
        h = hashlib.sha256()
        with path.open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                h.update(block)
        if self.signature(path) != before:
            raise RuntimeError("file changed while hashing: " + str(path))
        digest = h.hexdigest()
        self.hashes[path] = before, digest
        return digest

    def read_json(self, path):
        before = self.sha(path)
        result = json.loads(pathlib.Path(path).read_text())
        if self.sha(path) != before:
            raise RuntimeError("JSON changed while reading: " + str(path))
        return result

    def guarded(self, label, action):
        start = len(self.issues)
        try:
            detail = action()
        except (OSError, ValueError, KeyError, IndexError, TypeError, RuntimeError,
                subprocess.SubprocessError) as error:
            self.issue(label, error)
            detail = None
        return {"status": "PASS" if len(self.issues) == start else "PENDING",
                "detail": detail}

    def output_paths(self, module):
        if module == CONSUMER or module.startswith("JainFirst."):
            base = self.build / "lib/lean"
        else:
            base = pathlib.Path(self.nodes[module]["root"]) / ".lake/build/lib/lean"
        stem = base.joinpath(*module.split("."))
        return [pathlib.Path(str(stem) + suffix) for suffix in PARTS]

    def source(self, module):
        if module == CONSUMER:
            return self.repo / "blueprint/evidence/disc-aligned-preglue/referee/Check.lean"
        return pathlib.Path(self.nodes[module]["source"])

    def expected_inputs(self, module):
        paths = {self.source(module)}
        paths.update(self.repo / p for p in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"))
        for dependency in self.nodes[module]["imports"]:
            if dependency in self.nodes:
                paths.add(self.source(dependency))
                paths.update(self.output_paths(dependency))
        return paths

    def inherited_path(self, original):
        relative = original.split("/unit-vector-flows-lean/", 1)[1]
        marker = ".lake/build/lib/lean/"
        if relative.startswith(marker):
            return self.build / "lib/lean" / relative[len(marker):]
        return self.repo / relative

    def verify_hashes(self, mapping, label, inherited=False, expected=None):
        normalized = {}
        for key, digest in mapping.items():
            path = self.inherited_path(key) if inherited else pathlib.Path(key)
            self.require(path not in normalized, label, "duplicate normalized path: " + str(path))
            normalized[path] = digest
            self.require(self.sha(path) == digest, label, "current hash differs: " + str(path))
        if expected is not None:
            self.require(set(normalized) == set(expected), label,
                         "recorded input/output path set is not the complete expected set")

    def parse_headers(self, modules):
        """Use Lean's actual header parser, without elaborating project modules."""
        helper = self.runtime / "ImportHeaders.lean"
        # This small helper was separately source-read; report its exact bytes.
        helper_sha = self.sha(helper)
        proc = subprocess.Popen([str(self.compiler), "--run", str(helper)],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True, cwd=self.repo)
        try:
            for module in modules:
                path = self.source(module)
                self.sha(path)
                proc.stdin.write(str(path) + "\n")
                proc.stdin.flush()
                row = json.loads(proc.stdout.readline())
                self.require(row["ok"] is True, module, "Lean header parse failed")
                imports = [entry[0] for entry in row["imports"]]
                if module == CONSUMER:
                    self.nodes[module] = {"source": str(path), "root": str(self.repo),
                                          "imports": imports}
                else:
                    self.require(imports == self.nodes[module]["imports"], module,
                                 "current actual imports differ from the build closure")
        finally:
            proc.stdin.close()
            stderr = proc.stderr.read()
            status = proc.wait()
        self.require(status == 0, "header parser", stderr or "nonzero exit")
        return helper_sha

    def fresh_receipt(self, module):
        path = self.build / "receipts" / (module + ".json")
        row = self.read_json(path)
        self.require(row["module"] == module, path, "wrong module")
        self.require(row["exit_code"] == 0, path, "Lean did not exit successfully")
        self.require(row["stable"] is True and
                     row["source_and_imports_before"] == row["source_and_imports_after"],
                     path, "build inputs changed during compilation")
        self.require(row["compiler_sha256"] == COMPILER_SHA, path, "wrong compiler identity")
        self.require(row["warningAsError"] is True, path, "warnings were not errors")
        self.require(row["all_six_artifacts"] is True, path, "missing split artifact assertion")
        self.require(pathlib.Path(row["cwd"]) == self.repo, path, "unexpected working directory")
        command = row["command"]
        self.require(pathlib.Path(command[0]) == self.compiler and
                     "-DwarningAsError=true" in command and
                     pathlib.Path(command[-1]) == self.source(module),
                     path, "unexpected compiler invocation/source")
        output_paths = self.output_paths(module)
        for flag, output in (("-o", output_paths[0]), ("-i", output_paths[4])):
            self.require(flag in command and command[command.index(flag) + 1] == str(output),
                         path, "unexpected output location for " + flag)
        self.verify_hashes(row["source_and_imports_after"], path,
                           expected=self.expected_inputs(module))
        self.verify_hashes(row["outputs"], path, expected=output_paths)
        log = self.build / "logs" / (module + ".log")
        self.require(self.sha(log) == row["log_sha256"], path, "log hash differs")
        if "finished_unix" in row or "started_unix" in row:
            self.require(row["finished_unix"] >= row["started_unix"], path, "invalid timing interval")
        return {"receipt_sha256": self.sha(path), "source_sha256": self.sha(self.source(module)),
                "log_sha256": self.sha(log), "artifacts": len(output_paths),
                "fresh_compilation": True}

    def audit_transcript(self):
        log = self.build / "logs" / (PREFIX + "Audit.log")
        groups = collections.defaultdict(list)
        for line in log.read_text().splitlines():
            match = re.search(r"ALIGNED_DISC_(AXIOMS|ORIGIN|SUMMARY) (\{.*\})", line)
            if match:
                groups[match[1]].append(json.loads(match[2]))
        self.require(len(groups["SUMMARY"]) == 1, log, "expected one audit summary")
        if len(groups["SUMMARY"]) != 1:
            return {"complete": False}
        summary = groups["SUMMARY"][0]
        rows, origins = groups["AXIOMS"], groups["ORIGIN"]
        self.require(len(origins) == 8 and {r["module"] for r in origins} == set(IMPLEMENTATIONS),
                     log, "origin inventory must be exactly the eight implementation modules")
        self.require(len({r["name"] for r in rows}) == len(rows), log, "duplicate declaration rows")
        required = {r["name"] for r in rows if r["required_public"]}
        observed = set()
        for row in rows:
            self.require(row["module"] in IMPLEMENTATIONS, log, "unexpected declaration origin")
            self.require(set(row["axioms"]) <= STANDARD_AXIOMS, row["name"], "nonstandard axiom")
            self.require(not (row["required_public"] and row["private"]), row["name"],
                         "required public head marked private")
            observed.update(row["axioms"])
        source = self.source(PREFIX + "Audit").read_text()
        inventory = source.split("let owners :", 1)[1].split("unless owners.size", 1)[0]
        expected_heads = set(re.findall(r"`(JainFirst\.[A-Za-z0-9_.]+)", inventory)) - set(IMPLEMENTATIONS)
        self.require(required == expected_heads and len(required) == 40, log,
                     "required public heads differ from the exact current 40-head inventory")
        for origin in origins:
            local = [r for r in rows if r["module"] == origin["module"]]
            for field, value in (("declarations", len(local)),
                                 ("private", sum(r["private"] for r in local)),
                                 ("required_public", sum(r["required_public"] for r in local))):
                self.require(origin[field] == value, log, "inconsistent origin " + field)
        self.require(summary["origins"] == 8 and summary["required_public"] == 40 and
                     summary["declarations"] == len(rows) and
                     summary["private"] == sum(r["private"] for r in rows) and
                     set(summary["distinct_axioms"]) == observed == STANDARD_AXIOMS,
                     log, "inconsistent audit totals/standard-three axiom inventory")
        return summary

    def provenance(self):
        installation = self.read_json(self.build / "checkpoint-installation.json")
        inventory_path = self.runtime / "latest-inventory.json"
        self.require(self.sha(inventory_path) == installation["inventory_sha256"], inventory_path,
                     "inventory differs from authenticated installation record")
        inventory = self.read_json(inventory_path)
        self.require(inventory["repository"] == "gexahedron/unit-vector-flows-lean" and
                     inventory["schema"] == "jain-transferable-project-checkpoint/v1" and
                     len(inventory["files"]) == installation["all_inventory_files_verified"],
                     inventory_path, "wrong repository/schema or incomplete installation inventory")
        self.require(inventory["producer_marker"]["compiler_sha256"] == COMPILER_SHA ==
                     installation["compiler_sha256"], inventory_path, "cached compiler mismatch")
        cached = set(installation["modules"])
        self.require(len(cached) == installation["saved_modules"] and
                     cached <= set(inventory["accepted_modules"]), inventory_path,
                     "cached module inventory mismatch")
        authenticated_files = inventory["files"]
        producer = inventory["producer_marker"]
        del inventory
        source_check = self.read_json(self.runtime / "cached-input-source-check.json")
        artifact_check = self.read_json(self.runtime / "cached-input-artifact-check.json")
        external_check = self.read_json(self.runtime / "external-input-check-final.json")
        for report, fields in ((source_check, ("project_edges_to_uninstalled", "source_config_mismatches")),
                               (artifact_check, ("input_hash_mismatches", "actual_header_source_set_mismatches")),
                               (external_check, ("missing_output_parts", "missing", "mismatches"))):
            for field in fields:
                self.require(report[field] == [], "dependency provenance", field + " is nonempty")
        self.require(source_check["adopted_project_count"] == len(cached), "dependency provenance",
                     "source verification did not cover all adopted project modules")
        self.verify_hashes(source_check["source_config_hashes"], "cached source/config inputs")
        project = sorted(m for m in self.nodes if m.startswith("JainFirst."))
        self.parse_headers(project)
        inherited_count = fresh_count = inherited_without_warning_gate = 0
        for module in project:
            if (self.build / "receipts" / (module + ".json")).is_file():
                self.fresh_receipt(module)
                fresh_count += 1
                continue
            self.require(module in cached, module, "no fresh or authenticated inherited receipt")
            path = self.build / "inherited-receipts" / (module + ".json")
            auth = authenticated_files["build/receipts/" + module + ".json"]
            self.require(self.sha(path) == auth["sha256"] and path.stat().st_size == auth["bytes"],
                         path, "original inherited receipt is not authenticated by inventory")
            row = self.read_json(path)
            self.require(row["module"] == module and row["exit_code"] == 0 and
                         row["stable"] is True and row["all_six_artifacts"] is True and
                         row["source_and_imports_before"] == row["source_and_imports_after"],
                         path, "inherited successful stable six-part receipt required")
            self.require(row["compilerDistribution"]["lean_binary_sha256"] == COMPILER_SHA,
                         path, "inherited compiler differs")
            self.verify_hashes(row["source_and_imports_after"], path, inherited=True,
                               expected=self.expected_inputs(module))
            self.verify_hashes(row["artifacts"], path, inherited=True,
                               expected=self.output_paths(module))
            self.require(self.sha(self.build / "inherited-logs" / (module + ".log")) == row["log_sha256"],
                         path, "inherited transcript differs")
            inherited_count += 1
            inherited_without_warning_gate += not row["warningAsError"]
        external_inputs = {str(self.repo / key): digest
                           for key, digest in artifact_check["external_inputs"].items()}
        self.verify_hashes(external_inputs, "external inputs authenticated by inherited receipts")
        self.require(external_check["checked"] == external_check["expected"] == len(external_inputs),
                     "external inputs", "incomplete external artifact verification")
        external = [m for m in self.nodes if not m.startswith("JainFirst.") and m != CONSUMER]
        self.require(external_check["external_modules"] == len(external) and
                     external_check["required_output_parts"] == 6 * len(external),
                     "external inputs", "external closure count mismatch")
        for module in external:
            for path in self.output_paths(module):
                self.require(path.is_file(), module, "missing external artifact: " + str(path))
        pins = self.read_json(self.runtime / "external-pins.json")
        self.verify_hashes({str(self.repo / key): digest
                            for key, digest in pins["configuration_sha256"].items()},
                           "external configuration pins")
        self.require(pins["compiler_sha256"] == COMPILER_SHA and
                     pins["toolchain"] == (self.repo / "lean-toolchain").read_text().strip(),
                     "external pins", "compiler/toolchain mismatch")
        manifest = self.read_json(self.repo / "lake-manifest.json")
        revisions = {p["name"]: p["rev"] for p in manifest["packages"]}
        for package in pins["packages"]:
            directory = self.repo / ".lake/packages" / package["name"]
            revision = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
            dirty = subprocess.check_output(["git", "-C", str(directory), "status", "--porcelain", "--untracked-files=no"], text=True)
            self.require(revision == package["revision"] == revisions[package["name"]] and
                         package["tracked_sources_clean"] is True and not dirty,
                         directory, "package revision or tracked sources differ from pin")
        return {"project_modules": len(project), "fresh_project_receipts": fresh_count,
                "inherited_project_receipts": inherited_count,
                "inherited_without_warning_as_error": inherited_without_warning_gate,
                "external_modules": len(external), "authenticated_direct_external_parts": len(external_inputs),
                "original_cache_producer": producer,
                "scope": "Recursive project receipt/source/import/output identities checked. Inherited project and pinned external package caches are reused, not freshly rebuilt. External transitive output presence is not by itself a source-build proof; pinned clean package/cache provenance and authenticated consumed inputs remain the stated trust boundary."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parents[4])
    parser.add_argument("--workspace", type=pathlib.Path)
    args = parser.parse_args()
    repo = args.repo.resolve()
    gate = Gate(repo, (args.workspace or repo.parent).resolve())
    report = {"status": "PENDING", "checked_at_unix": time.time(),
              "scope": "Nine current owned modules plus the exact four-theorem consumer, exhaustive eight-origin audit, and separately checked inherited dependency provenance."}

    def setup():
        gate.require(gate.sha(gate.compiler) == COMPILER_SHA, gate.compiler, "compiler executable mismatch")
        official = gate.read_json(gate.runtime / "official-lean-release.json")
        gate.require(official["asset"]["name"] == "lean-4.36.0-linux.tar.zst" and
                     official["asset"]["digest"] == "sha256:" + official["observed_sha256"],
                     "compiler distribution", "recorded official distribution digest mismatch")
        closure = gate.read_json(gate.runtime / "exact-target-closure.json")
        gate.nodes = closure["nodes"]
        gate.require(set(closure["roots"]) == set(ROOTS), "closure", "owned roots are not exactly nine")
        # Consumer is outside implementation roots and is parsed from its own source.
        gate.nodes[CONSUMER] = {"imports": []}
        consumer_source = gate.source(CONSUMER).read_text()
        gate.require(set(re.findall(r"^theorem\s+([A-Za-z0-9_]+)", consumer_source, re.MULTILINE)) ==
                     CONSUMER_THEOREMS, CONSUMER, "consumer theorem inventory is not the reviewed four")
        return {"compiler_sha256": COMPILER_SHA, "header_parser_sha256": gate.parse_headers(ROOTS + (CONSUMER,))}

    report["setup"] = gate.guarded("setup", setup)
    if report["setup"]["status"] == "PASS":
        report["fresh_targets"] = {m: gate.guarded(m, lambda m=m: gate.fresh_receipt(m))
                                   for m in ROOTS + (CONSUMER,)}
        report["audit"] = gate.guarded("audit transcript", gate.audit_transcript)
        if not gate.issues:
            report["dependencies"] = gate.guarded("dependency provenance", gate.provenance)
        else:
            report["dependencies"] = {"status": "PENDING", "detail": "Heavy recursive verification deferred until all fresh target and audit checks pass; no transitive acceptance asserted."}
    for path, (signature, _) in list(gate.hashes.items()):
        try:
            gate.require(gate.signature(path) == signature, path, "file changed during acceptance check")
        except OSError as error:
            gate.issue(path, error)
    report["status"] = "PASS" if not gate.issues else "PENDING"
    report["issues"] = gate.issues
    report["files_hashed"] = len(gate.hashes)
    print(json.dumps(report, indent=2))
    return 0 if not gate.issues else 2


if __name__ == "__main__":
    sys.exit(main())
