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
import zipfile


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
SECONDARY_PINS = {
    "source_artifact_id": 16077455562, "source_run_id": 47851010606, "source_run_attempt": 1,
    "producer_proof_source": "09dd1c3b5537a776a14473156fe50481cf152558",
    "producer_workflow_head": "f76378b86899e4897f5c39d53628bb334b56ce33",
    "transfer_artifact_id": 16083496547, "transfer_run_id": 47870275592,
    "transfer_head": "9718a1461974adda2a091330a1ca8fd4c492f95e",
    "original_zip_sha256": "9f924e08a2f208ad0923bda6c230116a5b7d8eaa8946b00b18295d5c499a7c9c",
    "inventory_sha256": "cf1d7d2cb6c685b77a29e7eabf1d2f9614c5a3f513abc41f3d40a96edac9cd81",
    "inner_archive_sha256": "98fd21d3afc44a60720189368e3fc1ac9cfc9652bdae5e5644c94856682eae3e",
}
SECONDARY_TRANSPORT_SHA = "0ef0c59b44836990d5cab46abc313f6a1e9fc38f6c8a48a5912c65116fd22434"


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
                subprocess.SubprocessError, zipfile.BadZipFile) as error:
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

    def bound_json(self, record, expected):
        self.require(pathlib.Path(record["path"]) == expected, expected,
                     "unexpected retained metadata/report path")
        self.require(self.sha(expected) == record["sha256"], expected,
                     "retained metadata/report hash differs")
        return self.read_json(expected)

    def secondary_cache(self, primary):
        """Authenticate the separately transported source; never call it fresh."""
        path = self.build / "ordinary-boundary-checkpoint-installation.json"
        installation = self.read_json(path)
        self.require(installation["schema"] == "disc-aligned-preglue-ordinary-cache-installation/v1",
                     path, "unexpected second installation schema")
        for key, value in SECONDARY_PINS.items():
            self.require(installation[key] == value, path, "second provenance pin differs: " + key)
        self.require(installation["compiler_sha256"] == COMPILER_SHA and
                     installation["all_reported_mismatches"] == 0 and
                     installation["zero_owned_reuse"] is True and
                     installation["zero_overwritten_outputs"] is True and
                     installation["closed_current_project_inputs"] is True,
                     path, "second installation acceptance assertions differ")
        modules, selected = set(installation["modules"]), set(installation["selected_modules"])
        excluded = set(installation["excluded_modules"])
        self.require(len(modules) == len(installation["modules"]) == installation["saved_modules"] and
                     len(selected) == len(installation["selected_modules"]) == 58 and
                     modules.isdisjoint(excluded) and modules | excluded == selected and
                     set(installation["module_records"]) == modules,
                     path, "selected/adopted/excluded module accounting differs")
        self.require(modules <= set(self.nodes) and modules.isdisjoint(primary) and
                     all(m.startswith("JainFirst.") and not m.startswith(PREFIX) for m in selected),
                     path, "second cache overlaps primary/owned modules or leaves the project closure")
        self.require(installation["saved_parts"] ==
                     installation["adopted_output_parts_locally_verified"] == 6 * len(modules),
                     path, "second adopted six-part accounting differs")
        raw = self.build / "ordinary-boundary-inherited"
        self.require(pathlib.Path(installation["raw_receipt_directory"]) == raw / "receipts" and
                     pathlib.Path(installation["raw_log_directory"]) == raw / "logs",
                     path, "second raw receipt/log directories differ")
        for module in modules:
            self.require(not (self.build / "receipts" / (module + ".json")).exists(), module,
                         "second inherited module also appears in fresh receipt accounting")

        meta_dir = self.runtime / "ordinary-boundary-transport"
        names = {"candidate-spec.json", "original-archive.json", "original-inventory.json",
                 "producer-jobs.json", "producer-run.json", "provider.json", "selection.json",
                 "transfer.json"}
        self.require(set(installation["metadata"]) == names, path,
                     "second retained metadata set is incomplete or unexpected")
        metadata = {name: self.bound_json(installation["metadata"][name], meta_dir / name)
                    for name in sorted(names)}
        inventory, archive = metadata["original-inventory.json"], metadata["original-archive.json"]
        transfer, provider = metadata["transfer.json"], metadata["provider.json"]
        marker = inventory["producer_marker"]
        self.require(pathlib.Path(installation["original_inventory_path"]) == meta_dir / "original-inventory.json"
                     and self.sha(meta_dir / "original-inventory.json") == installation["inventory_sha256"],
                     path, "second original inventory identity differs")
        self.require(inventory["repository"] == "gexahedron/unit-vector-flows-lean" and
                     inventory["schema"] == "jain-transferable-project-checkpoint/v1" and
                     marker == archive["producer_marker"] and
                     marker["compiler_sha256"] == COMPILER_SHA and
                     marker["source_commit"] == installation["producer_proof_source"] and
                     str(marker["run_id"]) == str(installation["source_run_id"]) and
                     str(marker["run_attempt"]) == str(installation["source_run_attempt"]),
                     path, "second original producer/source/compiler binding differs")
        self.require(archive["inventory_sha256"] == transfer["original_inventory_sha256"] ==
                     installation["inventory_sha256"] and
                     archive["archive_sha256"] == transfer["original_inner_archive_sha256"] ==
                     installation["inner_archive_sha256"] and
                     len(inventory["files"]) == archive["files"] ==
                     transfer["all_original_inventory_files_verified"] ==
                     installation["original_inventory_files_verified_by_remote_transport"],
                     path, "second original archive/inventory verification binding differs")
        self.require(provider["id"] == transfer["artifact_id"] == installation["source_artifact_id"] and
                     provider["digest"] == "sha256:" + installation["original_zip_sha256"] and
                     transfer["original_zip_sha256"] == installation["original_zip_sha256"] and
                     provider["size_in_bytes"] == transfer["original_zip_bytes"] and
                     provider["workflow_run"]["id"] == transfer["producer_run_id"] == installation["source_run_id"] and
                     provider["workflow_run"]["repository_id"] == 1477884363 and
                     provider["workflow_run"]["head_sha"] == transfer["producer_workflow_head"] ==
                     installation["producer_workflow_head"] and
                     transfer["producer_proof_source"] == installation["producer_proof_source"] and
                     inventory["export"]["head_sha"] == installation["producer_workflow_head"] and
                     str(inventory["export"]["run_id"]) == str(installation["source_run_id"]) and
                     str(archive["export_run_id"]) == str(installation["source_run_id"]),
                     path, "second original provider/export identity differs")
        run, jobs = metadata["producer-run.json"], metadata["producer-jobs.json"]
        job = [j for j in jobs["jobs"] if j["id"] == transfer["producer_job_id"]]
        self.require(run["id"] == installation["source_run_id"] and run["run_attempt"] == 1 and
                     run["head_sha"] == installation["producer_workflow_head"] and
                     run["repository"]["full_name"] == "gexahedron/unit-vector-flows-lean" and
                     run["status"] == "completed" and run["conclusion"] == "failure" and
                     jobs["total_count"] == len(jobs["jobs"]) and len(job) == 1,
                     path, "second partial-progress producer run/job identity differs")
        if len(job) == 1:
            self.require(job[0]["run_id"] == installation["source_run_id"] and
                         job[0]["name"] == "ordinary-boundary" and
                         job[0]["status"] == "completed" and job[0]["conclusion"] == "failure",
                         path, "second partial-progress producer job differs")
            for name in ("Mark this run's successful per-module progress",
                         "Export a transferable checkpoint for the next exact-source run",
                         "Upload the authenticated checkpoint payload"):
                steps = [s for s in job[0]["steps"] if s["name"] == name]
                self.require(len(steps) == 1 and steps[0]["conclusion"] == "success", path,
                             "second producer export step was not successful: " + name)

        transport_provider = self.bound_json(installation["transfer_provider"],
                                            self.runtime / "ordinary-selective-provider.json")
        packet = self.workspace / "ordinary-selective-transport.zip"
        packet_ref = installation["transport_zip"]
        self.require(pathlib.Path(packet_ref["path"]) == packet and
                     self.sha(packet) == packet_ref["sha256"] == SECONDARY_TRANSPORT_SHA and
                     packet.stat().st_size == packet_ref["bytes"] == transport_provider["size_in_bytes"] and
                     transport_provider["digest"] == "sha256:" + packet_ref["sha256"] and
                     transport_provider["id"] == installation["transfer_artifact_id"] and
                     transport_provider["workflow_run"]["id"] == installation["transfer_run_id"] and
                     transport_provider["workflow_run"]["repository_id"] == 1477884363 and
                     transport_provider["workflow_run"]["head_sha"] == installation["transfer_head"] and
                     str(transfer["transport_run_id"]) == str(installation["transfer_run_id"]) and
                     str(transfer["transport_attempt"]) == "1" and
                     transfer["schema"] == "jain-selective-checkpoint-transport/v1",
                     packet, "retained selective transport/provider identity differs")
        # Authenticate the retained metadata against the provider-pinned packet without extraction.
        with zipfile.ZipFile(packet) as zipped:
            self.require(set(zipped.namelist()) == names | {"selected.tar.gz"} and
                         len(zipped.namelist()) == len(names) + 1, packet,
                         "selective packet entry set differs")
            for name in sorted(names | {"selected.tar.gz"}):
                digest = hashlib.sha256()
                with zipped.open(name) as stream:
                    for block in iter(lambda: stream.read(1024 * 1024), b""):
                        digest.update(block)
                expected = (transfer["selected_archive_sha256"] if name == "selected.tar.gz"
                            else installation["metadata"][name]["sha256"])
                self.require(digest.hexdigest() == expected, packet, "transport member differs: " + name)
            self.require(zipped.getinfo("selected.tar.gz").file_size == transfer["selected_archive_bytes"],
                         packet, "selected inner archive size differs")

        candidates, selection = metadata["candidate-spec.json"], metadata["selection.json"]
        self.require(set(candidates["modules"]) == set(selection["modules"]) == selected and
                     transfer["selected_modules"] == len(selected) and
                     transfer["selected_files"] == len(selection["files"]) ==
                     installation["selected_original_files_locally_verified"] == 8 * len(selected),
                     path, "second selected-file/module accounting differs")
        expected_files = {}
        for module in selected:
            pin = candidates["modules"][module]
            stem = "unit-vector-flows-lean/.lake/build/lib/lean/" + module.replace(".", "/")
            self.require(set(pin["outputs"]) == {stem + suffix for suffix in PARTS}, module,
                         "second candidate lacks the exact original six output paths")
            receipt = "build/receipts/" + module + ".json"
            self.require(inventory["accepted_modules"][module]["receipt"] == receipt, module,
                         "second original accepted-module receipt path differs")
            expected_files.update({receipt: pin["receipt_sha256"],
                                   "build/logs/" + module + ".log": pin["log_sha256"], **pin["outputs"]})
        self.require(set(expected_files) == set(selection["files"]), path,
                     "second original selected path set differs")
        for name, digest in expected_files.items():
            self.require(selection["files"][name] == inventory["files"][name] and
                         inventory["files"][name]["sha256"] == digest, name,
                         "second selected bytes are not bound to the original inventory")

        preflight = self.bound_json(installation["preflight"], self.runtime / "ordinary-boundary-preflight.json")
        self.require(preflight["all_reported_mismatches"] == 0 and
                     preflight["compiler_sha256"] == COMPILER_SHA and
                     set(preflight["modules"]) == selected and preflight["metadata"] == installation["metadata"] and
                     preflight["transport_zip"] == packet_ref and
                     preflight["transfer_provider"] == installation["transfer_provider"] and
                     preflight["selected_original_files_locally_verified"] == 8 * len(selected),
                     path, "second authenticated preflight binding differs")
        reports = installation["compatibility_reports"]
        source_check = self.bound_json(reports["source"], self.runtime / "ordinary-boundary-source-check.json")
        artifact_check = self.bound_json(reports["artifacts"], self.runtime / "ordinary-boundary-artifact-check.json")
        self.require(set(source_check["modules"]) == set(artifact_check["modules"]) == modules and
                     set(source_check["actual_import_records"]) == modules and
                     source_check["source_config_mismatches"] == [] and
                     source_check["actual_header_source_set_mismatches"] == [] and
                     artifact_check["input_hash_mismatches"] == [] and
                     artifact_check["project_edges_to_unavailable"] == [],
                     path, "second compatibility reports are incomplete or report mismatches")
        order = artifact_check["topological_install_order"]
        self.require(len(order) == len(modules) and set(order) == modules, path,
                     "second topological installation accounting differs")
        earlier = set()
        input_paths, artifact_paths, project_edges = set(), set(), 0
        for module in order:
            imports = self.nodes[module]["imports"]
            self.require([r[0] for r in source_check["actual_import_records"][module]] == imports, module,
                         "second recorded actual headers differ from the current closure")
            self.require(all(d not in modules or d in earlier for d in imports), module,
                         "second installation order is not topological")
            earlier.add(module)
            input_paths.update(self.expected_inputs(module))
            parts = {p for d in imports if d in self.nodes for p in self.output_paths(d)}
            artifact_paths.update(parts)
            project_edges += sum(p.is_relative_to(self.build / "lib/lean") for p in parts)
        self.verify_hashes(source_check["source_config_hashes"], "second cached source/config inputs",
                           expected=input_paths - artifact_paths)
        self.verify_hashes(artifact_check["artifact_input_hashes"], "second cached artifact inputs",
                           expected=artifact_paths)
        external = {str(self.repo / name): digest for name, digest in artifact_check["external_inputs"].items()}
        self.verify_hashes(external, "second cached external inputs",
                           expected={p for p in artifact_paths if not p.is_relative_to(self.build / "lib/lean")})
        self.require(artifact_check["project_artifact_input_edges_checked"] == project_edges, path,
                     "second project artifact-edge count differs")
        return {"installation": installation, "files": inventory["files"], "modules": modules,
                "producer": marker, "external_inputs": external,
                "summary": {"installation_sha256": self.sha(path), "adopted_modules": len(modules),
                            "selected_modules": len(selected), "excluded_modules": len(excluded),
                            "source_artifact_id": installation["source_artifact_id"],
                            "source_run_id": installation["source_run_id"],
                            "producer_proof_source": installation["producer_proof_source"],
                            "producer_workflow_head": installation["producer_workflow_head"],
                            "transport_artifact_id": installation["transfer_artifact_id"],
                            "original_inventory_files_verified_remotely": len(inventory["files"]),
                            "selected_original_files_verified_locally": 8 * len(selected),
                            "source_config_inputs": len(source_check["source_config_hashes"]),
                            "artifact_inputs": len(artifact_check["artifact_input_hashes"]),
                            "project_artifact_input_edges": project_edges,
                            "external_artifact_inputs": len(external), "fresh_compilation": False}}

    def secondary_receipt(self, module, source):
        installation, files = source["installation"], source["files"]
        raw = self.build / "ordinary-boundary-inherited"
        record = installation["module_records"][module]
        path, log = raw / "receipts" / (module + ".json"), raw / "logs" / (module + ".log")
        for kind, current in (("receipt", path), ("log", log)):
            logical = "build/" + ("receipts/" if kind == "receipt" else "logs/") + current.name
            auth = files[logical]
            self.require(pathlib.Path(record[kind]["path"]) == current and
                         self.sha(current) == record[kind]["sha256"] == auth["sha256"] and
                         current.stat().st_size == auth["bytes"], current,
                         "second original receipt/log is not authenticated by its own inventory")
        row = self.read_json(path)
        self.require(row["module"] == module and row["exit_code"] == 0 and
                     row["stable"] is True and row["all_six_artifacts"] is True and
                     row["source_and_imports_before"] == row["source_and_imports_after"],
                     path, "second inherited successful stable six-part receipt required")
        self.require(row["compilerDistribution"]["lean_binary_sha256"] == COMPILER_SHA and
                     row["ciExecution"]["GITHUB_RUN_ID"] == str(installation["source_run_id"]) and
                     row["ciExecution"]["GITHUB_RUN_ATTEMPT"] == str(installation["source_run_attempt"]) and
                     row["ciExecution"]["GITHUB_SHA"] == installation["producer_workflow_head"],
                     path, "second original receipt compiler/producer differs")
        self.verify_hashes(row["source_and_imports_after"], path, inherited=True,
                           expected=self.expected_inputs(module))
        outputs = self.output_paths(module)
        self.verify_hashes(row["artifacts"], path, inherited=True, expected=outputs)
        self.require(self.sha(log) == row["log_sha256"] and
                     self.sha(self.source(module)) == record["source_sha256"], path,
                     "second original transcript/source differs")
        self.require(set(record["outputs"]) == set(PARTS), path,
                     "second installation lacks an exact six-part output record")
        for suffix, current in zip(PARTS, outputs):
            auth = files["unit-vector-flows-lean/.lake/build/lib/lean/" + module.replace(".", "/") + suffix]
            output = record["outputs"][suffix]
            self.require(pathlib.Path(output["path"]) == current and
                         self.sha(current) == output["sha256"] == auth["sha256"] and
                         current.stat().st_size == output["bytes"] == auth["bytes"], current,
                         "second output differs from original inventory/installation record")
        return not row["warningAsError"]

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
        secondary = self.secondary_cache(cached)
        project = sorted(m for m in self.nodes if m.startswith("JainFirst."))
        self.parse_headers(project)
        inherited_count = fresh_count = inherited_without_warning_gate = 0
        secondary_count = secondary_without_warning_gate = 0
        for module in project:
            if module in secondary["modules"]:
                secondary_without_warning_gate += self.secondary_receipt(module, secondary)
                secondary_count += 1
                continue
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
        all_external_inputs = dict(external_inputs)
        for path, digest in secondary["external_inputs"].items():
            self.require(path not in all_external_inputs or all_external_inputs[path] == digest,
                         path, "inherited sources disagree about an external input identity")
            all_external_inputs[path] = digest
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
                "inherited_project_receipts": inherited_count + secondary_count,
                "inherited_without_warning_as_error": inherited_without_warning_gate + secondary_without_warning_gate,
                "inherited_sources": {
                    "primary": {"inherited_project_receipts": inherited_count,
                                "inherited_without_warning_as_error": inherited_without_warning_gate,
                                "installation_sha256": self.sha(self.build / "checkpoint-installation.json"),
                                "inventory_sha256": installation["inventory_sha256"]},
                    "ordinary_boundary": {**secondary["summary"],
                                          "inherited_project_receipts": secondary_count,
                                          "inherited_without_warning_as_error": secondary_without_warning_gate}},
                "external_modules": len(external), "authenticated_direct_external_parts": len(all_external_inputs),
                "primary_authenticated_direct_external_parts": len(external_inputs),
                "original_cache_producer": producer,
                "scope": "Recursive project receipt/source/import/output identities checked. The primary and ordinary-boundary inherited sources are authenticated and counted separately; neither is fresh compilation. The second original full archive was verified by the remote transport, while its selected bytes and retained transport packet were checked locally. External transitive output presence is not by itself a source-build proof; pinned clean package/cache provenance and authenticated consumed inputs remain the stated trust boundary."}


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
