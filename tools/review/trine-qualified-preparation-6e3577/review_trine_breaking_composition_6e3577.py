#!/usr/bin/env python3
"""Independent, offline review of composition-normalized index-two-breaking v1 evidence.

This verifies execution evidence against independently reviewed source profiles.
It does not replace mathematical source review or infer an unconditional theorem
from an implication. External context must come from authenticated GitHub run,
artifact and executed-workflow records, never from the archive being reviewed.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import posixpath
import re
import stat
import sys
import zipfile

PARTS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPOSITORY = "gexahedron/unit-vector-flows-lean"
ABI = "46bc52e7df9951794fac271d46a5013a"
CONTROL_SHA256 = "89fa7fef3f8389b5a5fd0195bc6f224febb90f39c7b84ec2da90b451903e4ed6"
CHECKPOINT_PIN = {
    "run": 47847686405,
    "attempt": 1,
    "artifact": 16088073929,
    "head_sha": "f64614af0cc2a54379fab2862e04ef77aa9f0bad",
    "source_commit": "bfc074d2a1d0315987f81e7494186c3c6d6841e8",
    "archive_sha256": "c137f450b4000b03cead9dc0b730827a0efc3e148e4f24c03e497300200132df",
}
COMMON = {
    "lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
    "lakefile.toml": "112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d",
    "lake-manifest.json": "540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10",
    "tools/lean/ci.py": "058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41",
    "tools/lean/lean_gate.py": "83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e",
    "ci/lean/validate_trine_breaking_6e3577.py": "5138eac427784e11345f29091de9a5a1158ff18d2d4ab681d97c727969a6de40",
    ".github/workflows/trine-validation-6e3577.yml": "4091edfa4d8f5a1618669c0198dca0a2d85986bf261b5b1acb51ee5af212733a",
}
INHERITED_SOURCES = {'JainFirst/Unconditional/NativeTrineCompactnessSelection/Caps.lean': 'c8f0db293a44441f36680d778311db1231fb88168c854a2b1b53a3c2b3ce3c87',
 'JainFirst/Unconditional/NativeTrineCompactnessSelection/Selection.lean': '6b23a59555ee0ef65ad1e6ba2c62190f22476698b673ac809dee26126d1d7880',
 'JainFirst/Unconditional/NativeTrineCompactnessSelection/Consumers.lean': 'b1b14eeda2927c94856618ac44c34ff4fdccec89b48dae35c8f0a7d4d01f842a',
 'JainFirst/Unconditional/NativeTrineCompactnessSelection/Audit.lean': 'f86d98ea49797df6e78b5356dc0aaa1c2db776ddc0a7a6d98acf4cc5d43e6fc9',
 'JainFirst/Unconditional/NativeTrineCompactnessSelection/Check.lean': 'ad6cdd9b4be28a47f847920560d244c198a0905c7f589aaa84ba97d95f20549f',
 'ci/lean/contributions/trine-compactness-selection-20261207-6e3577.json': 'fb038d7235ee216dd74cb457ec8b2d40039152d44b1c51d67dda447555f153cf'}
PROFILES = {'index-two-breaking-composition': {'commit': 'f865f5599bce8569cd6bf5cea5fa3f2f26375b1b',
                        'base': '890379ceab7bd9013f77a38ec42615c137fe38ae',
                        'package': 'JainFirst.Unconditional.NativeTrineIndexTwoBreaking',
                        'action': 'ordinary-low-dimensional-compactification--trine-index-two-breaking',
                        'manifest': 'ci/lean/contributions/trine-index-two-breaking-20261207-6e3577.json',
                        'manifest_sha256': '57d24fcf0d63c3f8da7633f59de19b302252725281a025324a01a43cb002627f',
                        'sources': {'Isolation': '78860511ebf48cd02ebc0ff1307d5f3952d5d3fcaa5c3b000c0a6dc24d8fafa7',
                                    'Profiles': '1f4ce6ce7ee4955d3a4de395a13c3137f26aace9a7b58e4cf87609ab39beb145',
                                    'Breaking': '3c4b962c73b72c50a019bdb0ae9a4b702a62528b2aeb6873f9ca53940c78684e',
                                    'Audit': '944b3ccf52de717d878fb2ce1d576e3d2a01c336df9b8d101d3ae4b7ba0e2c4b',
                                    'Check': '0b56a033935c9175dd4f1b74547d1a4d5650124930d0ab6f99580904801590ab'},
                        'public': {'isolated_of_actualIndex_one': ('Isolation', 'theorem'),
                                   'local_index_eq_of_certified': ('Profiles', 'theorem'),
                                   'source_energy_and_nonstationarity': ('Profiles', 'theorem'),
                                   'selected_family_nonempty': ('Profiles', 'theorem'),
                                   'ProfileAccounting': ('Profiles', 'inductive'),
                                   'selected_profile_accounting': ('Profiles', 'theorem'),
                                   'ProfileAccounting.index_two_of_one': ('Profiles', 'theorem'),
                                   'ProfileAccounting.index_one_of_two': ('Profiles', 'theorem'),
                                   'SelectedBreaking': ('Breaking', 'inductive'),
                                   'SelectedBreaking.toBrokenStrip': ('Breaking', 'definition'),
                                   'SelectedBreaking.converges': ('Breaking', 'theorem'),
                                   'SelectedBreaking.energy_eq': ('Breaking', 'theorem'),
                                   'SelectedBreaking.full_index_two_of_one': ('Breaking', 'theorem'),
                                   'SelectedBreaking.full_index_one_of_two': ('Breaking', 'theorem'),
                                   'exists_selectedBreaking': ('Breaking', 'theorem'),
                                   'exists_same_profile_brokenStrip': ('Breaking', 'theorem')},
                        'marker': 'TRINE_INDEX_TWO_BREAKING',
                        'summary': 'TOTAL',
                        'contract': 'Check.original_action_expanded'}}

class Rejected(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise Rejected(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_sha(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def js(data):
    return json.loads(data, object_pairs_hook=no_duplicate_keys)


def safe_name(name):
    p = PurePosixPath(name)
    need(name and not p.is_absolute() and "\\" not in name and
         all(x not in ("", ".", "..") for x in name.split("/")), f"Unsafe member name: {name}")
    return name


class Evidence:
    def __init__(self, path, expected_digest):
        need(re.fullmatch(r"[0-9a-f]{64}", expected_digest or ""), "An external ZIP SHA256 is required")
        need(file_sha(path) == expected_digest, "Archive differs from external authenticated SHA256")
        self.zip = zipfile.ZipFile(path)
        members, total = {}, 0
        for info in self.zip.infolist():
            if info.is_dir():
                safe_name(info.filename.rstrip("/"))
                continue
            name = safe_name(info.filename)
            need(name not in members, f"Duplicate ZIP member: {name}")
            need(not stat.S_ISLNK(info.external_attr >> 16), f"Symlink in ZIP: {name}")
            total += info.file_size
            members[name] = info
        need(total <= 512 * 1024**2, "Evidence exceeds 512 MiB review bound")
        inventories = [name for name in members if name == "inventory.json" or name.endswith("/inventory.json")]
        need(len(inventories) == 1, "Expected one complete inventory.json")
        inv = inventories[0]
        prefix = inv[:-len("inventory.json")]
        need(all(name.startswith(prefix) for name in members), "ZIP has members outside evidence prefix")
        self.members = {name[len(prefix):]: info for name, info in members.items()}
        self.inventory = self.json("inventory.json")
        inventory = self.inventory["files"]
        need(set(inventory) == set(self.members) - {"inventory.json"}, "Evidence file inventory is incomplete or excessive")
        for name, entry in inventory.items():
            safe_name(name)
            need(self.members[name].file_size == entry["bytes"], f"Wrong size: {name}")
            need(sha(self.read(name)) == entry["sha256"], f"Wrong hash: {name}")

    def read(self, name):
        need(name in self.members, f"Missing evidence file: {name}")
        return self.zip.read(self.members[name])

    def json(self, name):
        return js(self.read(name))

    def shards(self, label, commit):
        result = {}
        names = sorted(n for n in self.members if re.fullmatch(label + r"/part-\d{4}\.json", n))
        need(names, f"Missing {label} inventory shards")
        for index, name in enumerate(names):
            need(name == f"{label}/part-{index:04d}.json", f"Noncontiguous {label} shards")
            value = self.json(name)
            need(value["source_commit"] == commit and value["inventory"] == label, f"Wrong shard identity: {name}")
            need(not (result.keys() & value["sha256"].keys()), f"Duplicated {label} entries")
            result.update(value["sha256"])
        need(all(re.fullmatch(r"[0-9a-f]{64}", h) for h in result.values()), f"Invalid {label} hash")
        return result


def audit_review(data, profile):
    prefix = profile["marker"] + "_"
    rows = {"AXIOMS": [], "ORIGIN": [], "PUBLIC": [], profile["summary"]: []}
    for line in data.decode().splitlines():
        for kind in rows:
            marker = prefix + kind + " "
            if marker in line:
                rows[kind].append(js(line.split(marker, 1)[1]))
    # Schema comes only from the independently fixed profile, never from the
    # presence or absence of fields in an untrusted transcript.
    selection = profile["marker"] == "TRINE_INDEX_TWO_BREAKING"
    schemas = {
        "AXIOMS": {"name", "module", "private", "required_public", "kind", "axioms"},
        "ORIGIN": {"module", "declarations", "private", "required_public"},
        "PUBLIC": {"name", "module", "kind", "level_parameters", "type_fingerprint", "type"},
        profile["summary"]: {"declarations", "private", "required_public", "distinct_axioms"},
    }
    if selection:
        schemas["AXIOMS"].update({"exported", "type_fingerprint"})
        schemas["ORIGIN"].update({"exported", "required_theorems", "required_definitions", "required_inductives", "distinct_axioms"})
        schemas[profile["summary"]].update({"modules", "exported", "required_theorems", "required_definitions", "required_inductives", "allowed_axioms"})
    else:
        schemas[profile["summary"]].add("origins")
        need(not rows["PUBLIC"], "Equation audit has unexpected public-type rows")
    for kind, values in rows.items():
        for row in values:
            need(isinstance(row, dict) and row.keys() == schemas[kind], f"Wrong fixed {kind} audit schema")
            for key in ("axioms", "distinct_axioms", "allowed_axioms", "level_parameters"):
                if key in row:
                    need(isinstance(row[key], list) and all(isinstance(x, str) for x in row[key]) and len(set(row[key])) == len(row[key]),
                         f"Invalid {kind}.{key} audit array")
            for key in ("name", "module", "kind", "type"):
                if key in row:
                    need(isinstance(row[key], str) and bool(row[key].strip()), f"Invalid {kind}.{key} audit string")
            for key in ("private", "required_public", "exported"):
                if key in row:
                    need(type(row[key]) is (bool if kind == "AXIOMS" else int) and row[key] >= 0,
                         f"Invalid {kind}.{key} audit boolean/count")
            for key in ("declarations", "origins", "modules", "required_theorems", "required_definitions", "required_inductives", "type_fingerprint"):
                if key in row:
                    need(type(row[key]) is int and row[key] >= 0, f"Invalid {kind}.{key} audit count/fingerprint")
    package = profile["package"]
    public = {package + "." + n: (package + "." + origin, kind)
              for n, (origin, kind) in profile["public"].items()}
    origins = {origin for origin, _ in public.values()}
    axioms = {r["name"]: r for r in rows["AXIOMS"]}
    need(len(axioms) == len(rows["AXIOMS"]) > 0, "Duplicate or absent actual-origin axiom rows")
    need({r["module"] for r in axioms.values()} == origins, "Wrong actual-origin modules")
    for name, row in axioms.items():
        need(set(row["axioms"]) <= ALLOWED, f"Nonstandard recursive axiom in {name}: {row['axioms']}")
    required = {n for n, row in axioms.items() if row["required_public"]}
    need(required == public.keys(), "Public theorem/definition/inductive census differs from reviewed contract")
    for name, (origin, kind) in public.items():
        row = axioms[name]
        need(row["module"] == origin and row["kind"] == kind and row["private"] is False,
             f"Public declaration origin/kind/privacy changed: {name}")
        if selection:
            need(row["exported"] is True, f"Required declaration is not exported: {name}")
    by_origin = {r["module"]: r for r in rows["ORIGIN"]}
    need(len(by_origin) == len(rows["ORIGIN"]) and by_origin.keys() == origins, "Incomplete origin census")
    for origin, report in by_origin.items():
        actual = [r for r in axioms.values() if r["module"] == origin]
        need(report["declarations"] == len(actual), f"Origin declaration count mismatch: {origin}")
        for flag in ("private", "exported", "required_public"):
            if flag in report:
                need(report[flag] == sum(bool(r[flag]) for r in actual), f"Origin {flag} count mismatch: {origin}")
        for kind in ("theorem", "definition", "inductive"):
            key = "required_" + ("theorems" if kind == "theorem" else "definitions" if kind == "definition" else "inductives")
            if key in report:
                need(report[key] == sum(r["required_public"] and r["kind"] == kind for r in actual), f"Origin kind count mismatch: {origin}")
        if "distinct_axioms" in report:
            need(set(report["distinct_axioms"]) == set().union(*(set(r["axioms"]) for r in actual)), f"Origin axiom union mismatch: {origin}")
    need(len(rows[profile["summary"]]) == 1, "Expected one exhaustive audit summary")
    summary = rows[profile["summary"]][0]
    need(summary["declarations"] == len(axioms) and summary["required_public"] == len(public), "Audit summary declaration count mismatch")
    origin_count = summary.get("origins", summary.get("modules"))
    need(origin_count == len(origins), "Audit summary origin count mismatch")
    need(summary["private"] == sum(bool(r["private"]) for r in axioms.values()), "Audit summary private count mismatch")
    union = set().union(*(set(r["axioms"]) for r in axioms.values()))
    need(set(summary["distinct_axioms"]) == union, "Audit summary axiom union mismatch")
    if selection:
        need(set(summary["allowed_axioms"]) == ALLOWED, "Audit allowed axioms changed")
        need(summary["exported"] == sum(bool(r["exported"]) for r in axioms.values()), "Audit exported count mismatch")
        for kind, plural in (("theorem", "theorems"), ("definition", "definitions"), ("inductive", "inductives")):
            need(summary["required_" + plural] == sum(v[1] == kind for v in public.values()), "Audit required kind totals changed")
        declarations = {r["name"]: r for r in rows["PUBLIC"]}
        need(len(declarations) == len(rows["PUBLIC"]) and declarations.keys() == public.keys(), "Elaborated public declaration inventory differs")
        for name, row in declarations.items():
            need(row["module"] == axioms[name]["module"] and row["kind"] == axioms[name]["kind"], f"Public type origin/kind mismatch: {name}")
            need(row["type_fingerprint"] == axioms[name]["type_fingerprint"] and bool(row["type"].strip()), f"Public type identity mismatch: {name}")
    return {"declarations": len(axioms), "required_public": len(public), "origins": sorted(origins),
            "distinct_axioms": sorted(union), "public_declarations": rows["PUBLIC"]}


def owned_dependency(name, digest, roots, private_prefix, outputs, preceding):
    """Every directly reported owned part must be a preceding fresh output."""
    for module in roots:
        stem = module.replace(".", "/")
        for suffix in PARTS:
            if name.endswith("/" + stem + suffix):
                expected = private_prefix + stem + suffix
                need(module in preceding and name == expected and outputs.get(expected) == digest,
                     f"Owned import was stale, nonprivate, or not compiled first: {name}")
                return module
    return None


def normalized_imports(entries, repo_prefix):
    """Normalize raw compiler paths lexically without altering their receipts.

    The wrapper's companion census supplies absolute resolved paths. Requiring
    agreement with it also rejects an unexplained symlink/path indirection.
    """
    need(repo_prefix.startswith("/"), "Compiler working directory must be absolute")
    normalized = {}
    for raw, digest in entries.items():
        need(isinstance(raw, str) and raw and "\\" not in raw and "\0" not in raw, "Invalid raw compiler dependency path")
        need(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest), "Invalid compiler dependency digest")
        name = posixpath.normpath(raw if raw.startswith("/") else posixpath.join(repo_prefix, raw))
        need(name not in normalized or normalized[name] == digest, f"Compiler aliases have different hashes: {raw}")
        normalized[name] = digest
    return normalized


def review(archive, context, profile_name, upstream=None):
    p = PROFILES[profile_name]
    source = p["commit"]
    need(re.fullmatch(r"[0-9a-f]{40}", source) and re.fullmatch(r"[0-9a-f]{64}", CONTROL_SHA256),
         "Unfilled reviewed breaking source/control pins; obtain independent publication review first")
    need(context["repository"] == REPOSITORY, "External repository is wrong")
    need(context["source_commit"] == source, "External proof source is wrong")
    need(context["run_status"] == "completed" and context["job_conclusion"] == "success", "Completed run and successful proof job not independently established")
    e = Evidence(archive, context["artifact_sha256"].removeprefix("sha256:"))
    need(e.inventory["source_commit"] == source, "Evidence inventory belongs to another source")
    roots = {p["package"] + "." + leaf: h for leaf, h in p["sources"].items()}
    audits = [p["package"] + ".Audit", p["package"] + ".Check"]
    plan = e.json("plan.json")
    need(plan["base"] == p["base"] and plan["comparison_base"] == p["base"],
         "Breaking plan differs from its fixed retained-selection parent")
    need(plan["source_commit"] == source and plan["action"] == p["action"] and plan["whole_project"] is False, "Plan source/action/scope mismatch")
    need(set(plan["roots"]) == roots.keys() and len(plan["roots"]) == len(roots), "Plan roots differ from reviewed contribution")
    need(plan["roots"][-1] == audits[-1] and plan["audits"] == audits, "Expanded Check must be last, after exact audit scope")
    need(plan["source_sha256"] == roots, "Planned sources differ from independent source review")
    need(e.json("run-plan.json") == plan, "Incremental plan differs")
    scope = e.json("scope.json")
    need(scope == {"source_commit": source, "contribution": p["manifest"], "contribution_sha256": p["manifest_sha256"], "plan": plan}, "Scope receipt differs from reviewed manifest")
    producer = e.json("producer.json")
    need(producer["source_commit"] == source, "Producer proof source mismatch")
    need(producer["checkpoint_pin"] == CHECKPOINT_PIN, "Producer's complete reviewed checkpoint pin differs")
    external = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(context["run_id"]),
                "GITHUB_RUN_ATTEMPT": str(context["run_attempt"]), "GITHUB_SHA": context["event_commit"],
                "GITHUB_WORKFLOW_REF": context["workflow_ref"]}
    need(producer["producer"] == external, "Producer differs from authenticated external run context")
    control = e.json("executed-workflow-identity.json")
    for key in ("repository", "control_commit", "event_commit", "workflow_ref"):
        need(control[key] == context[key], f"Executed workflow {key} mismatch")
    need(control["run_id"] == str(context["run_id"]) and control["run_attempt"] == str(context["run_attempt"]), "Control run/attempt mismatch")
    need(control["source_commit"] == control["requested_source_commit"] == source, "Control did not check immutable proof pin")
    need(control["control_path"] == ".github/workflows/trine-pins-6e3577.yml", "Wrong executed workflow path")
    raw_control = e.read("executed-workflow.yml")
    need(sha(raw_control) == control["control_sha256"] == CONTROL_SHA256, "Executed workflow differs from reviewed controls")
    blob = hashlib.sha1(b"blob " + str(len(raw_control)).encode() + b"\0" + raw_control).hexdigest()
    need(blob == control["control_blob_sha"] == context["control_blob_sha"], "Executed workflow Git blob differs from external record")
    fresh = e.json("fresh-summary.json")
    need(fresh["source_commit"] == source and fresh["required_roots"] == plan["roots"], "Fresh scope mismatch")
    need(fresh["status"] == "fresh-compiler-pass-review-required" and fresh["exit_code"] == 0 and
         fresh["all_source_and_compiled_inputs_stable"] is True and fresh["memory_mib"] == 8192, "Fresh compiler did not pass under reviewed resource/input checks")
    identity = fresh["compiler_identity"]
    need(sha(json.dumps(identity, sort_keys=True).encode())[:32] == ABI, "Compiler/configuration ABI differs from reviewed checkpoint")
    need(identity["platform"] == "Linux" and identity["architecture"] == "x86_64", "Unexpected compiler platform")
    need(identity["configuration"] == {k: COMMON[k] for k in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}, "Compiler configuration hashes changed")
    incremental = e.json("run-summary.json")
    need(incremental["plan"] == plan and incremental["identity"] == identity and
         incremental["status"] == "incremental-build-passed" and incremental["exit_code"] == 0, "Current incremental dependency build missing or mismatched")
    sources = e.shards("source-inputs", source)
    compiled = e.shards("compiled-inputs", source)
    expected_sources = {**COMMON, **INHERITED_SOURCES}
    expected_sources[p["manifest"]] = p["manifest_sha256"]
    for module, digest in roots.items():
        path = module.replace(".", "/") + ".lean"
        expected_sources[path] = digest
        need(sha(e.read("sources/" + path)) == digest, f"Exported source changed since independent contract review: {path}")
    if upstream is not None:
        external_sources = js(upstream.read_bytes())
        need(all(expected_sources[k] == external_sources[k] for k in expected_sources.keys() & external_sources.keys()),
             "External source map conflicts with independently reviewed fixed profiles")
        expected_sources.update(external_sources)
    for path, digest in expected_sources.items():
        need(sources.get(path) == digest, f"Source input differs from reviewed source closure: {path}")
    strict = e.json("run-strict-results.json")
    records = strict["records"]
    by_module = {r["module"]: r for r in records}
    need(len(records) == len(by_module) and by_module.keys() == roots.keys() and strict["audits"] == audits, "Fresh receipt inventory differs")
    need(records[-1]["module"] == audits[-1], "Independent expanded Check was not executed last")
    companions = e.json("dependency-companions.json")
    need(companions["source_commit"] == source and companions["required_output_parts"] == list(PARTS)
         and companions["modules"].keys() == roots.keys(), "Dependency companion scope differs")
    outputs = {}
    private_prefix = repo_prefix = None
    for module, r in by_module.items():
        stem = module.replace(".", "/")
        need(r["status"] == "passed" and r["exit_code"] == 0 and r["inputs_stable"] is True,
             f"Fresh root did not pass: {module}")
        need(r["source_sha256"] == roots[module] and r["compiler_sha256"] == identity["compiler_sha256"], f"Fresh source/compiler identity mismatch: {module}")
        command = r["compiler_command"]
        need(command == r["command"] and len(command) == 9 and
             command[1:4] == ["-DwarningAsError=true", "-j1", "-M8192"] and command[4] == "-o" and command[6] == "-i", f"Unreviewed compiler command: {module}")
        need(command[5].endswith("/strict/" + stem + ".olean") and command[7] == command[5][:-6] + ".ilean"
             and command[8].endswith("/" + stem + ".lean"), f"Compiler source/output paths differ: {module}")
        private = command[5][:-len(stem + ".olean")]
        repo = command[8][:-len(stem + ".lean")]
        need(private_prefix in (None, private) and repo_prefix in (None, repo), "Fresh roots used different workspaces")
        private_prefix, repo_prefix = private, repo
        expected = {"strict/" + stem + part: sha(e.read("outputs/" + stem + part)) for part in PARTS}
        need(r["outputs_sha256"] == expected, f"Fresh six-part output receipts differ: {module}")
        outputs.update({private + name[len("strict/"):]: digest for name, digest in expected.items()})
        need(sha(e.read("logs/" + module + ".log")) == r["log_sha256"], f"Fresh compiler log changed: {module}")
    need({n for n in e.members if n.startswith("outputs/")} ==
         {"outputs/" + m.replace(".", "/") + part for m in roots for part in PARTS}, "Unexpected or missing owned output artifact")
    seen = set()
    for module, r in by_module.items():
        imports = normalized_imports(r["imports_sha256"], repo_prefix)
        actual_oleans = {name for name in imports if name.endswith(".olean")}
        need(companions["modules"][module].keys() == actual_oleans, f"Companion import census differs: {module}")
        for name, digest in imports.items():
            owner = owned_dependency(name, digest, roots, private_prefix, outputs, seen)
            original = (repo_prefix + ".lake/build/lib/lean/" + name[len(private_prefix):]) if name.startswith(private_prefix) and not owner else name
            need((outputs if owner else compiled).get(name if owner else original) == digest, f"Actual import absent from matching fresh output/input census: {name}")
            if not name.endswith(".olean"):
                continue
            parts = companions["modules"][module][name]
            need(parts.keys() == set(PARTS), f"Incomplete companion keys: {name}")
            for suffix in PARTS:
                detail = parts[suffix]
                companion = name[:-6] + suffix
                inherited = original[:-6] + suffix
                expected_hash = outputs.get(companion) if owner else compiled.get(inherited)
                if detail is None:
                    need(expected_hash is None, f"Present companion falsely reported absent: {companion}")
                else:
                    need(detail["path"] == companion and detail["sha256"] == expected_hash and detail["bytes"] >= 0,
                         f"Companion identity differs from actual dependency census: {companion}")
        seen.add(module)
    audit = audit_review(e.read("logs/" + audits[0] + ".log"), p)
    if "checkpoint.json" in e.members:
        checkpoint = e.json("checkpoint.json")
        need(checkpoint["identity"] == identity and checkpoint["pin"] == CHECKPOINT_PIN and
             checkpoint["acceptance"] == "dependency-progress-only", "Dependency checkpoint provenance differs")
    return {"status": "evidence-integrity-and-executed-audit-pass", "source_commit": source,
            "profile": profile_name, "run_id": context["run_id"], "run_attempt": context["run_attempt"],
            "run_conclusion": context["run_conclusion"], "job_conclusion": context["job_conclusion"],
            "artifact_sha256": context["artifact_sha256"], "control_commit": control["control_commit"],
            "control_sha256": CONTROL_SHA256, "compiler_identity": identity, "audit": audit,
            "fresh_roots": list(by_module), "fresh_output_parts_per_root": list(PARTS),
            "source_input_count": len(sources), "compiled_input_count": len(compiled),
            "expanded_contract": p["package"] + "." + p["contract"],
            "contract_source_identity": "exact bytes independently reviewed; freshly elaborated after exhaustive audit",
            "acceptance": "evidence review only; combine with independent mathematical and original-contract source review"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--profile", choices=PROFILES, required=True)
    parser.add_argument("--context", type=Path, required=True, help="Independent authenticated GitHub run/artifact/control identity JSON")
    parser.add_argument("--upstream-sources", type=Path, help="Independently reviewed recursive source path/hash map")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = review(args.archive, js(args.context.read_bytes()), args.profile, args.upstream_sources)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({k: result[k] for k in ("status", "profile", "source_commit", "run_id", "fresh_roots", "acceptance")}, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (Rejected, KeyError, TypeError, ValueError, OSError, zipfile.BadZipFile) as error:
        print(f"Evidence rejected: {error}", file=sys.stderr)
        sys.exit(1)
