#!/usr/bin/env python3
"""Small synthetic relationship checks; these are not compiler/proof receipts."""
from copy import deepcopy
from decimal import Decimal
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "audit", Path(__file__).with_name("audit-import-facets.py"))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def fixture():
    repo = "/work/synthetic-producer"
    prefix = "runs/123456789"
    fresh = repo + "/.lean-ci/" + prefix + "/strict"
    compiler = "/toolchains/synthetic/bin/lean"
    identity = {"schema": "jain-lean-checkpoint-v1", "compiler_sha256": digest("synthetic compiler"),
                "configuration": {}, "platform": "Linux", "architecture": "synthetic"}
    abi = digest(json.dumps(identity, sort_keys=True))[:32]
    gate = repo + "/.lean-ci/toolchains/" + abi + "/bin/lean"
    roots = ["JainFirst.Synthetic.M%03d" % i for i in range(110)]
    sources = {m: digest("synthetic source " + m) for m in roots}
    pins = {"source_sha256": sources, "identity": identity, "run_id": 123, "run_attempt": 1,
            "head_sha": "1" * 40, "integration_commit": "2" * 40,
            "workflow_sha": "3" * 40, "artifact_id": 456, "outer_zip_sha256": digest("synthetic ZIP"),
            "outer_zip_bytes": 100}
    inventory, records = {}, []
    for module in roots:
        stem = module.replace(".", "/")
        outputs = {"strict/" + stem + suffix: digest("synthetic output " + stem + suffix)
                   for suffix in audit.FACETS}
        inventory.update({prefix + "/" + p: h for p, h in outputs.items()})
        command = [compiler, "-DwarningAsError=true", "-j1", "-M10000",
                   "-o", fresh + "/" + stem + ".olean", "-i", fresh + "/" + stem + ".ilean",
                   repo + "/" + stem + ".lean"]
        records.append({"module": module, "status": "passed", "exit_code": 0,
                        "inputs_stable": True, "source_sha256": sources[module],
                        "compiler_sha256": identity["compiler_sha256"],
                        "compiler_command": command, "command": [gate, *command[1:]],
                        "outputs_sha256": outputs, "imports_sha256": {}})
    target = fresh + "/JainFirst/Legacy/Dependency.olean"
    trace = fresh + "/JainFirst/Legacy/Dependency.trace"
    borrowed = {p: {"source": repo + "/.lake/build/lib/lean/" + p[len(fresh)+1:],
                    "sha256": digest("synthetic borrowed " + p)} for p in (target, trace)}
    prior = fresh + "/" + roots[0].replace(".", "/") + ".olean"
    prior_private = prior + ".private"
    imports = records[2]["imports_sha256"]
    for p in (prior, prior_private):
        imports[p] = records[0]["outputs_sha256"]["strict/" + p[len(fresh)+1:]]
    imports.update({p: info["sha256"] for p, info in borrowed.items()})
    imports[compiler[:-len("/bin/lean")] + "/lib/lean/Init/Prelude.olean"] = digest("synthetic Init")
    imports[gate[:-len("/bin/lean")] + "/lib/lean/Lean/Elab.olean"] = digest("synthetic Lean")
    package = repo + "/.lake/packages/mathlib/.lake/build/lib/lean"
    imports[package + "/Mathlib/Data/Nat/Basic.olean"] = digest("synthetic Mathlib")
    context = [{"root": package, "kind": "package",
                "qualification": "Synthetic root attribution only; no source acceptance.",
                "evidence_ref": "synthetic fixture", "attribution": "synthetic caller"}]
    plan = {"source_commit": pins["integration_commit"], "source_sha256": sources,
            "roots": roots, "audits": [roots[-1]]}
    marker = {"identity": identity, "source_commit": pins["integration_commit"],
              "files_sha256": inventory,
              "producer": {"GITHUB_SHA": pins["integration_commit"], "GITHUB_RUN_ID": "123",
                           "GITHUB_RUN_ATTEMPT": "1", "GITHUB_WORKFLOW_SHA": pins["workflow_sha"]}}
    data = {"pins": pins, "checkpoint": marker, "prefix": prefix, "plan": plan,
            "results": {"records": records, "audits": plan["audits"]},
            "inherited": {"owned_roots": roots, "inputs_stable": True, "borrowed": borrowed}}
    return data, context, {"repo": repo, "fresh": fresh, "prior": prior,
                           "target": target, "trace": trace, "package": package}


def row(report, path):
    return next(e for e in report["imports"] if e["path"] == path)


def materialize(data, directory):
    """Create original-shaped synthetic metadata, not a receiver execution claim."""
    data = deepcopy(data)
    prefix = data["prefix"]
    summary = {"plan": data["plan"], "identity": data["pins"]["identity"],
               "status": "strict-roots-passed-review-required", "exit_code": 0}
    texts = {}
    for filename, value in (("plan.json", data["plan"]),
                            ("strict-results.json", data["results"]),
                            ("strict-inherited.json", data["inherited"]),
                            ("summary.json", summary)):
        name = prefix + "/" + filename
        raw = (json.dumps(value, sort_keys=True) + "\n").encode()
        texts[name] = raw
        data["checkpoint"]["files_sha256"][name] = hashlib.sha256(raw).hexdigest()
    for name, value in (("checkpoint.json", data["checkpoint"]), ("expected-pins.json", data["pins"])):
        texts[name] = (json.dumps(value, sort_keys=True) + "\n").encode()
    exported = {name: {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
                for name, raw in texts.items()}
    report = {"transport_status": "verified-complete-archive", "mode": "final",
              "receiver_sha256": audit.RECEIVER_SHA256, "exported_files": exported}
    report.update({key: data["pins"][key] for key in
                   ("run_id", "run_attempt", "head_sha", "integration_commit",
                    "outer_zip_sha256", "outer_zip_bytes", "artifact_id")})
    texts["receiver-report.json"] = (json.dumps(report, sort_keys=True) + "\n").encode()
    for name, raw in texts.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)


class ImportJoins(unittest.TestCase):
    def setUp(self):
        self.data, self.context, self.paths = fixture()

    def report(self):
        return audit.audit(self.data, self.context)

    def test_exact_positive_and_bookkeeping_siblings(self):
        report = self.report()
        self.assertEqual(report["structural_join_status"], "consistent")
        self.assertEqual(report["counts"]["fresh_facets"], 660)
        self.assertEqual(report["counts"]["fresh_facets_matching_inventory"], 660)
        self.assertEqual(report["counts"]["classification"],
                         {"borrowed-project": 2, "external": 3, "fresh-planned": 2, "unresolved": 0})
        self.assertEqual(row(report, self.paths["trace"])["kind"], "borrowed-project")
        self.assertEqual(report["proof_acceptance"], "not-assessed")
        self.assertEqual(report["additional_acceptance_policy"], "none")

    def test_no_basename_or_digest_reassignment(self):
        imports = self.data["results"]["records"][2]["imports_sha256"]
        original = self.paths["prior"]
        same_basename = "/unrelated/JainFirst/Synthetic/M000.olean"
        imports[same_basename] = imports[original]
        unregistered = self.paths["fresh"] + "/JainFirst/Other/M000.olean"
        imports[unregistered] = imports[original]
        report = self.report()
        self.assertEqual(row(report, same_basename)["reasons"], ["unmatched-original-path"])
        self.assertEqual(row(report, unregistered)["reasons"], ["unregistered-fresh-path"])

    def test_fresh_hash_inventory_and_predecessor(self):
        path = self.paths["prior"]
        mutations = [
            ("fresh-import-output-hash-mismatch",
             lambda d: d["results"]["records"][2]["imports_sha256"].__setitem__(path, "0" * 64)),
            ("fresh-output-inventory-hash-mismatch",
             lambda d: d["checkpoint"]["files_sha256"].__setitem__(
                 d["prefix"] + "/strict/JainFirst/Synthetic/M000.olean", "0" * 64)),
            ("fresh-output-not-from-earlier-passed-record",
             lambda d: d["results"]["records"][0]["imports_sha256"].__setitem__(
                 path, d["results"]["records"][2]["imports_sha256"][path])),
        ]
        for reason, mutate in mutations:
            with self.subTest(reason=reason):
                self.data, self.context, self.paths = fixture()
                mutate(self.data)
                report = self.report()
                self.assertTrue(any(reason in e["reasons"] for e in report["imports"]))
                self.assertEqual(report["structural_join_status"], "unresolved")

    def test_borrowed_exact_source_and_hash(self):
        target = self.paths["target"]
        for field, value, reason in (
            ("source", self.paths["repo"] + "/.lake/build/lib/lean/JainFirst/Other/Dependency.olean",
             "borrowed-original-source-path-mismatch"),
            ("sha256", "0" * 64, "borrowed-import-hash-mismatch"),
        ):
            with self.subTest(field=field):
                self.data, self.context, self.paths = fixture()
                self.data["inherited"]["borrowed"][target][field] = value
                self.assertIn(reason, row(self.report(), target)["reasons"])

    def test_planned_family_overlap_and_full_parent_rule(self):
        for relative, forbidden in (
            ("JainFirst/Synthetic/M000.trace", True),
            ("JainFirst/Synthetic/M000.olean.private.extra", True),
            ("JainFirst/Synthetic/M000Extra.trace", False),
            ("JainFirst/Synthetic/M000/Child.olean", False),
        ):
            with self.subTest(relative=relative):
                self.data, self.context, self.paths = fixture()
                target = self.paths["fresh"] + "/" + relative
                value = {"source": self.paths["repo"] + "/.lake/build/lib/lean/" + relative,
                         "sha256": digest("synthetic family")}
                self.data["inherited"]["borrowed"][target] = value
                self.data["results"]["records"][2]["imports_sha256"][target] = value["sha256"]
                result = row(self.report(), target)
                self.assertEqual("borrowed-planned-module-family" in result["reasons"], forbidden)
        path = self.paths["prior"]
        self.data["inherited"]["borrowed"][path] = {
            "source": self.paths["repo"] + "/.lake/build/lib/lean/JainFirst/Synthetic/M000.olean",
            "sha256": self.data["results"]["records"][2]["imports_sha256"][path]}
        self.assertIn("fresh-borrowed-overlap", row(self.report(), path)["reasons"])

    def test_borrowed_bodies_are_not_required_or_silently_reassigned(self):
        self.assertEqual(self.report()["counts"]["borrowed_records_with_structural_issues"], 0)
        target = self.paths["target"]
        key = self.data["prefix"] + "/strict/" + target[len(self.paths["fresh"])+1:]
        self.data["checkpoint"]["files_sha256"][key] = self.data["inherited"]["borrowed"][target]["sha256"]
        self.assertIn("borrowed-strict-path-unexpectedly-packed", row(self.report(), target)["reasons"])

    def test_project_bypass_unknown_and_path_aliases(self):
        imports = self.data["results"]["records"][2]["imports_sha256"]
        paths = [
            (self.paths["repo"] + "/.lake/build/lib/lean/JainFirst/Legacy/Dependency.olean",
             "project-import-outside-fresh-namespace"),
            (self.paths["fresh"] + "/JainFirst/Synthetic/../Synthetic/M000.olean",
             "noncanonical-original-import-path"),
            (self.paths["fresh"] + "//JainFirst/Synthetic/M000.olean",
             "noncanonical-original-import-path"),
            ("/unknown/root/Init.olean", "unmatched-original-path"),
            (self.paths["package"] + "/JainFirst/Unexpected.olean", "project-import-outside-fresh-namespace"),
        ]
        for path, _ in paths:
            imports[path] = digest("identical arbitrary bytes")
        report = self.report()
        for path, reason in paths:
            self.assertIn(reason, row(report, path)["reasons"])

    def test_external_context_ambiguity_and_nonacceptance(self):
        self.context.append({**self.context[0], "root": self.paths["package"] + "/Mathlib"})
        path = self.paths["package"] + "/Mathlib/Data/Nat/Basic.olean"
        self.assertIn("ambiguous-external-root-context", row(self.report(), path)["reasons"])
        self.context[-1]["root"] = self.paths["repo"]
        with self.assertRaises(audit.InvalidInput):
            self.report()

    def test_scope_outputs_and_gate_shape(self):
        mutations = [
            lambda d: d["results"]["records"].pop(),
            lambda d: d["results"]["records"][0]["outputs_sha256"].pop(
                "strict/JainFirst/Synthetic/M000.ir.sig"),
            lambda d: d["results"]["records"][0]["command"].__setitem__(1, "-DwarningAsError=false"),
            lambda d: d["results"]["records"][0]["compiler_command"].__setitem__(
                -1, "/wrong/JainFirst/Synthetic/M000.lean"),
            lambda d: d["results"]["records"][0].__setitem__("compiler_sha256", "0" * 64),
        ]
        for index, mutate in enumerate(mutations):
            with self.subTest(mutation=index):
                data = deepcopy(self.data)
                mutate(data)
                with self.assertRaises(audit.InvalidInput):
                    audit.audit(data, self.context)

    def test_lossless_metadata_numbers_and_duplicate_keys(self):
        value = audit.decode(b'{"n":18446744073709551615,"neg":-9007199254740993,"fraction":0.1234567890123456789}')
        self.assertEqual(value["n"], 18446744073709551615)
        self.assertEqual(value["neg"], -9007199254740993)
        self.assertEqual(value["fraction"], Decimal("0.1234567890123456789"))
        with self.assertRaises(audit.InvalidInput):
            audit.decode(b'{"sha256":"a","sha256":"b"}')
        with self.assertRaises(audit.InvalidInput):
            audit.decode(b'{"n":NaN}')

    def test_loader_original_byte_bindings_and_cli(self):
        with tempfile.TemporaryDirectory(prefix="import-join-synthetic-") as tmp:
            base = Path(tmp) / "received"
            base.mkdir()
            materialize(self.data, base)
            loaded = audit.load_received(base)
            report = audit.audit(loaded, self.context)
            self.assertEqual(report["counts"]["imports"], 7)
            output = Path(tmp) / "report.json"
            self.assertEqual(audit.main(["--received", str(base), "--output", str(output)]), 0)
            # Without supplied package context the package path remains unresolved.
            written = json.loads(output.read_text())
            self.assertEqual(written["counts"]["classification"]["unresolved"], 1)
            self.assertEqual(written["proof_acceptance"], "not-assessed")
            self.assertEqual(audit.main(["--received", str(base), "--output", str(output)]), 2)
            metadata = base / self.data["prefix"] / "strict-results.json"
            metadata.write_bytes(metadata.read_bytes() + b" ")
            with self.assertRaises(audit.InvalidInput):
                audit.load_received(base)


if __name__ == "__main__":
    unittest.main(verbosity=2)
