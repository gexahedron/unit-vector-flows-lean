#!/usr/bin/env python3
"""Local synthetic regression tests for the four disabled blueprint controls.

No Lean, real blueprint, remote API, Git write, or push is used.  The committed
templates remain disabled.  Synthetic admission fixtures are confined to a
temporary directory, and every Git transport in those fixtures is mocked.
"""
from __future__ import annotations

from collections import Counter
import copy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
PREFIX = "tools/lean/relative_parameter_fredholm_"
SCRIPT_PATHS = {name: PREFIX + name + "_23c584.py" for name in
                ("compare", "materialize", "prepare_publication", "publish")}
TEMPLATE = "ci/lean/relative-parameter-fredholm-publication-23c584.template.json"
NATIVE_TEMPLATE = "ci/lean/relative-parameter-fredholm-native-publication-23c584.template.json"
SOURCE_BYTES = {name: (ROOT / path).read_bytes() for name, path in SCRIPT_PATHS.items()}
TEMPLATE_BYTES = (ROOT / TEMPLATE).read_bytes()
NATIVE_TEMPLATE_BYTES = (ROOT / NATIVE_TEMPLATE).read_bytes()


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


MODULES = {name: load_module("blueprint_test_" + name, ROOT / path)
           for name, path in SCRIPT_PATHS.items()}
C = MODULES["compare"]


class Fixture:
    """Complete three-node page and 43-root synthetic admission fixture."""

    def __init__(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="fredholm-blueprint-fixture-")
        self.root = Path(self.tmp.name)
        self.repo = self.root / "checkout"
        self.repo.mkdir()
        for name, path in SCRIPT_PATHS.items():
            self.write(path, SOURCE_BYTES[name])
        self.c = load_module("fixture_compare_" + self.repo.name,
                             self.repo / SCRIPT_PATHS["compare"])
        self.request_path = self.root / "synthetic-request.json"
        self.proof, self.workflow, self.base, self.seed, self.review = [x * 40 for x in "abcde"]
        self.manifest_path = "ci/lean/contributions/relative-parameter-fredholm-23c584.json"
        self.changed = sorted(C.CHANGED_EXISTING_SOURCES)
        self.manifest = {
            "action": C.TARGET,
            "roots": [p[:-5].replace("/", ".") for p in self.changed]
                     + ["JainFirst.TestSource" + str(i) for i in range(35)],
            "audits": ["JainFirst.TestAudit" + str(i) for i in range(6)],
        }
        self.owned = {n.replace(".", "/") + ".lean"
                      for n in self.manifest["roots"] + self.manifest["audits"]}
        for path in self.owned:
            self.write(path, ("-- synthetic fixture, not a proof: " + path + "\n").encode())
        self.write(self.manifest_path, C.encoded(self.manifest))
        self.old_sources = {p: ("-- previous synthetic source: " + p + "\n").encode()
                            for p in self.changed}
        self.inventory = {"files": {p: {"sha256": C.sha(self.read(p)),
                                       "git_blob": C.blob(self.read(p))}
                                    for p in sorted(self.owned)}}
        self.before = {"meta": {"fixture": True}, "nodes": [
            self.node("prerequisite", "proved", [], [self.changed[1]]),
            self.node(C.TARGET, "open", ["prerequisite"], [self.changed[0]]),
            self.node("downstream", "open", [C.TARGET], []),
        ]}
        original = C.nodes(self.before)[C.TARGET]
        self.target = copy.deepcopy(original)
        self.target.update(status="proved", evidence="Synthetic fixture only.")
        self.target["files"].append("JainFirst/TestSource0.lean")
        self.after = C.replace_target(self.before, self.target)
        self.before_review = {"nodeSha256": C.node_digest(original),
                              "reviewBasis": ["retained prior synthetic review"],
                              "sourceChecks": [{"prior": True}]}
        self.target_review = copy.deepcopy(self.before_review)
        self.target_review["nodeSha256"] = C.node_digest(self.target)
        self.target_review["reviewBasis"].append("synthetic extension")
        self.target_review["sourceChecks"].append({"path": "JainFirst/TestSource0.lean",
            "declaration": "synthetic_head", "materialHypotheses": "synthetic assumptions"})
        self.approved = {"target": self.target, "targetReview": self.target_review,
                         "catalogueEvidence": {"fixture": True},
                         "auditEvidence": {"fixture": True}, "evidenceFiles": {}}
        current_records = [
            {"path": self.changed[0], "sourceSha256": C.sha(self.old_sources[self.changed[0]]),
             "gitBlob": C.blob(self.old_sources[self.changed[0]]), "activeSupport": ["prior-target"]},
            {"path": self.changed[1], "sourceSha256": C.sha(self.old_sources[self.changed[1]]),
             "activeSupport": []},
            {"path": "JainFirst/TestSource0.lean",
             "sourceSha256": C.sha(self.read("JainFirst/TestSource0.lean")), "activeSupport": []},
        ]
        self.catalogue_before = dict(copy.deepcopy(self.before), sourceEvidence={
            "peer": "retained",
            "currentPacket": {"current": True, "sourceCommit": self.base,
                              "strictGate": {"run": 42}, "records": current_records},
            "historicalPacket": {"current": False, "sourceCommit": self.base,
                                 "records": copy.deepcopy(current_records)},
            "currentWithoutRecords": {"current": True, "source": "retained"},
        })
        self.catalogue_after = C.replace_target(self.catalogue_before, self.target)
        expected_records = self.catalogue_after["sourceEvidence"]["currentPacket"]["records"]
        expected_records[0].update(sourceSha256=C.sha(self.read(self.changed[0])),
                                   gitBlob=C.blob(self.read(self.changed[0])))
        expected_records[1]["sourceSha256"] = C.sha(self.read(self.changed[1]))
        self.catalogue_after["sourceEvidence"][C.OWN_KEY] = self.approved["catalogueEvidence"]
        self.audit_before = {"activeContracts": {C.TARGET: self.before_review,
                                                "peer": {"unchanged": True}},
            "sourceSha256": {p: C.sha(v) for p, v in self.old_sources.items()},
            "statusCounts": dict(Counter(n["status"] for n in self.before["nodes"]))}
        self.audit_after = copy.deepcopy(self.audit_before)
        self.audit_after["activeContracts"][C.TARGET] = self.target_review
        self.audit_after["sourceSha256"].update({p: C.sha(self.read(p)) for p in self.changed})
        self.audit_after["statusCounts"] = dict(Counter(n["status"] for n in self.after["nodes"]))
        self.audit_after[C.OWN_KEY] = self.approved["auditEvidence"]
        self.template = ("<html><header>Project title\n<!--BLUEPRINT_LEGEND--></header>"
                         "<main><!--BLUEPRINT_DAG--></main><script>const data = /*BLUEPRINT_DATA*/;\n"
                         "const nodes = data.nodes;</script></html>\n").encode()
        self.write("blueprint/template.html", self.template)
        self.write("blueprint/build.py", b"# synthetic builder; never executed\n")
        for path in C.FROZEN:
            self.write(path, C.encoded({"frozen": path, "position": [12, 34]}))
        old_svg = self.make_svg(self.before)
        self.old = {C.MILESTONES: C.encoded(self.before),
                    C.CATALOGUE: C.encoded(self.catalogue_before),
                    C.AUDIT: C.encoded(self.audit_before), C.SVG: old_svg}
        old_payload = self.make_payload(self.before, self.old[C.MILESTONES], old=True)
        self.old[C.PAGE] = C.render(self.template.decode(), old_payload, old_svg.decode())
        layout_before = {"counts": {"nodes": 3, "edges": 1, "panels": 1},
            "issues": {}, "issue_counts": {}, "endpoint_maxima": {"start_gap": 0.001},
            "route_sharing": {"opposing_edge_pairs": 0},
            "files": {"milestones.json": C.sha(self.old[C.MILESTONES]),
                      "layout_areas.json": C.sha(self.read("blueprint/layout_areas.json")),
                      "dependency_graph.svg": C.sha(old_svg)}}
        self.old[C.LAYOUT_AUDIT] = (json.dumps(layout_before, indent=2) + "\n").encode()
        new_svg = C.expected_svg(old_svg, self.before, self.after)[0]
        new_raw = C.encoded(self.after)
        self.new = {C.MILESTONES: new_raw, C.CATALOGUE: C.encoded(self.catalogue_after),
                    C.AUDIT: C.encoded(self.audit_after), C.SVG: new_svg,
                    C.PAGE: C.render(self.template.decode(),
                                    self.make_payload(self.after, new_raw), new_svg.decode())}
        layout_after = copy.deepcopy(layout_before)
        layout_after["files"] = {"milestones.json": C.sha(new_raw),
            "layout_areas.json": C.sha(self.read("blueprint/layout_areas.json")),
            "dependency_graph.svg": C.sha(new_svg)}
        self.new[C.LAYOUT_AUDIT] = (json.dumps(layout_after, indent=2) + "\n").encode()
        self.old.update({p: self.read(p) for p in C.FROZEN | {"blueprint/template.html", "blueprint/build.py"}})
        self.old.update(self.old_sources)
        for path, raw in self.new.items():
            self.write(path, raw)
        self.request = json.loads(TEMPLATE_BYTES)
        self.request.update(enabled=True, publication_base_commit=self.base,
                            expected_publication_branch_head=self.seed)
        accepted = self.request["accepted"]
        accepted.update(proof_source_commit=self.proof, workflow_commit=self.workflow,
            workflow_path=".github/workflows/synthetic.yml", workflow_run_id=1,
            workflow_run_attempt=1, workflow_job_id=2,
            contribution_manifest_git_blob=C.blob(self.read(self.manifest_path)))
        accepted["artifact"] = {"id": 3, "name": "synthetic", "bytes": 1,
            "digest": "sha256:" + "1" * 64, "producer_run_id": 1, "producer_run_attempt": 1}
        self.plan = {"action": C.TARGET, "roots": self.manifest["roots"] + self.manifest["audits"],
                     "audits": self.manifest["audits"], "source_commit": self.workflow,
                     "whole_project": False, "base": None, "comparison_base": None}
        accepted["proof_source_inventory"] = self.reference("inventory", self.inventory)
        accepted["fresh_plan"] = self.reference("plan", self.plan)
        self.summary = {"status": "strict-roots-passed-review-required", "exit_code": 0,
                        "acceptance": "none", "plan": self.plan}
        accepted["fresh_summary"] = dict(self.reference("summary", self.summary),
                                         required_acceptance_fields={"exit_code": 0})
        accepted["axiom_inventory"] = self.reference("axioms", {"fixture": True})
        for key in ("evidence_recovery", "independent_original_contract_review", "independent_evidence_review"):
            accepted[key] = dict(self.reference(key, {"fixture": True}), source_commit=self.review)
        metadata = self.request["metadata"]
        metadata.update(target_before_reviewed_action_digest=C.node_digest(original),
            approved_target_delta=self.reference("delta", self.approved),
            frozen_preimage_sha256={p: C.sha(self.old[p]) for p in C.FROZEN},
            metadata_preimage_sha256={p: C.sha(self.old[p]) for p in C.CORE},
            approved_new_source_fingerprints={},
            approved_existing_source_fingerprint_updates={p: {"before": C.sha(self.old_sources[p]),
                "after": C.sha(self.read(p))} for p in self.changed},
            exact_allowed_changed_paths=sorted(C.CORE))
        for key, path in (("complete_page_comparator", SCRIPT_PATHS["compare"]),
                          ("materializer", SCRIPT_PATHS["materialize"]), ("builder", "blueprint/build.py")):
            metadata[key] = {"path": path, "sha256": C.sha(self.read(path)), "git_blob": C.blob(self.read(path))}
        self.snapshot = {str(p.relative_to(self.repo)): p.read_bytes()
                         for p in self.repo.rglob("*") if p.is_file()}
        self.write_request()

    def close(self):
        self.tmp.cleanup()

    def write(self, name, raw):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def read(self, name):
        return (self.repo / name).read_bytes()

    def reference(self, name, data):
        path = C.EVIDENCE_PREFIX + "synthetic-test/" + name + ".json"
        raw = C.encoded(data)
        self.write(path, raw)
        return {"path": path, "sha256": C.sha(raw)}

    def write_request(self):
        raw = C.encoded(self.request)
        self.request_path.write_bytes(raw)
        return C.sha(raw)

    @staticmethod
    def node(key, status, needs, files):
        return {"id": key, "title": key, "paperLabel": "synthetic",
                "status": status, "needs": needs, "files": files,
                "evidence": "prior fixture", "statement": "retained statement",
                "hypotheses": ["retained hypothesis"], "witnesses": ["retained witness"]}

    def make_payload(self, data, raw, old=False):
        result = copy.deepcopy(data)
        result["meta"].update(generated="2026-12-10T00:00:00+00:00", source_digest=C.sha(raw))
        for node in result["nodes"]:
            node.update(mathReferences=[], mathContext="", mathReferenceNote="")
            node["sources"] = [{"path": p, "sha256": C.sha(self.old_sources[p] if old else self.read(p))}
                               for p in node["files"]]
        return result

    @staticmethod
    def make_svg(data):
        ns = "{" + C.SVG_NS + "}"
        root = ET.Element(ns + "svg", {"viewBox": "0 0 300 400"})
        panel = ET.SubElement(root, ns + "g", {"class": "proof-panel", "id": "panel-fixture",
                                               "data-complete": "false"})
        ET.SubElement(panel, ns + "rect", {"x": "0", "y": "0", "width": "200", "height": "350"})
        edge = ET.SubElement(root, ns + "g", {"class": "edge", "id": "original-arrow"})
        ET.SubElement(edge, ns + "path", {"d": "M10,20 L30,40", "stroke": "#555"})
        by_id = C.nodes(data)
        for index, node in enumerate(data["nodes"]):
            ready = C.ready(node, by_id)
            group = ET.SubElement(root, ns + "g", {"class": "node", "id": "node-" + node["id"],
                         "data-inputs-formalized": str(ready).lower(), "transform": f"translate(0,{index * 100})"})
            title = f'{node["title"]} — {C.LABELS[node["status"]]} · {node["paperLabel"]}'
            if ready:
                title += " · All inputs Formalized"
            link = ET.SubElement(group, ns + "a", {"{" + C.XLINK_NS + "}title": title})
            fill, stroke = C.COLORS[node["status"]]
            ET.SubElement(link, ns + "ellipse", {"cx": "20", "cy": "30", "rx": "10", "ry": "5",
                "fill": fill, "stroke": "#263341" if ready else stroke,
                "stroke-width": "3" if ready else "1"})
        return (ET.tostring(root, encoding="unicode") + "\n").encode()

    def git(self, repo, *args):
        assert repo == self.repo
        if args == ("rev-parse", "HEAD"):
            return (self.seed + "\n").encode()
        if args[0] == "show":
            commit, path = args[1].split(":", 1)
            if commit == self.base:
                return self.old[path]
            assert commit in {self.proof, self.review}
            return self.snapshot[path]
        if args[:2] == ("merge-base", "--is-ancestor"):
            assert args[2] in {self.base, self.proof} and args[3] == self.seed
            return b""
        if args == ("diff", "--cached", "--no-ext-diff", "--name-only", "-z"):
            return b""
        if args == ("diff", "HEAD", "--no-ext-diff", "--name-only", "-z"):
            return ("\0".join(sorted(C.CORE)) + "\0").encode()
        if args == ("diff", "--name-only", "--no-ext-diff", self.base, "--", "blueprint"):
            return ("\n".join(sorted(C.CORE)) + "\n").encode()
        raise AssertionError("Unexpected Git operation: " + repr(args))

    def admit(self):
        with mock.patch.object(self.c, "git", side_effect=self.git), \
             mock.patch.object(self.c.subprocess, "run", side_effect=AssertionError("No subprocess allowed")):
            return self.c.admit_request(self.repo, self.request_path, self.write_request())

    def rebind(self, catalogue=None, inventory=None):
        with mock.patch.object(self.c, "git", side_effect=self.git), \
             mock.patch.object(self.c.subprocess, "run", side_effect=AssertionError("No subprocess allowed")):
            return self.c.rebind_current_source_records(
                self.repo, self.catalogue_before if catalogue is None else catalogue,
                self.request["metadata"]["approved_existing_source_fingerprint_updates"],
                self.inventory if inventory is None else inventory, self.base)

    def compare(self):
        with mock.patch.object(self.c, "git", side_effect=self.git), \
             mock.patch.object(self.c.subprocess, "run", side_effect=AssertionError("No subprocess allowed")):
            return self.c.compare(self.repo, self.request_path, self.write_request())


class DisabledAndParsingTests(unittest.TestCase):
    def disabled(self, name):
        module = MODULES[name]
        with tempfile.TemporaryDirectory(prefix="fredholm-disabled-test-") as tmp:
            base = Path(tmp)
            request = base / "request.json"
            request.write_bytes(NATIVE_TEMPLATE_BYTES if name == "publish" else TEMPLATE_BYTES)
            output = base / "output"
            args = ["test", "--request", str(request), "--request-sha256", C.sha(request.read_bytes())]
            if name != "publish":
                args += ["--repository", str(ROOT)]
            args += ["--output-dir" if name == "materialize" else "--output", str(output)]
            with mock.patch.object(sys, "argv", args), \
                 mock.patch.object(module.subprocess, "run", side_effect=AssertionError("No child process allowed")):
                with self.assertRaisesRegex(ValueError, "disabled"):
                    module.main()
            self.assertFalse(output.exists())
            self.assertEqual(json.loads(request.read_bytes())["enabled"], False)

    def test_comparator_disabled_before_effects(self):
        self.disabled("compare")

    def test_materializer_disabled_before_effects(self):
        self.disabled("materialize")

    def test_preparer_disabled_before_effects(self):
        self.disabled("prepare_publication")

    def test_publisher_disabled_before_effects(self):
        self.disabled("publish")

    def test_duplicate_json_keys_rejected_by_all_four(self):
        for name, module in MODULES.items():
            with self.subTest(script=name), self.assertRaisesRegex(ValueError, "Duplicate JSON key"):
                json.loads('{"enabled":false,"enabled":true}', object_pairs_hook=module.unique)

    def test_noncanonical_paths_rejected(self):
        for name in ("compare", "prepare_publication", "publish"):
            for path in ("../escape", "/absolute", "a/../b", "a//b", "./a", ""):
                with self.subTest(script=name, path=path), self.assertRaises(ValueError):
                    MODULES[name].relative(path)

    def test_symlinks_rejected_by_all_four(self):
        with tempfile.TemporaryDirectory(prefix="fredholm-link-test-") as tmp:
            root = Path(tmp)
            (root / "real").write_bytes(b"fixture")
            (root / "link").symlink_to(root / "real")
            for name, module in MODULES.items():
                with self.subTest(script=name), self.assertRaises(ValueError):
                    module.regular(root / "link")

    def test_committed_templates_remain_disabled(self):
        self.assertIs(json.loads(TEMPLATE_BYTES)["enabled"], False)
        self.assertIs(json.loads(NATIVE_TEMPLATE_BYTES)["enabled"], False)
        self.assertEqual(json.loads(TEMPLATE_BYTES)["accepted"]["expected_total_roots"], 43)
        self.assertEqual(json.loads(TEMPLATE_BYTES)["accepted"]["expected_implementation_roots"], 37)

    def test_fixed_whitelist_is_exact_two_paths(self):
        self.assertEqual(C.CHANGED_EXISTING_SOURCES, frozenset({
            "JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean",
            "JainFirst/Unconditional/ContinuationIdentityFace/Selected.lean"}))

    def test_native_disabled_template_pins_actual_publisher(self):
        request = json.loads(NATIVE_TEMPLATE_BYTES)
        self.assertEqual(request["publisher_sha256"], C.sha(SOURCE_BYTES["publish"]))
        self.assertEqual(request["publisher_git_blob"], C.blob(SOURCE_BYTES["publish"]))


class AdmissionAndCompleteComparisonTests(unittest.TestCase):
    def setUp(self):
        self.f = Fixture()
        self.addCleanup(self.f.close)

    def test_exact_43_root_admission(self):
        request, owned, inventory = self.f.admit()
        self.assertEqual(len(owned), 43)
        self.assertEqual(len(request["accepted"]["fresh_summary"]["required_acceptance_fields"]), 1)
        self.assertEqual(set(inventory["files"]), owned)

    def test_old_42_root_scope_rejected(self):
        self.f.request["accepted"].update(expected_implementation_roots=36, expected_total_roots=42)
        with self.assertRaisesRegex(ValueError, "Wrong accepted root scope"):
            self.f.admit()

    def test_wrong_audit_scope_rejected(self):
        self.f.request["accepted"]["expected_audit_roots"] = 5
        with self.assertRaisesRegex(ValueError, "Wrong accepted root scope"):
            self.f.admit()

    def test_duplicate_manifest_root_rejected(self):
        self.f.manifest["roots"][-1] = self.f.manifest["roots"][0]
        raw = C.encoded(self.f.manifest)
        self.f.write(self.f.manifest_path, raw)
        self.f.snapshot[self.f.manifest_path] = raw
        self.f.request["accepted"]["contribution_manifest_git_blob"] = C.blob(raw)
        with self.assertRaisesRegex(ValueError, "Wrong contribution contents"):
            self.f.admit()

    def test_incomplete_owned_inventory_rejected(self):
        self.f.inventory["files"].pop(self.f.changed[0])
        self.f.request["accepted"]["proof_source_inventory"] = self.f.reference("inventory", self.f.inventory)
        with self.assertRaisesRegex(ValueError, "omits a root"):
            self.f.admit()

    def test_complete_comparison_accepts_both_exact_fingerprint_updates(self):
        result = self.f.compare()
        self.assertEqual(result["owned_root_count"], 43)
        self.assertEqual(result["approved_existing_source_updates"], self.f.changed)
        self.assertEqual(result["changed_svg_node_styles"], sorted([C.TARGET, "downstream"]))
        self.assertTrue(result["complete_html_compared"] and result["complete_svg_compared"])
        self.assertTrue(result["layout_audit_preserved_except_exact_file_hashes"])
        self.assertEqual(result["candidate_layout_audit_sha256"], C.sha(self.f.read(C.LAYOUT_AUDIT)))
        self.assertFalse(result["mathematical_acceptance_granted"] or result["repository_mutation"])

    def test_third_existing_fingerprint_update_rejected(self):
        self.f.request["metadata"]["approved_existing_source_fingerprint_updates"]["JainFirst/Peer.lean"] = {
            "before": "0" * 64, "after": "1" * 64}
        with self.assertRaisesRegex(ValueError, "Unapproved existing source-hash change"):
            self.f.compare()

    def test_selected_fingerprint_still_requires_exact_new_hash(self):
        path = "JainFirst/Unconditional/ContinuationIdentityFace/Selected.lean"
        self.f.request["metadata"]["approved_existing_source_fingerprint_updates"][path]["after"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Existing owned source update is not exactly bound"):
            self.f.compare()

    def test_selected_fingerprint_still_requires_exact_preimage(self):
        self.f.request["metadata"]["approved_existing_source_fingerprint_updates"][self.f.changed[0]]["before"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Existing owned source update is not exactly bound"):
            self.f.compare()

    def test_current_records_rebind_only_three_existing_identity_values(self):
        before = copy.deepcopy(self.f.catalogue_before)
        expected = copy.deepcopy(before)
        records = expected["sourceEvidence"]["currentPacket"]["records"]
        records[0]["sourceSha256"] = C.sha(self.f.read(self.f.changed[0]))
        records[0]["gitBlob"] = C.blob(self.f.read(self.f.changed[0]))
        records[1]["sourceSha256"] = C.sha(self.f.read(self.f.changed[1]))
        self.assertEqual(self.f.rebind(), expected)
        self.assertEqual(self.f.catalogue_before, before)
        self.assertNotIn("gitBlob", records[1])

    def test_current_record_sha_preimage_rejected(self):
        bad = copy.deepcopy(self.f.catalogue_before)
        bad["sourceEvidence"]["currentPacket"]["records"][1]["sourceSha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "Current catalogue source fingerprint preimage"):
            self.f.rebind(bad)

    def test_current_record_git_blob_preimage_rejected(self):
        bad = copy.deepcopy(self.f.catalogue_before)
        bad["sourceEvidence"]["currentPacket"]["records"][0]["gitBlob"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "Current catalogue Git blob preimage"):
            self.f.rebind(bad)

    def test_current_record_accepted_git_blob_mismatch_rejected(self):
        bad = copy.deepcopy(self.f.inventory)
        bad["files"][self.f.changed[0]]["git_blob"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "Existing owned source update is not exactly bound"):
            self.f.rebind(inventory=bad)

    def test_current_record_missing_or_duplicate_rejected(self):
        for change in ("missing", "duplicate", "not-current"):
            with self.subTest(change=change):
                bad = copy.deepcopy(self.f.catalogue_before)
                packet = bad["sourceEvidence"]["currentPacket"]
                if change == "missing":
                    packet["records"].pop(0)
                elif change == "duplicate":
                    packet["records"].append(copy.deepcopy(packet["records"][0]))
                else:
                    packet["current"] = False
                with self.assertRaisesRegex(ValueError, "Current catalogue source record is missing or duplicated"):
                    self.f.rebind(bad)

    def test_current_rebind_rejects_collateral_catalogue_changes(self):
        for change in ("historical", "provenance", "activeSupport", "peer-record"):
            with self.subTest(change=change):
                bad = copy.deepcopy(self.f.catalogue_after)
                packets = bad["sourceEvidence"]
                if change == "historical":
                    packets["historicalPacket"]["records"][0]["sourceSha256"] = "0" * 64
                elif change == "provenance":
                    packets["currentPacket"]["strictGate"]["run"] = 43
                elif change == "activeSupport":
                    packets["currentPacket"]["records"][1]["activeSupport"] = [C.TARGET]
                else:
                    packets["currentPacket"]["records"][2]["sourceSha256"] = "0" * 64
                self.f.write(C.CATALOGUE, C.encoded(bad))
                with self.assertRaisesRegex(ValueError, "Peer catalogue data changed"):
                    self.f.compare()

    def test_current_rebind_rejects_stale_candidate_or_added_git_field(self):
        for change in ("stale", "added-field"):
            with self.subTest(change=change):
                bad = copy.deepcopy(self.f.catalogue_after)
                record = bad["sourceEvidence"]["currentPacket"]["records"][1]
                if change == "stale":
                    record["sourceSha256"] = C.sha(self.f.old_sources[self.f.changed[1]])
                else:
                    record["gitBlob"] = C.blob(self.f.read(self.f.changed[1]))
                self.f.write(C.CATALOGUE, C.encoded(bad))
                with self.assertRaisesRegex(ValueError, "Peer catalogue data changed"):
                    self.f.compare()

    def test_peer_contract_change_rejected(self):
        bad = copy.deepcopy(self.f.after)
        bad["nodes"][0]["statement"] = "changed peer statement"
        self.f.write(C.MILESTONES, C.encoded(bad))
        with self.assertRaisesRegex(ValueError, "Unrelated milestone or metadata changed"):
            self.f.compare()

    def test_target_hypothesis_change_rejected(self):
        self.f.approved["target"]["hypotheses"] = ["new hypothesis"]
        self.f.request["metadata"]["approved_target_delta"] = self.f.reference("delta", self.f.approved)
        with self.assertRaisesRegex(ValueError, "Target statement, hypotheses, witnesses or needs changed"):
            self.f.compare()

    def test_frozen_position_change_rejected(self):
        self.f.write("blueprint/frozen_layout.json", b"changed position\n")
        with self.assertRaisesRegex(ValueError, "Frozen layout or structure changed"):
            self.f.compare()

    def test_arrow_geometry_change_rejected(self):
        self.f.write(C.SVG, self.f.read(C.SVG).replace(b"M10,20 L30,40", b"M10,20 L31,40"))
        with self.assertRaisesRegex(ValueError, "Complete SVG changed"):
            self.f.compare()

    def test_complete_html_extra_footer_rejected(self):
        self.f.write(C.PAGE, self.f.read(C.PAGE) + b"<footer>unreviewed</footer>\n")
        with self.assertRaisesRegex(ValueError, "Complete HTML changed"):
            self.f.compare()

    def test_unapproved_peer_generated_source_hash_rejected(self):
        data = C.payload(self.f.read(C.PAGE))
        data["nodes"][0]["sources"][0]["sha256"] = "0" * 64
        self.f.write(C.PAGE, C.render(self.f.template.decode(), data, self.f.read(C.SVG).decode()))
        with self.assertRaisesRegex(ValueError, "Complete embedded payload"):
            self.f.compare()

    def test_peer_audit_review_change_rejected(self):
        data = copy.deepcopy(self.f.audit_after)
        data["activeContracts"]["peer"]["unchanged"] = False
        self.f.write(C.AUDIT, C.encoded(data))
        with self.assertRaisesRegex(ValueError, "Peer review, fingerprint or audit metadata changed"):
            self.f.compare()

    def test_duplicate_svg_node_rejected(self):
        svg = ET.fromstring(self.f.old[C.SVG])
        group = next(g for g in svg if g.get("class") == "node")
        svg.append(copy.deepcopy(group))
        raw = (ET.tostring(svg, encoding="unicode") + "\n").encode()
        with self.assertRaisesRegex(ValueError, "SVG node inventory differs"):
            C.expected_svg(raw, self.f.before, self.f.after)

    def test_stale_original_ready_border_rejected(self):
        raw = self.f.old[C.SVG].replace(b'data-inputs-formalized="true"', b'data-inputs-formalized="false"', 1)
        with self.assertRaisesRegex(ValueError, "Original ready border is stale"):
            C.expected_svg(raw, self.f.before, self.f.after)

    def test_peer_status_change_rejected_by_svg(self):
        after = copy.deepcopy(self.f.after)
        after["nodes"][0]["status"] = "conditional"
        with self.assertRaisesRegex(ValueError, "Unexpected status or ready-border change"):
            C.expected_svg(self.f.old[C.SVG], self.f.before, after)

    def test_embedded_payload_requires_unique_marker(self):
        with self.assertRaisesRegex(ValueError, "Expected one complete embedded payload"):
            C.payload(self.f.new[C.PAGE] + b"const data = {}")

    def test_embedded_payload_rejects_non_utc_timestamp(self):
        with self.assertRaisesRegex(ValueError, "explicit UTC"):
            C.payload(self.f.new[C.PAGE].replace(b"2026-12-10T00:00:00+00:00", b"2026-12-10T00:00:00+01:00"))

    def test_embedded_payload_rejects_truncated_boundary(self):
        with self.assertRaisesRegex(ValueError, "Unexpected payload boundary"):
            C.payload(self.f.new[C.PAGE].replace(b";\nconst nodes = ", b";\nconst other = "))

    def test_layout_audit_geometry_change_rejected(self):
        data = json.loads(self.f.read(C.LAYOUT_AUDIT))
        data["endpoint_maxima"]["start_gap"] = 0.002
        self.f.write(C.LAYOUT_AUDIT, C.encoded(data))
        with self.assertRaisesRegex(ValueError, "Layout audit changed beyond"):
            self.f.compare()

    def test_layout_audit_stale_file_hash_rejected(self):
        data = json.loads(self.f.read(C.LAYOUT_AUDIT))
        data["files"]["dependency_graph.svg"] = "0" * 64
        self.f.write(C.LAYOUT_AUDIT, C.encoded(data))
        with self.assertRaisesRegex(ValueError, "Layout audit changed beyond"):
            self.f.compare()

    def test_layout_audit_unknown_field_addition_rejected(self):
        data = json.loads(self.f.read(C.LAYOUT_AUDIT))
        data["unreviewed"] = True
        self.f.write(C.LAYOUT_AUDIT, C.encoded(data))
        with self.assertRaisesRegex(ValueError, "Layout audit changed beyond"):
            self.f.compare()

    def test_layout_audit_original_file_binding_rejected(self):
        data = json.loads(self.f.old[C.LAYOUT_AUDIT])
        data["files"]["milestones.json"] = "0" * 64
        self.f.old[C.LAYOUT_AUDIT] = C.encoded(data)
        self.f.request["metadata"]["metadata_preimage_sha256"][C.LAYOUT_AUDIT] = C.sha(self.f.old[C.LAYOUT_AUDIT])
        with self.assertRaisesRegex(ValueError, "Original layout audit does not bind"):
            self.f.compare()

    def test_layout_audit_missing_from_exact_scope_rejected(self):
        self.f.request["metadata"]["exact_allowed_changed_paths"].remove(C.LAYOUT_AUDIT)
        with self.assertRaisesRegex(ValueError, "Allowed path inventory is not exact"):
            self.f.compare()

    def test_panel_completion_attribute_change_rejected(self):
        raw = self.f.read(C.SVG).replace(b'data-complete="false"', b'data-complete="true"', 1)
        self.f.write(C.SVG, raw)
        with self.assertRaisesRegex(ValueError, "Complete SVG changed"):
            self.f.compare()

    def test_paint_order_change_rejected(self):
        svg = ET.fromstring(self.f.read(C.SVG))
        svg[:] = list(svg)[1:] + list(svg)[:1]
        self.f.write(C.SVG, (ET.tostring(svg, encoding="unicode") + "\n").encode())
        with self.assertRaisesRegex(ValueError, "Complete SVG changed"):
            self.f.compare()


if __name__ == "__main__":
    unittest.main(verbosity=2)
