#!/usr/bin/env python3
"""Focused read-only guard checks for the exact reviewed 5b52 tooling.

No accepted request, compiler evidence or mathematical acceptance is synthesized.
The separate --structure-preflight mode computes proposed frozen subtrees only
in memory; it cannot publish, run the builder, or write any metadata.
"""
from __future__ import annotations

from contextlib import ExitStack
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
REVIEWED = {
    "receiver": (
        "tools/lean/continuation_energy_convergence_receive_5b52.py",
        "efb90ea06ff5a5f3564d9910643d8a1e774c6f56d4e20277d2a55d1497507edd",
    ),
    "publisher": (
        "tools/lean/continuation_energy_convergence_publish_5b52.py",
        "1ac1814544cdb1380530e28f30e0d98d819acf5f40aa1310b06067226988ade9",
    ),
    "exporter": (
        "tools/lean/continuation_energy_convergence_publication_export_5b52.py",
        "5cbd34638c0f078271c0d69e9c5a001e6cdc491b19b67aa34ea803dd8ac5a5d2",
    ),
}


def checked_module(kind):
    name, expected = REVIEWED[kind]
    path = ROOT / name
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise AssertionError("Tooling source differs from its independent review: " + name)
    spec = importlib.util.spec_from_file_location("energy_5b52_" + kind + "_under_test", path)
    if spec is None or spec.loader is None:
        raise AssertionError("Cannot load the reviewed local helper")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def snapshot(directory):
    return {
        str(path.relative_to(directory)):
            ("directory", None) if path.is_dir() else ("file", path.read_bytes())
        for path in directory.rglob("*")
    }


def forbid(stack, owner, names):
    guards = []
    for name in names:
        guards.append(stack.enter_context(patch.object(
            owner, name, side_effect=AssertionError("Forbidden guard-test side effect: " + name))))
    return guards


class ReceiverGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # Validate both immutable helper identities before executing either CLI.
        for name, expected in REVIEWED.values():
            if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
                raise AssertionError("Unreviewed helper source: " + name)
        cls.receiver = checked_module("receiver")

    def rejected_before_remote_work(self, raw, message):
        receiver = self.receiver
        with tempfile.TemporaryDirectory(prefix="energy-5b52-guard-") as temporary:
            repo = Path(temporary)
            request = repo / receiver.REQUEST
            request.parent.mkdir(parents=True)
            request.write_text(raw, encoding="utf-8")
            before = snapshot(repo)
            with ExitStack() as stack:
                stack.enter_context(patch.object(receiver.Path, "cwd", return_value=repo))
                stack.enter_context(patch.object(sys, "argv", ["reviewed-receiver"]))
                guards = forbid(stack, receiver, [
                    "consumer_guard", "api", "capture", "ensure_object", "publish",
                ])
                guards += forbid(stack, receiver.subprocess, ["run", "Popen", "check_output"])
                with self.assertRaisesRegex(ValueError, message):
                    receiver.main()
                for guard in guards:
                    guard.assert_not_called()
            self.assertFalse((repo / receiver.DIRECTORY).exists())
            self.assertEqual(snapshot(repo), before)

    def test_disabled_complete_template_stops_before_context_network_or_output(self):
        self.rejected_before_remote_work(
            json.dumps(self.receiver.request_template()), "Missing or disabled complete reviewed request")

    def test_enabled_request_with_missing_fields_stops_before_remote_work(self):
        self.rejected_before_remote_work(
            '{"enabled": true}', "Missing or disabled complete reviewed request")

    def test_enabled_placeholder_template_stops_before_remote_work(self):
        request = self.receiver.request_template()
        request["enabled"] = True
        self.rejected_before_remote_work(
            json.dumps(request), "Missing exact immutable commit")

    def test_duplicate_request_key_cannot_override_disabled_state(self):
        self.rejected_before_remote_work(
            '{"enabled": false, "enabled": true}', "Duplicate JSON key: enabled")

    def test_nested_duplicate_source_pin_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate JSON key: source"):
            self.receiver.js('{"source_pins":{"source":"first","source":"second"}}')

    def test_unsafe_archive_member_paths_are_rejected(self):
        unsafe = (
            "", "../payload", "source/../payload", "/absolute/payload",
            "source//payload", "source/./payload", "source\\payload", "source\0payload",
        )
        for name in unsafe:
            with self.subTest(name=repr(name)), self.assertRaises(ValueError):
                self.receiver.safe_path(name)
        valid = "source/JainFirst/Unconditional/ContinuationEnergyConvergence/Consumer.lean"
        self.assertEqual(str(self.receiver.safe_path(valid)), valid)


class PublicationExporterGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.exporter = checked_module("exporter")

    def rejected_before_context(self, raw, message):
        exporter = self.exporter
        for mode in ("--prepare", "--export"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory(
                    prefix="energy-5b52-publication-guard-") as temporary:
                repo = Path(temporary)
                if raw is not None:
                    request = repo / exporter.REQUEST
                    request.parent.mkdir(parents=True)
                    request.write_text(raw, encoding="utf-8")
                before = snapshot(repo)
                with ExitStack() as stack:
                    stack.enter_context(patch.object(exporter.Path, "cwd", return_value=repo))
                    stack.enter_context(patch.object(sys, "argv", ["reviewed-publication-exporter", mode]))
                    guards = forbid(stack, exporter, [
                        "context_guard", "git", "workspace", "prepare", "export",
                    ])
                    guards += forbid(stack, exporter.subprocess, ["run", "Popen", "check_output"])
                    with self.assertRaisesRegex(ValueError, message):
                        exporter.main()
                    for guard in guards:
                        guard.assert_not_called()
                self.assertEqual(snapshot(repo), before)

    def test_disabled_template_stops_both_modes_before_context_or_remote_work(self):
        self.rejected_before_context(
            json.dumps(self.exporter.request_template()),
            "Complete independently reviewed enabled request is required")

    def test_missing_request_stops_both_modes_before_context_or_remote_work(self):
        self.rejected_before_context(None, "Missing, nonregular or oversized file")

    def test_incomplete_enabled_request_stops_both_modes_before_context_or_remote_work(self):
        self.rejected_before_context(
            '{"enabled": true}', "Complete independently reviewed enabled request is required")

    def test_enabled_placeholder_stops_both_modes_before_context_or_remote_work(self):
        request = self.exporter.request_template()
        request["enabled"] = True
        self.rejected_before_context(
            json.dumps(request), "Exact immutable commit is required: controller_parent")

    def test_duplicate_key_stops_both_modes_before_context_or_remote_work(self):
        self.rejected_before_context(
            '{"enabled": false, "enabled": true}', "Duplicate JSON key")

    def test_unsafe_repository_relative_paths_are_rejected(self):
        unsafe = (
            "", ".", "../payload", "source/../payload", "/absolute/payload",
            "source//payload", "source/./payload", "source\\payload", "source\0payload",
        )
        for name in unsafe:
            with self.subTest(name=repr(name)), self.assertRaises(ValueError):
                self.exporter.relative(name)
        valid = self.exporter.EVIDENCE_PREFIX + "reviewed/publication.json"
        self.assertEqual(self.exporter.relative(valid), valid)


def structure_preflight():
    publisher = checked_module("publisher")
    paths = (
        "blueprint/milestones.json", *publisher.FROZEN, "blueprint/layout_areas.json",
    )
    before = {}
    for name in paths:
        path = ROOT / name
        if not path.is_file() or path.is_symlink():
            raise AssertionError("Structural input is not a regular checked-out file: " + name)
        before[name] = path.read_bytes()
    milestones = publisher.decode(before["blueprint/milestones.json"])
    original = next(node for node in milestones["nodes"] if node["id"] == publisher.ACTION)
    if publisher.action_digest(original) != publisher.ORIGINAL:
        raise AssertionError("This diagnostic layout does not carry the reviewed original action")

    with ExitStack() as stack:
        guards = forbid(stack, publisher, ["git", "publish"])
        guards += forbid(stack, publisher.subprocess, ["run", "Popen", "check_output"])
        guards += forbid(stack, publisher.Path, ["write_bytes", "write_text", "mkdir"])
        candidates, structural = publisher.bounded_structure(
            before, milestones, "diagnostic-only/NOT-AN-ACCEPTANCE-5b52.json")
        for guard in guards:
            guard.assert_not_called()

    if set(candidates) != set(publisher.FROZEN):
        raise AssertionError("Unexpected in-memory structural outputs")
    old_nodes, old_edges, _ = publisher.layout_inventory(
        publisher.decode(before["blueprint/frozen_layout.json"]))
    new_nodes, new_edges, _ = publisher.layout_inventory(
        publisher.decode(candidates["blueprint/frozen_layout.json"]))
    removed = {name + "->" + publisher.ACTION for name in publisher.OLD_NEEDS}
    added = {name + "->" + publisher.ACTION for name in publisher.NEEDS}
    if len(removed) != 5 or len(added) != 2 or set(structural["removed"]) != removed \
            or set(structural["added"]) != added:
        raise AssertionError("Diagnostic did not make exactly the reviewed five-to-two route substitution")
    if old_nodes != new_nodes or set(new_edges) != ((set(old_edges) - removed) | added):
        raise AssertionError("A frozen node or unrelated edge inventory changed")
    if any(old_edges[name] != new_edges[name] for name in set(old_edges) - removed):
        raise AssertionError("A surviving frozen arrow subtree changed")
    if structural["nodes"] != len(milestones["nodes"]) or structural["edges_after"] != structural["edges_before"] - 3:
        raise AssertionError("Diagnostic structural counts disagree")
    if any((ROOT / name).read_bytes() != raw for name, raw in before.items()):
        raise AssertionError("Read-only preflight changed a checked-out structural input")
    print(json.dumps({
        "schema": "continuation-energy-tooling-structural-preflight-5b52/v1",
        "status": "read-only-structural-preflight-passed",
        "mathematical_acceptance": False,
        "metadata_written": False,
        "publisher_sha256": REVIEWED["publisher"][1],
        "input_sha256": {name: hashlib.sha256(raw).hexdigest() for name, raw in before.items()},
        "candidate_sha256": {name: hashlib.sha256(raw).hexdigest() for name, raw in candidates.items()},
        "nodes": structural["nodes"],
        "edges_before": structural["edges_before"],
        "edges_after": structural["edges_after"],
        "removed": structural["removed"],
        "added": structural["added"],
        "new_routes": structural["new_routes"],
        "every_frozen_node_and_surviving_edge_subtree_preserved": True,
        "areas_and_viewport_preserved": structural["areas_and_viewport_preserved"],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    if sys.argv[1:] == ["--structure-preflight"]:
        structure_preflight()
    else:
        unittest.main()
