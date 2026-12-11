#!/usr/bin/env python3
"""Probe immutable current_954497 frozen rendering in a disposable local copy.

This diagnostic never runs main(), a relayout, Lean, or an enabled request.
Only the fixture's target status changes. Source objects are read with git show.
"""
import copy
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
from unittest import mock

sys.dont_write_bytecode = True
SOURCE = "95449711ad52a8c5c64f0ab22c7f789d4c35f41e"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def oid(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    source, controls, output = map(lambda x: Path(x).resolve(), sys.argv[1:4])
    pins = json.loads((Path(__file__).parent / "probe-source-pins.json").read_bytes())
    raws = {name: subprocess.check_output(["git", "--no-replace-objects", "-C", str(source),
             "show", SOURCE + ":blueprint/" + name], env=dict(os.environ, GIT_NO_LAZY_FETCH="1")) for name in pins}
    assert all(oid(raws[name]) == blob for name, blob in pins.items()), "Immutable source mismatch"
    comparator = controls / "tools/lean/relative_parameter_fredholm_compare_23c584.py"
    assert oid(comparator.read_bytes()) == "e5f757333febe736cb4643604f1409af09043f83"
    report = {
        "schema": "fredholm-current-main-render-probe-23c584/v1",
        "main": SOURCE, "comparator_source": "520450cb8dec0c6d78e8f9d9758d938ad993b385",
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "source_identities": {name: {"git_blob": pins[name], "sha256": sha(raw), "bytes": len(raw)}
                              for name, raw in raws.items()},
        "synthetic_status_transition_only": True,
        "actual_blueprint_or_request_mutation": False, "mathematical_acceptance": False,
        "source_transport": "read-only git show at explicit immutable current_954497 commit",
    }
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="23c584-current-render-", dir=str(output.parent)) as tmp:
        stage = Path(tmp) / "blueprint"
        stage.mkdir()
        for name, raw in raws.items():
            (stage / name).write_bytes(raw)
        sys.path.insert(0, str(stage))
        builder = load("current_954497_frozen_builder", stage / "build.py")
        compare = load("creviewed_520_comparator", comparator)
        before = json.loads(raws["milestones.json"])
        after = copy.deepcopy(before)
        target = next(n for n in after["nodes"] if n["id"] == compare.TARGET)
        assert target["status"] == "open"
        target["status"] = "proved"
        print("Verified immutable source bytes; checking baseline frozen render.", flush=True)
        with mock.patch.object(builder.subprocess, "run", side_effect=AssertionError("No subprocess allowed")):
            old_render = builder.fixed_graph(copy.deepcopy(before)).encode()
            baseline_audit = (stage / "layout-audit.json").read_bytes()
            assert old_render == raws["dependency_graph.svg"], "Baseline SVG differs"
            assert baseline_audit == raws["layout-audit.json"], "Baseline audit differs"
            print("Baseline SVG and audit match; checking isolated status transition.", flush=True)
            altered = (json.dumps(after, ensure_ascii=False, indent=2) + "\n").encode()
            (stage / "milestones.json").write_bytes(altered)
            new_render = builder.fixed_graph(copy.deepcopy(after)).encode()
            new_audit_raw = (stage / "layout-audit.json").read_bytes()
        expected_svg, styles = compare.expected_svg(raws["dependency_graph.svg"], before, after)
        assert new_render == expected_svg, "reviewed_520 transformation differs from current_954497 renderer"
        old_payload = compare.payload(raws["index.html"])
        template = raws["template.html"].decode()
        assert compare.render(template, old_payload, old_render.decode()) == raws["index.html"]
        new_payload = copy.deepcopy(old_payload)
        next(n for n in new_payload["nodes"] if n["id"] == compare.TARGET)["status"] = "proved"
        new_payload["meta"]["source_digest"] = sha(altered)
        expected_page = compare.render(template, new_payload, new_render.decode())
        with mock.patch.object(builder.subprocess, "run", side_effect=AssertionError("No subprocess allowed")):
            builder.write_page(template, new_payload, new_render.decode())
        assert (stage / "index.html").read_bytes() == expected_page
        assert (stage / "dependency_graph.svg").read_bytes() == new_render
        old_page = raws["index.html"]
        assert old_page.count(b"<header>") == old_page.count(b"</header>") == 1
        old_header = old_page[old_page.index(b"<header>"):old_page.index(b"</header>") + 9]
        new_header = expected_page[expected_page.index(b"<header>"):expected_page.index(b"</header>") + 9]
        assert new_header == old_header.replace(compare.legend(old_payload).encode(),
                                                compare.legend(new_payload).encode(), 1)
        old_audit, new_audit = map(json.loads, (raws["layout-audit.json"], new_audit_raw))
        old_metrics, new_metrics = copy.deepcopy(old_audit), copy.deepcopy(new_audit)
        old_metrics.pop("files")
        new_metrics.pop("files")
        assert old_metrics == new_metrics, "Geometry metrics changed"
        expected_files = {"milestones.json": sha(altered),
                          "layout_areas.json": sha(raws["layout_areas.json"]),
                          "dependency_graph.svg": sha(new_render)}
        assert new_audit["files"] == expected_files
        expected_report = copy.deepcopy(old_audit)
        expected_report["files"] = expected_files
        assert new_audit_raw == (json.dumps(expected_report, indent=2) + "\n").encode()
        ns = "{http://www.w3.org/2000/svg}"
        old_xml, new_xml = map(compare.ET.fromstring, (raws["dependency_graph.svg"], new_render))
        panels = lambda tree: {g.get("id"): g.get("data-complete") for g in tree.iter(ns + "g")
                               if g.get("class") == "proof-panel"}
        arrows = lambda tree: {g.get("id"): compare.ET.tostring(g) for g in tree.iter(ns + "g")
                               if g.get("class") == "edge"}
        assert panels(old_xml) == panels(new_xml)
        assert len(arrows(old_xml)) == len(arrows(new_xml)) == sum(len(n["needs"]) for n in before["nodes"])
        assert arrows(old_xml) == arrows(new_xml)
        graph = new_xml.find(ns + "g")
        layers = [2 if "node" in g.get("class", "").split()
                  else 1 if "edge" in g.get("class", "").split() else 0 for g in graph]
        assert layers == sorted(layers)
        report.update(
            baseline_svg_byte_identical=True, baseline_layout_audit_byte_identical=True,
            baseline_full_html_byte_identical=True, full_new_html_equals_current_renderer=True,
            full_header_preserved_except_derived_legend=True, candidate_html_sha256=sha(expected_page),
            full_new_svg_equals_reviewed_520_expected_svg=True, changed_node_styles=styles,
            panels_before_after=panels(new_xml), all_panel_completion_attributes_unchanged=True,
            all_edge_subtrees_byte_identical=True, paint_order_canonical=True,
            layout_audit_preserved_fields=sorted(old_metrics), layout_audit_only_file_hashes_changed=True,
            derived_files=expected_files, geometry_metrics=old_metrics,
            new_svg_sha256=sha(new_render), new_layout_audit_sha256=sha(new_audit_raw))
    report["source_checkout_writes"] = False
    report["elapsed_seconds"] = time.monotonic() - started
    assert not output.exists(), "Receipt must be new"
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"result": "passed", "elapsed_seconds": report["elapsed_seconds"],
                      "receipt": str(output), "sha256": sha(output.read_bytes()),
                      "changed_node_styles": report["changed_node_styles"]}, indent=2))


if __name__ == "__main__":
    main()
