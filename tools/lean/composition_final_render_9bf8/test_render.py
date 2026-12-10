"""Boundary checks only; these tests never contact GitHub or run a builder."""
import copy
import unittest
from unittest import mock
import render

class RendererBoundaries(unittest.TestCase):
    def test_disabled_gate_never_accepts_pending_configuration(self):
        for config in ({}, {"schema": "composition-final-render-target-9bf8/v1", "enabled": False},
                       {"schema": "composition-final-render-target-9bf8/v1", "enabled": True,
                        "acceptance": None}):
            with self.assertRaises(ValueError):
                render.enabled_gate(config)

    def test_json_duplicate_keys_and_nonfinite_numbers_fail(self):
        for raw in ('{"x":1,"x":2}', '{"x":NaN}', '{"x":Infinity}'):
            with self.assertRaises(ValueError):
                render.parse_json(raw)

    def test_only_nine_blueprint_outputs_and_fixed_receipts(self):
        self.assertEqual(len(render.BLUEPRINT), 9)
        for path in render.BLUEPRINT | {render.REPORT, render.BUILD_LOG, render.MANIFEST}:
            self.assertEqual(render.output_path(path), path)
        for path in ("../blueprint/index.html", "/blueprint/index.html",
                     "blueprint/template.html", "blueprint/archived.html",
                     "JainFirst/Unconditional/HomotopyCompositionPreglue/Main.lean",
                     render.DOCS + "arbitrary.json", ".git/config"):
            with self.assertRaises(ValueError):
                render.output_path(path)

    def test_no_remote_ref_tree_commit_or_arbitrary_post(self):
        api = render.GitHub("unit-test-token-not-sent")
        with mock.patch.object(api.opener, "open") as opened:
            for method, suffix, body in (
                ("POST", "/git/refs", {}),
                ("PATCH", "/git/refs/heads/main", {}),
                ("POST", "/git/trees", {}),
                ("POST", "/git/commits", {}),
                ("POST", "/pages/builds", {}),
                ("POST", "/git/blobs", {"encoding": "utf-8", "content": "x"}),
                ("GET", "https://example.invalid/git/blobs/" + "a" * 40, None),
                ("GET", "/contents/anything", None),
            ):
                with self.assertRaises(ValueError):
                    api.request(method, suffix, body)
            opened.assert_not_called()

    def test_target_geometry_preserves_real_shape_and_text(self):
        node = render.element("g", {"id": "node-" + render.ACTION, "class": "node"})
        node["children"] = [
            render.element("ellipse", {"cx": "10", "cy": "20", "rx": "5", "ry": "4",
                                      "fill": "#ffffff", "stroke": "#777777"}),
            render.element("text", {"x": "10", "y": "20"}, "same statement"),
        ]
        styled = copy.deepcopy(node)
        styled["children"][0]["attributes"]["fill"] = "#e5d9f2"
        self.assertEqual(render.target_geometry(node), render.target_geometry(styled))
        moved = copy.deepcopy(styled)
        moved["children"][0]["attributes"]["cy"] = "21"
        self.assertNotEqual(render.target_geometry(node), render.target_geometry(moved))
        changed_text = copy.deepcopy(styled)
        changed_text["children"][1]["text"] = "different statement"
        self.assertNotEqual(render.target_geometry(node), render.target_geometry(changed_text))

    def test_header_normalization_allows_only_legend_contents(self):
        start = '<header><h1>Jain</h1><div class="legend" aria-label="Node status">'
        end = '</div><nav id="area-nav"></nav></header>'
        old, new = start + "Open(2)" + end, start + "Conditional(1)" + end
        self.assertEqual(render.normalized_header(old), render.normalized_header(new))
        changed = new.replace("<h1>Jain</h1>", "<h1>Jain revision status</h1>")
        self.assertNotEqual(render.normalized_header(old), render.normalized_header(changed))

    def test_frozen_arrow_addition_has_exact_inverse(self):
        def node(key, x, y):
            value = render.element("g", {"id": "node-" + key, "class": "node"})
            value["children"] = [render.element("ellipse",
                {"cx": str(x), "cy": str(y), "rx": "20", "ry": "10"})]
            return value
        graph = render.element("g", {"id": "graph0"})
        graph["children"] = [node("a", 30, 20), node("b", 90, 30), node("t", 60, 200)]
        layout = render.element("svg", {"viewBox": "0 0 300 300"})
        layout["children"] = [graph]
        areas = {"areas": [{"id": "area", "panels": [
            {"id": "panel", "nodeIds": ["a", "b", "t"]}]}]}
        old = copy.deepcopy(layout)
        titles = render.append_arrows(layout, areas, ["a", "b"], "t")
        self.assertEqual(titles, ["a->t", "b->t"])
        self.assertEqual(render.layout_groups(layout, "node"), render.layout_groups(old, "node"))
        for item in render.walk(layout):
            item["children"] = [c for c in item["children"]
                                if not c["attributes"].get("id", "").startswith("edge-composition-9bf8-")]
        self.assertEqual(layout, old)

if __name__ == "__main__":
    unittest.main()
