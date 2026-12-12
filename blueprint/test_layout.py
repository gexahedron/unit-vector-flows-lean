"""Layout regressions that exercise Graphviz and the independent SVG validator."""

import copy
import json
import shutil
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path

from arrow_geometry import STYLE, path_commands
from build import normalize_paint_order
from geometry import assert_geometry
from organized_layout import render
from route_layout import Router, intersects


class PaintOrderTests(unittest.TestCase):
    def test_leading_arrows_paint_above_backgrounds_and_below_nodes(self):
        ns = '{http://www.w3.org/2000/svg}'
        root = ET.Element(ns+'svg')
        graph = ET.SubElement(root, ns+'g', {'class':'graph', 'transform':'translate(0 100)'})
        def item(role, key, tag, attributes):
            child = ET.SubElement(graph, ns+'g', {'class':role, 'id':key})
            ET.SubElement(child, ns+tag, attributes)
            return child
        early = item('edge','new-arrow','path',{'d':'M10,20 L10,80'})
        area = item('proof-area','area','rect',{'x':'0','y':'0','width':'100','height':'100','fill':'white'})
        first = item('node','first','ellipse',{'cx':'10','cy':'20','rx':'5','ry':'5'})
        panel = item('proof-panel','panel','rect',{'x':'2','y':'2','width':'96','height':'96','fill':'white'})
        late = item('edge','old-arrow','path',{'d':'M30,20 L30,80'})
        second = item('node','second','ellipse',{'cx':'10','cy':'80','rx':'5','ry':'5'})
        original = {id(child):ET.tostring(child) for child in graph}
        normalize_paint_order(root)
        self.assertEqual(list(graph),[area,panel,early,late,first,second])
        self.assertEqual({id(child):ET.tostring(child) for child in graph},original)
        self.assertEqual(graph.get('transform'),'translate(0 100)')
        once = ET.tostring(root)
        normalize_paint_order(root)
        self.assertEqual(ET.tostring(root),once)


class ObstacleRoutingTests(unittest.TestCase):
    def test_arrow_port_approach_does_not_hook_back_up(self):
        router = Router(200, 200, [])
        source = router.port('source',(60,10,92.6,52.5),south=True)
        router.reserve(source[1])
        target = router.port('target',(64,95.51,104.6,140),south=False)
        router.reserve(target[1][::-1])
        route = router.search(source[0],target[0])
        self.assertIsNotNone(route)
        complete = source[1]+route+target[1][::-1]
        self.assertTrue(all(b[1] >= a[1] for a,b in zip(complete,complete[1:])))
        router.reserve(route)

    def test_reverse_flow_gets_a_separate_lane(self):
        router = Router(200, 200, [])
        start, end = 5*router.cols+2, 5*router.cols+18
        forward = router.search(start,end)
        router.reserve(forward)
        self.assertEqual(router.search(start,end),forward, 'Same-direction bundles remain valid')
        reverse = router.search(end,start)
        self.assertIsNotNone(reverse)
        self.assertNotEqual(reverse,forward[::-1])
        self.assertTrue(any(y != 50 for x,y in reverse))
        router.reserve(reverse)  # Rejects any hidden opposite shared grid link.

    def test_input_and_output_cannot_bundle_in_either_routing_order(self):
        for first, second in [(('a', 'b'), ('b', 'c')), (('b', 'c'), ('a', 'b'))]:
            router = Router(200, 200, [])
            start, end = 5*router.cols+18, 5*router.cols+2
            direct = router.search(start, end, *first)
            router.reserve(direct, *first)
            detour = router.search(start, end, *second)
            self.assertIsNotNone(detour)
            self.assertNotEqual(detour, direct)
            self.assertFalse(set(router.links(direct)) & set(router.links(detour)))
            router.reserve(detour, *second)
            self.assertEqual(router.search(start, end, 'x', 'y'), direct)

    def test_fan_can_share_but_adjacent_input_cannot_reuse_a_partial_stub(self):
        router = Router(200, 200, [])
        router.reserve([(97, 60), (100, 60)], 'a', 'b')
        router.reserve([(97, 60), (100, 60)], 'a', 'c')
        port = router.port('d', (82, 80, 112, 120), False, ['c'])
        router.reserve(port[1][::-1], 'c', 'd')
        self.assertNotIn((0, 6*router.cols+9, 1), router.links(port[1][::-1]))

    def test_opposing_port_stubs_do_not_share_a_lane(self):
        router = Router(200, 200, [])
        # Facing south/north stubs can land on the same row. Their grid
        # projections must approach from different sides of the node center.
        source = router.port('source',(40,20,75,53),south=True)
        router.reserve(source[1])
        target = router.port('target',(40,87,75,120),south=False)
        router.reserve(target[1][::-1])
        self.assertEqual(source[1][-1][1],target[1][-1][1])
        self.assertNotEqual(source[1][-1][0],target[1][-1][0])

    def test_detour_avoids_a_wall_instead_of_crossing_it(self):
        wall = (90, 0, 110, 150)
        router = Router(200, 200, [('wall', wall)])
        start = 5 * router.cols + 2
        end = 5 * router.cols + 18
        path = router.search(start, end)
        self.assertIsNotNone(path)
        self.assertEqual((path[0], path[-1]), ((20, 50), (180, 50)))
        self.assertTrue(all(not intersects(a, b, wall) for a, b in zip(path, path[1:])))
        self.assertGreater(max(p[1] for p in path), 150)

    def test_impossible_route_has_no_straight_line_fallback(self):
        router = Router(200, 200, [('wall', (90, 0, 110, 200))])
        self.assertIsNone(router.search(5 * router.cols + 2, 5 * router.cols + 18))


class SharedArrowGeometryTests(unittest.TestCase):
    def test_matches_commands_captured_from_the_actual_snark_atlas(self):
        fixtures = json.loads(Path(__file__).with_name('arrow-style-fixtures.json').read_text())
        for case in fixtures['cases']:
            with self.subTest(case=case['name']):
                actual = path_commands([(p['x'],p['y']) for p in case['points']])
                expected = case['commands']
                self.assertEqual(len(actual),len(expected))
                for (kind,end,control), ref in zip(actual,expected):
                    self.assertEqual(kind,ref[0])
                    for value,coordinate in zip(end,('x','y')):
                        self.assertAlmostEqual(value,ref[1][coordinate],places=8)
                    ref_control = ref[2] if len(ref) > 2 else None
                    if ref_control is None:
                        self.assertIsNone(control)
                    else:
                        for value,coordinate in zip(control,('x','y')):
                            self.assertAlmostEqual(value,ref_control[coordinate],places=8)


@unittest.skipUnless(shutil.which('dot') and shutil.which('neato'), 'Graphviz required')
class WholeLayoutTests(unittest.TestCase):
    def test_cross_panel_dependency_return_preserves_rank_and_exact_math_edges(self):
        data = {'nodes': [dict(id=key, title=key, needs=deps, status='open', paperLabel='Test')
                          for key, deps in [('a', []), ('b', ['c']), ('c', ['a']), ('d', ['c'])]]}
        classification = {'areas': [{'id': 'main', 'title': 'Test area', 'color': '#aabbcc',
                                     'panels': [{'id': 'p', 'title': 'Return panel', 'nodeIds': ['a','b']},
                                                {'id': 'q', 'title': 'Other panel', 'nodeIds': ['c','d']}]}]}
        before = copy.deepcopy((data, classification))
        svg, _, metrics = render(data, classification)
        report = assert_geometry(ET.fromstring(svg), data, classification)
        self.assertEqual(report['issue_counts'], {})
        self.assertEqual((report['counts']['nodes'], report['counts']['edges']), (4, 3))
        self.assertEqual(metrics['routing']['cross_panel_edges'], 2)
        self.assertEqual(metrics['routing']['edges'],3)
        self.assertEqual(report['arrow_geometry']['style'],STYLE)
        self.assertEqual(report['arrow_geometry']['edges'],3)
        self.assertEqual((data, classification), before)
        # Layout-only constraints must never become published mathematical edges.
        self.assertNotIn('<title>a-&gt;b</title>', svg)


if __name__ == '__main__':
    unittest.main()
