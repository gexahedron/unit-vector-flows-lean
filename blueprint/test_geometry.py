"""Small semantic regressions for the frozen-SVG validator (stdlib only)."""

import unittest
import xml.etree.ElementTree as ET

from geometry import GeometryError, NS, assert_geometry, audit_geometry


def example():
    root = ET.Element(NS + 'svg', {'viewBox': '0 0 470 500'})
    graph = ET.SubElement(root, NS + 'g', {'class': 'graph'})
    area = ET.SubElement(graph, NS + 'g', {'class': 'proof-area', 'id': 'area-main'})
    ET.SubElement(area, NS + 'rect', {'x': '0', 'y': '0', 'width': '470', 'height': '500'})
    for key, x in [('p', 10), ('q', 250)]:
        panel = ET.SubElement(graph, NS + 'g', {'class': 'proof-panel', 'id': 'panel-' + key})
        ET.SubElement(panel, NS + 'rect', {'x': str(x), 'y': '60', 'width': '200', 'height': '420'})
    for key, x, y in [('a', 100, 120), ('b', 100, 350), ('c', 350, 220)]:
        add_node(graph, key, x, y)
    add_edge(graph, 'a', 'c', [(100, 135), (100, 170), (350, 170), (350, 205)])
    add_edge(graph, 'c', 'b', [(350, 235), (350, 300), (100, 300), (100, 335)])
    data = {'nodes': [{'id': 'a', 'needs': []}, {'id': 'b', 'needs': ['c']},
                      {'id': 'c', 'needs': ['a']}]}
    classification = {'areas': [{'id': 'main', 'panels': [
        {'id': 'p', 'nodeIds': ['a', 'b']}, {'id': 'q', 'nodeIds': ['c']}]}]}
    return root, data, classification


def add_node(graph, key, x, y, box=False):
    node = ET.SubElement(graph, NS + 'g', {'class': 'node', 'id': 'node-' + key})
    ET.SubElement(node, NS + 'title').text = key
    if box:
        ET.SubElement(node, NS + 'polygon', {'points':
            f'{x-25},{y-15} {x+25},{y-15} {x+25},{y+15} {x-25},{y+15} {x-25},{y-15}'})
    else:
        ET.SubElement(node, NS + 'ellipse', {'cx': str(x), 'cy': str(y), 'rx': '25', 'ry': '15'})
    return node


def add_edge(graph, source, target, points):
    # The last supplied point is the true arrow tip. The path stops 5pt earlier.
    tip, before = points[-1], points[-2]
    dx, dy = tip[0] - before[0], tip[1] - before[1]
    length = (dx * dx + dy * dy)**.5
    dx, dy = dx / length, dy / length
    base = tip[0] - 5 * dx, tip[1] - 5 * dy
    route = points[:-1] + [base]
    edge = ET.SubElement(graph, NS + 'g', {'class': 'edge'})
    ET.SubElement(edge, NS + 'title').text = source + '->' + target
    ET.SubElement(edge, NS + 'path', {'d': 'M' + ' L'.join(f'{x},{y}' for x, y in route)})
    # Graphviz order: base corner, tip, other base corner, repeated base corner.
    corners = [(base[0] - 2 * dy, base[1] + 2 * dx), tip,
               (base[0] + 2 * dy, base[1] - 2 * dx)]
    ET.SubElement(edge, NS + 'polygon', {'points': ' '.join(f'{x},{y}' for x, y in corners + corners[:1])})
    return edge


def group(root, role, title):
    return next(g for g in root.iter(NS + 'g') if g.get('class') == role
                and g.find(NS + 'title') is not None and g.find(NS + 'title').text == title)


class GeometryTests(unittest.TestCase):
    def test_valid_routed_graph_with_cross_panel_ancestor_path(self):
        root, data, classification = example()
        before = ET.tostring(root)
        report = assert_geometry(root, data, classification)
        self.assertEqual(report['issue_counts'], {})
        self.assertEqual(report['counts']['nodes'], 3)
        self.assertEqual(report['counts']['edges'], 2)
        self.assertEqual(report['counts']['crossing_pairs'], 0)
        self.assertEqual(ET.tostring(root), before, 'validator must not mutate frozen SVG')

    def test_attached_endpoint_does_not_hide_target_excursion(self):
        root, data, classification = example()
        graph = root.find(NS + 'g')
        graph.remove(group(root, 'edge', 'c->b'))
        add_edge(graph, 'c', 'b', [(350, 235), (350, 350), (100, 350),
                                  (100, 300), (100, 335)])
        report = audit_geometry(root, data, classification)
        self.assertNotIn('detached_endpoint', report['issues'])
        defect = report['issues']['route_through_own_target'][0]
        self.assertEqual((defect['source'], defect['target']), ('c', 'b'))
        self.assertLess(defect['minimum_normalized_radius'], .05)
        with self.assertRaisesRegex(GeometryError, 'route_through_own_target'):
            assert_geometry(root, data, classification)

    def test_global_transitive_prerequisite_must_be_above_result(self):
        root, data, classification = example()
        a = group(root, 'node', 'a').find(NS + 'ellipse')
        a.set('cx', '170')
        a.set('cy', '390')
        graph = root.find(NS + 'g')
        graph.remove(group(root, 'edge', 'a->c'))
        add_edge(graph, 'a', 'c', [(170, 405), (170, 425), (230, 425), (230, 180), (350, 180), (350, 205)])
        defects = audit_geometry(root, data, classification)['issues']['prerequisite_not_above']
        self.assertEqual(len(defects), 1)
        self.assertEqual((defects[0]['source'], defects[0]['target'], defects[0]['kind']),
                         ('a', 'b', 'transitive'))

    def test_unrelated_node_crossing_is_rejected(self):
        root, data, classification = example()
        add_node(root.find(NS + 'g'), 'd', 350, 300)
        data['nodes'].append({'id': 'd', 'needs': []})
        classification['areas'][0]['panels'][1]['nodeIds'].append('d')
        defects = audit_geometry(root, data, classification)['issues']['route_crosses_unrelated_node']
        self.assertTrue(any(x['source'] == 'c' and x['target'] == 'b'
                            and any(hit['node'] == 'd' for hit in x['crossings']) for x in defects))

    def test_closed_box_polygon_overlap_is_detected(self):
        root, data, classification = example()
        add_node(root.find(NS + 'g'), 'd', 350, 225, box=True)
        data['nodes'].append({'id': 'd', 'needs': []})
        classification['areas'][0]['panels'][1]['nodeIds'].append('d')
        self.assertIn({'a': 'c', 'b': 'd'}, audit_geometry(root, data, classification)['issues']['node_overlap'])

    def test_start_attached_to_center_instead_of_boundary_is_rejected(self):
        root, data, classification = example()
        path = group(root, 'edge', 'a->c').find(NS + 'path')
        path.set('d', path.get('d').replace('M100,135', 'M100,120'))
        defect = audit_geometry(root, data, classification)['issues']['detached_endpoint'][0]
        self.assertEqual(defect['source'], 'a')
        self.assertGreater(defect['start_gap'], 10)

    def test_nested_translation_is_measured_in_canvas_coordinates(self):
        root, data, classification = example()
        root.set('viewBox', '0 0 510 560')
        root.find(NS + 'g').set('transform', 'translate(20 30)')
        self.assertEqual(assert_geometry(root, data, classification)['issue_counts'], {})

    def test_attached_tip_cannot_hide_a_disconnected_path_end(self):
        root, data, classification = example()
        path = group(root, 'edge', 'a->c').find(NS + 'path')
        path.set('d', path.get('d').replace('L350.0,200.0', 'L350,180'))
        report = audit_geometry(root, data, classification)
        self.assertNotIn('detached_endpoint', report['issues'])
        self.assertGreater(report['issues']['disconnected_arrowhead'][0]['path_to_head_gap'], 15)

    def test_wrong_side_ports_are_rejected(self):
        root, data, classification = example()
        graph = root.find(NS + 'g')
        graph.remove(group(root, 'edge', 'a->c'))
        add_edge(graph, 'a', 'c', [(125, 120), (220, 120), (220, 220), (325, 220)])
        report = audit_geometry(root, data, classification)
        self.assertIn('source_not_bottom', report['issues'])
        self.assertIn('target_not_top', report['issues'])
        self.assertNotIn('detached_endpoint', report['issues'])

    def test_bottom_attachment_with_wrong_outgoing_tangent_is_rejected(self):
        root, data, classification = example()
        path = group(root, 'edge', 'a->c').find(NS + 'path')
        path.set('d', 'M100,135 L100,130 L220,130 L220,170 L350,170 L350,200')
        report = audit_geometry(root, data, classification)
        self.assertIn('source_tangent_not_down', report['issues'])
        self.assertNotIn('source_not_bottom', report['issues'])

    def test_top_attachment_with_wrong_incoming_tangent_is_rejected(self):
        root, data, classification = example()
        path = group(root, 'edge', 'a->c').find(NS + 'path')
        path.set('d', 'M100,135 L100,170 L300,170 L300,240 L350,240 L350,200')
        report = audit_geometry(root, data, classification)
        self.assertIn('target_tangent_not_down', report['issues'])

    def test_horizontal_outgoing_tangent_is_rejected(self):
        root, data, classification = example()
        path = group(root, 'edge', 'a->c').find(NS + 'path')
        path.set('d', 'M100,135 L120,135 L220,135 L220,170 L350,170 L350,200')
        self.assertIn('source_tangent_not_down', audit_geometry(root, data, classification)['issues'])

    def test_horizontal_incoming_tangent_is_rejected(self):
        root, data, classification = example()
        path = group(root, 'edge', 'a->c').find(NS + 'path')
        path.set('d', 'M100,135 L100,170 L300,170 L300,200 L350,200')
        self.assertIn('target_tangent_not_down', audit_geometry(root, data, classification)['issues'])

    def test_graphviz_cubic_route_is_supported(self):
        root, data, classification = example()
        group(root, 'edge', 'a->c').find(NS + 'path').set('d', 'M100,135 C100,160 350,180 350,200')
        self.assertEqual(assert_geometry(root, data, classification)['issue_counts'], {})

    def test_quadratic_bend_route_is_supported(self):
        root, data, classification = example()
        group(root, 'edge', 'a->c').find(NS + 'path').set(
            'd', 'M100,135 L100,160 Q100,170 110,170 L340,170 Q350,170 350,180 L350,200')
        self.assertEqual(assert_geometry(root, data, classification)['issue_counts'], {})

    def test_quadratic_route_uses_exact_terminal_tangents(self):
        root, data, classification = example()
        group(root, 'edge', 'a->c').find(NS + 'path').set(
            'd', 'M100,135 Q100,130 110,170 L340,170 Q350,210 350,200')
        report = audit_geometry(root, data, classification)
        self.assertIn('source_tangent_not_down', report['issues'])
        self.assertIn('target_tangent_not_down', report['issues'])

    def test_opposing_straight_routes_are_rejected(self):
        root, data, classification = example()
        group(root, 'edge', 'c->b').find(NS + 'path').set(
            'd', 'M350,235 L350,300 L300,300 L300,170 L100,170 L100,330')
        report = audit_geometry(root, data, classification)
        defects = report['issues']['opposing_straight_route_overlap']
        self.assertEqual(len(defects), 1)
        self.assertEqual((defects[0]['a'], defects[0]['b']), ('a->c', 'c->b'))
        self.assertAlmostEqual(defects[0]['overlap_points'], 200)
        self.assertEqual(report['route_sharing']['opposing_edge_pairs'], 1)
        with self.assertRaisesRegex(GeometryError, 'opposing_straight_route_overlap'):
            assert_geometry(root, data, classification)

    def test_overlap_audit_measures_transformed_relative_h_and_v_commands(self):
        root, data, classification = example()
        root.find(NS + 'g').set('transform', 'translate(20 30)')
        group(root, 'edge', 'c->b').find(NS + 'path').set(
            'd', 'M350,235 v65 h-50 v-130 h-200 v160')
        report = audit_geometry(root, data, classification)
        defect = report['issues']['opposing_straight_route_overlap'][0]
        self.assertEqual(defect['segment_a'], ((120, 200), (370, 200)))
        self.assertEqual(defect['segment_b'], ((320, 200), (120, 200)))

    def test_input_output_same_direction_straight_overlap_is_rejected(self):
        root, data, classification = example()
        group(root, 'edge', 'c->b').find(NS + 'path').set(
            'd', 'M350,235 L350,300 L100,300 L100,170 L300,170 L300,315 L100,315 L100,330')
        report = audit_geometry(root, data, classification)
        self.assertNotIn('opposing_straight_route_overlap', report['issues'])
        self.assertEqual(report['route_sharing']['opposing_straight_overlaps'], 0)
        defect = report['issues']['input_output_route_overlap'][0]
        self.assertEqual((defect['node'], defect['incoming'], defect['outgoing']), ('c', 'a->c', 'c->b'))
        with self.assertRaisesRegex(GeometryError, 'input_output_route_overlap'):
            assert_geometry(root, data, classification)

    def test_shared_endpoint_and_close_parallel_routes_are_permitted(self):
        root, data, classification = example()
        path = group(root, 'edge', 'c->b').find(NS + 'path')
        path.set('d', 'M350,235 L350,300 L400,300 L400,170 L350,170 L350,315 L100,315 L100,330')
        self.assertNotIn('opposing_straight_route_overlap', audit_geometry(root, data, classification)['issues'])
        path.set('d', 'M350,235 L350,300 L300,300 L300,171 L100,171 L100,330')
        self.assertNotIn('opposing_straight_route_overlap', audit_geometry(root, data, classification)['issues'])

    def test_exact_reversed_quadratic_route_is_rejected(self):
        root, data, classification = example()
        group(root, 'edge', 'a->c').find(NS + 'path').set(
            'd', 'M100,135 L100,160 Q100,170 110,170 L340,170 Q350,170 350,180 L350,200')
        group(root, 'edge', 'c->b').find(NS + 'path').set(
            'd', 'M350,235 L350,300 L110,300 L110,170 Q100,170 100,160 L80,160 L80,315 L100,315 L100,330')
        report = audit_geometry(root, data, classification)
        defects = report['issues']['opposing_curve_route_overlap']
        self.assertEqual(len(defects), 1)
        self.assertEqual(defects[0]['kind'], 'Q')
        self.assertEqual(report['route_sharing']['opposing_curve_overlaps'], 1)

    def test_input_output_same_direction_quadratic_overlap_is_rejected(self):
        root, data, classification = example()
        group(root, 'edge', 'a->c').find(NS + 'path').set(
            'd', 'M100,135 L100,160 Q100,170 110,170 L340,170 Q350,170 350,180 L350,200')
        group(root, 'edge', 'c->b').find(NS + 'path').set(
            'd', 'M350,235 L350,300 L100,300 L100,160 Q100,170 110,170 L300,170 L300,315 L100,315 L100,330')
        report = audit_geometry(root, data, classification)
        self.assertNotIn('opposing_curve_route_overlap', report['issues'])
        self.assertEqual(report['route_sharing']['opposing_curve_overlaps'], 0)
        self.assertIn('Q', {d['kind'] for d in report['issues']['input_output_route_overlap']})

    def test_input_output_detects_a_subdivided_quadratic(self):
        root, data, classification = example()
        group(root, 'edge', 'a->c').find(NS + 'path').set(
            'd', 'M100,135 L100,160 Q100,170 110,170 L340,170 Q350,170 350,180 L350,200')
        group(root, 'edge', 'c->b').find(NS + 'path').set(
            'd', 'M350,235 L90,235 L100,160 Q100,165 102.5,167.5 L100,330')
        report = audit_geometry(root, data, classification)
        self.assertEqual(report['route_sharing']['input_output_pairs_checked'], 1)
        self.assertEqual([d['kind'] for d in report['issues']['input_output_route_overlap']], ['Q'])

    def test_short_shared_segment_below_half_a_point_is_rejected(self):
        root, data, classification = example()
        group(root, 'edge', 'c->b').find(NS + 'path').set(
            'd', 'M350,235 L90,235 L90,170 L100.25,170 L100,330')
        report = audit_geometry(root, data, classification)
        self.assertEqual(report['route_sharing']['input_output_overlaps'], 1)

    def test_crossing_is_not_a_shared_lane(self):
        root, data, classification = example()
        group(root, 'edge', 'c->b').find(NS + 'path').set(
            'd', 'M350,235 L350,300 L225,300 L225,150 L185,150 L185,310 L100,310 L100,330')
        report = audit_geometry(root, data, classification)
        self.assertEqual(report['route_sharing']['input_output_overlaps'], 0)


if __name__ == '__main__':
    unittest.main()
