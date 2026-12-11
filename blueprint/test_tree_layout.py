"""Semantic checks for the complete ungrouped view and frozen-cache boundary."""

import copy
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch
import xml.etree.ElementTree as ET

import build
from geometry import NS, audit_geometry, assert_geometry
from global_tree import render


def problem():
    return {'meta': {'groups': ['First', 'Second'], 'freezeDate': '2026-12-11'},
            'nodes': [dict(id=key, title=key, group=group, needs=deps,
                           status='proved', paperLabel='Test')
                      for key, group, deps in [('a', 'First', []), ('b', 'Second', []),
                                                ('c', 'First', ['a', 'b']),
                                                ('target', 'Second', ['a', 'c'])]]}


@unittest.skipUnless(shutil.which('dot') and shutil.which('neato'), 'Graphviz required')
class TreeLayoutTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = problem()
        cls.svg, cls.metrics = render(cls.data)

    def test_shared_prerequisites_are_single_nodes_and_all_edges_remain(self):
        groups = list(self.svg.iter(NS + 'g'))
        nodes = [g.find(NS + 'title').text for g in groups if g.get('class') == 'node']
        edges = [g.find(NS + 'title').text for g in groups if g.get('class') == 'edge']
        self.assertEqual(len(nodes), len(set(nodes)))
        self.assertEqual(set(nodes), {'a', 'b', 'c', 'target'})
        self.assertEqual(set(edges), {'a->c', 'b->c', 'a->target', 'c->target'})
        self.assertFalse(any(g.get('class') in ('proof-area', 'proof-panel') for g in groups))
        report = assert_geometry(self.svg, self.data)
        self.assertEqual(report['issue_counts'], {})
        self.assertEqual(report['direction_checks']['bottom_exits'], 4)
        self.assertEqual(report['direction_checks']['top_entries'], 4)

    def test_global_order_is_checked_across_original_proof_groups(self):
        svg = copy.deepcopy(self.svg)
        group = next(g for g in svg.iter(NS + 'g') if g.get('id') == 'node-b')
        shape = group.find('.//' + NS + 'ellipse')
        target = next(g for g in svg.iter(NS + 'g') if g.get('id') == 'node-c')
        shape.set('cy', str(float(target.find('.//' + NS + 'ellipse').get('cy')) + 100))
        defects = audit_geometry(svg, self.data)['issues']['prerequisite_not_above']
        self.assertTrue(any(x['source'] == 'b' and x['target'] == 'c' for x in defects))

    def test_ungrouped_mode_rejects_a_hidden_grouping_frame(self):
        svg = copy.deepcopy(self.svg)
        area = ET.SubElement(svg.find(NS + 'g'), NS + 'g',
                             {'class': 'proof-area', 'id': 'area-fake'})
        ET.SubElement(area, NS + 'rect', {'x': '0', 'y': '0', 'width': '5', 'height': '5'})
        self.assertTrue(audit_geometry(svg, self.data)['issues']['inventory'])

    def test_ungrouped_mode_still_rejects_nodes_outside_the_view(self):
        svg = copy.deepcopy(self.svg)
        svg.set('viewBox', '0 0 1 1')
        self.assertTrue(audit_geometry(svg, self.data)['issues']['node_outside_viewbox'])

    def test_ordinary_render_reuses_cache_and_repaints_ready_inputs(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'milestones.json').write_text(json.dumps(self.data))
            (root / 'frozen.json').write_text(json.dumps(build.structure(self.data)))
            (root / 'dependency_tree_layout.json').write_text(json.dumps(build.layout_data(self.svg)))
            files = {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                     for name in ('frozen.json', 'dependency_tree_layout.json')}
            lock = dict(nodes=4, edges=4, files=files)
            (root / 'dependency_tree.lock.json').write_text(json.dumps(lock))
            frozen = {name: (root / name).read_bytes() for name in (*files, 'dependency_tree.lock.json')}
            data = copy.deepcopy(self.data)
            data['nodes'][2]['status'] = 'open'
            with patch.object(build, 'HERE', root), \
                    patch('subprocess.run', side_effect=AssertionError('ordinary build invoked Graphviz')), \
                    patch('route_layout.route_edges', side_effect=AssertionError('ordinary build rerouted')):
                result = ET.fromstring(build.fixed_graph(data, 'tree'))
                changed = next(g for g in result.iter(NS + 'g') if g.get('id') == 'node-c')
                self.assertEqual(changed.get('data-inputs-formalized'), 'true')
                self.assertEqual(changed.find('.//' + NS + 'ellipse').get('fill'), '#ffffff')
                self.assertEqual(changed.find('.//' + NS + 'ellipse').get('stroke'), '#263341')
                stale = copy.deepcopy(data)
                stale['nodes'][2]['needs'] = ['a']
                with self.assertRaisesRegex(AssertionError, 'Frozen structure changed'):
                    build.fixed_graph(stale, 'tree')
            self.assertEqual({name: (root / name).read_bytes() for name in frozen}, frozen)

    def test_explicit_generation_rejects_changed_mathematical_structure_first(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'frozen.json').write_text(json.dumps(build.structure(self.data)))
            changed = copy.deepcopy(self.data)
            changed['nodes'][0]['title'] = 'A different mathematical action'
            with patch.object(build, 'HERE', root), \
                    patch('global_tree.render', side_effect=AssertionError('generation ran too early')):
                with self.assertRaisesRegex(AssertionError, 'cannot change the mathematical structure'):
                    build.refresh_tree_layout(changed, 'Authorized second view')
            self.assertFalse((root / 'dependency_tree_layout.json').exists())


if __name__ == '__main__':
    unittest.main()
