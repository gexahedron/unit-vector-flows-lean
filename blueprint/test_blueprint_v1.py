"""Both published views must describe the same first-manuscript proof."""

from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import unittest
import xml.etree.ElementTree as ET

import build
from validate_v1 import check_actions


HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE / name).read_text())


class FirstManuscriptTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = read('milestones_v1.json')
        cls.nodes = {n['id']: n for n in cls.data['nodes']}
        cls.ready = {k for k, n in cls.nodes.items()
                     if n['status'] == 'open'
                     and all(cls.nodes[d]['status'] == 'proved' for d in n['needs'])}

    def test_version_switch_preserves_view_and_view_switch_preserves_version(self):
        for view in ('index', 'dependency-tree'):
            for suffix, other, label in [('', '_v1', 'v1'), ('_v1', '', 'v2')]:
                name = view + suffix + '.html'
                page = (HERE / name).read_text()
                self.assertIn(f'<a class="edition" href="{view}{other}.html"', page)
                self.assertIn(f'>{label}</a>', page.split('</header>')[0])
                self.assertIn(f'href="{name}" aria-current="page"', page)
                self.assertEqual(set(re.findall(r'class="view-option" href="([^"]+)"', page)),
                                 {f'{base}{suffix}.html' for base in ('index', 'dependency-tree')})
                self.assertEqual(page.count("a.href='../'+path;"), 1)

    def test_every_action_is_used_in_the_main_proof(self):
        seen = set()
        def visit(key):
            if key not in seen:
                seen.add(key)
                for dep in self.nodes[key]['needs']:
                    visit(dep)
        visit(self.data['meta']['proofRoot'])
        self.assertEqual(seen, set(self.nodes))
        self.assertEqual(self.nodes[self.data['meta']['proofRoot']]['paperResult'], 'thm:main')
        build.validate_action_inputs(self.data)
        build.validate_source_review(self.data)

    def test_edition_locks_are_independent(self):
        for lock in ('frozen.lock_v1.json', 'dependency_tree.lock_v1.json'):
            for name, digest in read(lock)['files'].items():
                self.assertTrue(name.endswith('_v1.json'))
                self.assertEqual(hashlib.sha256((HERE / name).read_bytes()).hexdigest(), digest)
        self.assertEqual(build.structure(self.data), read('frozen_v1.json'))

    def test_real_pages_include_the_checked_sources_and_same_action_lists(self):
        expected = read('milestones_v1.json')
        build.add_math_references(expected)
        check_actions(expected, HERE.parent)
        counts = Counter(n['status'] for n in expected['nodes'])
        counts['inputs-formalized'] = len(self.ready)
        for name in ('index_v1.html', 'dependency-tree_v1.html'):
            page = (HERE / name).read_text()
            payload = json.loads(page.split('const data = ', 1)[1].split(';\nconst nodes =', 1)[0])
            self.assertEqual(payload['mathReferences'], expected['mathReferences'])
            for actual, ref in zip(payload['nodes'], expected['nodes'], strict=True):
                self.assertEqual({k: actual[k] for k in ref}, ref)
            found = re.findall(r'data-status="([\w-]+)"[^>]*><i[^>]*></i>[^<]+\((\d+)\)</button>', page)
            self.assertEqual({k: int(v) for k, v in found}, dict(counts))

    def test_bold_nodes_match_unblocked_open_actions_in_both_diagrams(self):
        for name in ('dependency_graph_v1.svg', 'dependency_tree_v1.svg'):
            svg = ET.parse(HERE / name)
            nodes = {g.attrib['id'].removeprefix('node-'): g for g in svg.iter('{' + build.SVG_NS + '}g')
                     if g.get('class') == 'node'}
            self.assertEqual(nodes.keys(), self.nodes.keys())
            self.assertEqual({k for k, g in nodes.items() if g.get('data-inputs-formalized') == 'true'},
                             self.ready)

    def test_work_guide_totals_and_starting_points(self):
        guide = (HERE / 'README_v1.md').read_text()
        areas = read('layout_areas_v1.json')['areas']
        for area in areas:
            counts = Counter(n['status'] for n in self.nodes.values() if n['group'] == area['title'])
            self.assertIn(f"#area={area['id']}) | {counts['proved']} | {counts['open']} | "
                          f"{counts['conditional']} | {counts['open'] + counts['conditional']} |", guide)
        starts = guide.split('## Where to start')[1].split('## What the proof')[0]
        self.assertEqual(set(re.findall(r'index_v1.html#([\w-]+)\)', starts)), self.ready)
