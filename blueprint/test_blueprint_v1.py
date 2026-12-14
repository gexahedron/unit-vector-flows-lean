"""Both views of each earlier manuscript must describe the same proof."""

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


class EarlierManuscriptChecks:
    @classmethod
    def setUpClass(cls):
        cls.data = read(f'milestones{cls.suffix}.json')
        cls.nodes = {n['id']: n for n in cls.data['nodes']}
        cls.ready = {k for k, n in cls.nodes.items()
                     if n['status'] == 'open'
                     and all(cls.nodes[d]['status'] == 'proved' for d in n['needs'])}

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
        for lock in (f'frozen.lock{self.suffix}.json', f'dependency_tree.lock{self.suffix}.json'):
            for name, digest in read(lock)['files'].items():
                self.assertTrue(name.endswith(self.suffix + '.json'))
                self.assertEqual(hashlib.sha256((HERE / name).read_bytes()).hexdigest(), digest)
        self.assertEqual(build.structure(self.data), read(f'frozen{self.suffix}.json'))

    def test_real_pages_include_the_checked_sources_and_same_action_lists(self):
        expected = read(f'milestones{self.suffix}.json')
        build.add_math_references(expected)
        check_actions(expected, HERE.parent)
        counts = Counter(n['status'] for n in expected['nodes'])
        counts['inputs-formalized'] = len(self.ready)
        for name in (f'index{self.suffix}.html', f'dependency-tree{self.suffix}.html'):
            page = (HERE / name).read_text()
            payload = json.loads(page.split('const data = ', 1)[1].split(';\nconst nodes =', 1)[0])
            self.assertEqual(payload['mathReferences'], expected['mathReferences'])
            for actual, ref in zip(payload['nodes'], expected['nodes'], strict=True):
                self.assertEqual({k: actual[k] for k in ref}, ref)
            found = re.findall(r'data-status="([\w-]+)"[^>]*><i[^>]*></i>[^<]+\((\d+)\)</button>', page)
            self.assertEqual({k: int(v) for k, v in found}, dict(counts))

    def test_bold_nodes_match_unblocked_open_actions_in_both_diagrams(self):
        for name in (f'dependency_graph{self.suffix}.svg', f'dependency_tree{self.suffix}.svg'):
            svg = ET.parse(HERE / name)
            nodes = {g.attrib['id'].removeprefix('node-'): g for g in svg.iter('{' + build.SVG_NS + '}g')
                     if g.get('class') == 'node'}
            self.assertEqual(nodes.keys(), self.nodes.keys())
            self.assertEqual({k for k, g in nodes.items() if g.get('data-inputs-formalized') == 'true'},
                             self.ready)

    def test_work_guide_totals_and_starting_points(self):
        guide = (HERE / f'README{self.suffix}.md').read_text()
        areas = read(f'layout_areas{self.suffix}.json')['areas']
        for area in areas:
            counts = Counter(n['status'] for n in self.nodes.values() if n['group'] == area['title'])
            self.assertIn(f"#area={area['id']}) | {counts['proved']} | {counts['open']} | "
                          f"{counts['conditional']} | {counts['open'] + counts['conditional']} |", guide)
        starts = guide.split('## Where to start')[1].split('## What the proof')[0]
        self.assertEqual(set(re.findall(rf'index{self.suffix}\.html#([\w-]+)\)', starts)), self.ready)


class FirstManuscriptTests(EarlierManuscriptChecks, unittest.TestCase):
    suffix = '_v1'


class PairwiseManuscriptTests(EarlierManuscriptChecks, unittest.TestCase):
    suffix = '_v1_5'


class VersionNavigationTests(unittest.TestCase):
    def test_version_switch_preserves_view_and_view_switch_preserves_version(self):
        editions = {'': 'v2', '_v1': 'v1', '_v1_5': 'v1.5'}
        for view in ('index', 'dependency-tree'):
            for suffix in editions:
                name = view + suffix + '.html'
                page = (HERE / name).read_text()
                switches = re.findall(r'<a class="edition" href="([^"]+)"[^>]*>([^<]+)</a>',
                                      page.split('</header>')[0])
                self.assertCountEqual(switches, [(view + ext + '.html', label)
                                                 for ext, label in editions.items() if ext != suffix])
                self.assertIn(f'href="{name}" aria-current="page"', page)
                self.assertEqual(set(re.findall(r'class="view-option" href="([^"]+)"', page)),
                                 {f'{base}{suffix}.html' for base in ('index', 'dependency-tree')})
                self.assertEqual(page.count("a.href='../'+path;"), 1)
