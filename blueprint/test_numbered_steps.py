"""The numbered steps of the manuscript belong to the same DAG in both views."""

from collections import defaultdict
import json
from pathlib import Path
import re
import unittest
import xml.etree.ElementTree as ET

from organized_layout import NS, label


HERE = Path(__file__).parent


def read(name):
    return json.loads((HERE / name).read_text())


def proof_statements():
    """Follow the shared theorem counter through the proof of Theorem 6.4."""
    tex = (HERE.parent / read('math-references.json')['sources']['manuscript']['tex']).read_text()
    tex = re.sub(r'(?<!\\)%[^\n]*', '', tex)
    pattern = (r'\\section\s*\{|\\begin\{(theorem|proposition|lemma|corollary|conjecture)\}'
               r'\s*(?:\[[^]]*\])?\s*\\label\{([^}]+)\}')
    section = serial = 0
    for kind, key in re.findall(pattern, tex):
        if not kind:
            section, serial = section + 1, 0
            continue
        serial += 1
        if kind in ('lemma', 'proposition', 'theorem'):
            yield key, f'{kind.title()} {section}.{serial}'
        if key == 'thm:intersection':
            break


class NumberedStepsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.nodes = {n['id']: n for n in read('milestones.json')['nodes']}
        cls.steps = {k: n for k, n in cls.nodes.items() if 'paperResult' in n}
        cls.by_result = defaultdict(set)
        for key, step in cls.steps.items():
            cls.by_result[step['paperResult']].add(key)

    def test_exact_paper_numbers_and_primary_citations(self):
        expected = dict(proof_statements())
        self.assertEqual(len(expected), 20)
        self.assertEqual(set(self.by_result), set(expected))
        refs = read('math-references.json')
        for key, step in self.steps.items():
            result = step['paperResult']
            self.assertEqual(step['paperLabel'], expected[result], key)
            first = refs['nodes'][key]['references'][0]
            self.assertEqual(refs['references'][first]['texLabel'], result, key)

    def test_each_step_is_an_actual_numbered_node_in_both_published_graphs(self):
        for page in ('index.html', 'dependency-tree.html'):
            html = (HERE / page).read_text()
            self.assertNotIn('id="paper-count"', html)
            svg = ET.fromstring(html[html.index('<svg '):html.index('</svg>')+6])
            groups = {g.get('id')[5:]: g for g in svg.iter(f'{{{NS}}}g') if g.get('class') == 'node'}
            self.assertEqual(groups.keys(), self.nodes.keys())
            for key, step in self.steps.items():
                lines = [text.text for text in groups[key].iter(f'{{{NS}}}text')]
                self.assertEqual(lines, label(step).splitlines(), (page, key))

    def test_independent_conclusions_are_separate_actions(self):
        for result, count in [('lem:triangle-classes', 3), ('lem:triangle-lift', 3),
                              ('lem:local-clean-circle', 4), ('lem:vertex', 2)]:
            self.assertEqual(len(self.by_result[result]), count)
        self.assertIn('vertex-scalar-square', self.nodes['vertex-zero-if']['needs'])
        self.assertIn('vertex-zero-if', self.nodes['vertex-zero']['needs'])
        self.assertIn('vertex-zero--dual-numbers', self.nodes['vertex-zero']['needs'])

    def test_transfers_reach_the_actual_graph_conclusion(self):
        for route in [
            ['cobordism-transfer', 'edge-replacement', 'terminal-kernel-witness'],
            ['vertex-zero', 'base-operator-zero', 'base-kernel-witness', 'terminal-kernel-witness'],
            ['terminal-kernel-witness', 'graph-intersection', 'target'],
            ['intersection', 'graph-intersection', 'target'],
            ['reduction', 'target'],
        ]:
            for parent, result in zip(route, route[1:]):
                self.assertIn(parent, self.nodes[result]['needs'])
        self.assertEqual(self.by_result['thm:intersection'], {'graph-intersection'})
        self.assertEqual(self.by_result['thm:main'], {'target'})

    def test_no_hidden_or_orphan_paper_steps(self):
        remaining, reached = ['target'], set()
        while remaining:
            key = remaining.pop()
            if key not in reached:
                reached.add(key)
                remaining.extend(self.nodes[key]['needs'])
        self.assertEqual(reached, self.nodes.keys())
        self.assertFalse(any(n['paperLabel'] == 'Conjecture 8.1' for n in self.nodes.values()))
