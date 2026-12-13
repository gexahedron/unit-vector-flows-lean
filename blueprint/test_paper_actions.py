"""Checks for the v2 proof, the wider manuscript report and both published views."""

from collections import Counter
import copy
import json
from pathlib import Path
import re
import unittest

import paper_actions as paper


HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


class PaperActionsTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads((HERE / 'milestones.json').read_text())
        cls.nodes = {n['id']: n for n in cls.data['nodes']}
        cls.registry = json.loads((HERE / 'v2-actions.json').read_text())
        cls.extras = json.loads((ROOT / 'docs/v2-consequences.json').read_text())
        cls.registry['results'].extend(cls.extras)
        cls.source = json.loads((HERE / 'math-references.json').read_text())['sources']['manuscript']
        cls.tex = (ROOT / cls.source['tex']).read_text()
        cls.results = paper.manuscript_results(cls.tex)
        cls.report = paper.add_paper_actions(cls.data, cls.source)
        cls.proof = cls.data['paper']

    def test_only_the_proof_is_published_in_the_diagrams(self):
        entries = self.proof['results']
        labels = {row['label'] for row in entries}
        self.assertEqual(self.proof['total'], 20)
        self.assertEqual(self.report['total'], 23)
        self.assertEqual(set(self.results) - labels, {row['label'] for row in self.extras})
        self.assertEqual(entries[-1]['label'], 'thm:intersection')
        self.assertEqual(entries[-1]['number'], '6.4')
        self.assertTrue(all(set(r['uses']) <= labels for r in entries))
        self.assertFalse(any(r['kind'] == 'conjecture' for r in self.report['results']))
        self.assertEqual(set(self.proof['links']), self.nodes.keys())
        self.assertTrue(all(set(v['labels']) <= labels for v in self.proof['links'].values()))

    def test_embedded_data_and_status_in_both_built_views(self):
        for name in ['index.html', 'dependency-tree.html']:
            html = (HERE / name).read_text()
            payload = json.loads(re.search(r'^const data = (.*);$', html, re.M)[1])
            self.assertEqual(payload['paper'], self.proof)
            self.assertIn(f"Proof results · {self.proof['matched']}/{self.proof['total']} matched", html)
            self.assertEqual([n['id'] for n in payload['nodes']], list(self.nodes))

    def test_manuscript_report_includes_the_same_claims_and_hypotheses(self):
        markdown = (ROOT / 'docs/v2-results.md').read_text()
        self.assertIn(f"{self.report['matched']} of {self.report['total']} ({self.report['percent']})", markdown)
        for r in self.report['results']:
            self.assertIn(f"### {r['kind'].title()} {r['number']} · {r['title']}", markdown)
            for a in r['actions']:
                self.assertIn(f"**{paper.STATUS[a['status']]}** · {a['statement']}", markdown)
                if a['mode'] == 'node' and self.nodes[a['id']].get('assumptions'):
                    self.assertIn(self.nodes[a['id']]['assumptions'], markdown)

    def test_aggregate_credits_only_complete_results_once(self):
        rows = self.proof['results']
        self.assertEqual(Counter(r['status'] for r in rows), self.proof['counts'])
        self.assertEqual(self.proof['matched'], sum(
            all(a['status'] == 'proved' for a in r['actions']) for r in rows))
        self.assertEqual(paper.result_status([{'status':'proved'}, {'status':'open'}]), 'partial')
        self.assertEqual(paper.result_status([{'status':'proved'}, {'status':'partial'}]), 'partial')
        self.assertEqual(paper.result_status([{'status':'proved'}, {'status':'conditional'}]), 'conditional')
        self.assertEqual(self.results['lem:triangle-lift']['number'], '5.2')
        self.assertIn(r'\label{eq:triangle-lift}', self.results['lem:triangle-lift']['tex'])

    def test_effect_of_status_updates_is_limited_to_the_alias(self):
        nodes = copy.deepcopy(self.nodes)
        nodes['target']['status'] = 'proved'
        results = paper.compile_paper(self.registry, self.results, nodes)
        by_label = {r['label']:r for r in results['results']}
        self.assertEqual(by_label['thm:main']['status'], 'proved')
        self.assertEqual(by_label['cor:algebraic']['status'], 'open')
        self.assertEqual(by_label['lem:vanishing-end-caps']['status'], 'open')

    def test_drift_in_statement_or_inventory_requires_review(self):
        source = self.tex.replace('Every finite bridgeless graph admits', 'Every finite graph admits', 1)
        with self.assertRaisesRegex(AssertionError, 'changed v2 statement'):
            paper.compile_paper(self.registry, paper.manuscript_results(source), self.nodes)
        extra = r'\begin{lemma}\label{lem:new}New statement.\end{lemma}'
        with self.assertRaisesRegex(AssertionError, 'Unmapped'):
            paper.compile_paper(self.registry, paper.manuscript_results(self.tex + extra), self.nodes)
        self.assertEqual(paper.manuscript_results(self.tex + '\n% ' + extra), self.results)
        with self.assertRaisesRegex(AssertionError, 'Duplicate v2 label'):
            paper.manuscript_results(self.tex + extra + extra)
        with self.assertRaisesRegex(AssertionError, 'Missing v2 statement label'):
            paper.manuscript_results(self.tex + r'\begin{lemma}X\end{lemma}')

    def test_reject_stale_declarations_and_false_matches(self):
        for edits in [dict(lean=[]), dict(lean=['JainFirst/Graph.lean#IsUnitFlow']),
                      dict(lean=['JainFirst/Graph.lean#missing']), dict(support=['missing']),
                      dict(support=['target']), dict(gap='Cannot also be a match')]:
            registry = copy.deepcopy(self.registry)
            registry['results'][1]['actions'][0].update(edits)
            with self.subTest(edits=edits), self.assertRaises(AssertionError):
                paper.compile_paper(registry, self.results, self.nodes)
        registry = copy.deepcopy(self.registry)
        registry['sourceSha256']['JainFirst/Graph.lean'] = '0' * 64
        with self.assertRaisesRegex(AssertionError, 'Review v2 Lean evidence'):
            paper.compile_paper(registry, self.results, self.nodes)

    def test_missing_or_duplicate_action_and_circular_uses_fail(self):
        for actions in ([], self.registry['results'][0]['actions'] * 2):
            registry = copy.deepcopy(self.registry)
            registry['results'][0]['actions'] = actions
            with self.assertRaises(AssertionError):
                paper.compile_paper(registry, self.results, self.nodes)
        report = copy.deepcopy(self.report)
        report['results'][1]['uses'] = ['thm:main']
        with self.assertRaisesRegex(AssertionError, 'Circular paper argument'):
            paper.proof_results(report)

    def test_nearest_downstream_use_does_not_create_new_proof_edges(self):
        nodes = {'a':dict(needs=[]), 'b':dict(needs=['a']), 'c':dict(needs=['b'])}
        before = copy.deepcopy(nodes)
        rows = [dict(label='one', actions=[dict(id='b',mode='node',support=[])]),
                dict(label='two', actions=[dict(id='c',mode='node',support=[])])]
        links = paper.graph_links(rows, nodes)
        self.assertEqual(links['a'], dict(direct=False,labels=['one']))
        self.assertEqual(links['c'], dict(direct=True,labels=['two']))
        self.assertEqual(nodes, before)


if __name__ == '__main__':
    unittest.main()
