#!/usr/bin/env python3
"""Lightweight draft tests; no Lean, network, controller checkout or remote mutation."""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, ROOT / file)
    module = importlib.util.module_from_spec(spec); spec.loader.exec_module(module)
    return module


R = load('draft_rules_tests', 'identity-face-batch-rules.py')
B = load('draft_batch_tests', 'identity-face-batch.py')
C = json.loads((ROOT / 'baseline-control.json').read_text())
P = json.loads((ROOT / 'policy.json').read_text())
EXACT = R.OWNED_PREFIX + 'ExactConjugacy'
EXTRAS = P['allowed_owned_import_additions']
ALLOWED = {d for row in C['modules'].values() for d in row['imports']} | {
    n for row in EXTRAS.values() for n in row}


class Rules(unittest.TestCase):
    def candidate(self):
        value = copy.deepcopy(C); value['source_commit'] = 'a' * 40
        return value

    def validate(self, value, allowed=ALLOWED):
        return R.validate_control(C, value, allowed, EXTRAS)

    def test_exact_four_round_policy(self):
        R.validate_policy(P)
        bad = copy.deepcopy(P); bad['max_rounds'] = 5
        with self.assertRaises(ValueError): R.validate_policy(bad)

    def test_source_sha_only_update(self):
        self.assertEqual(self.validate(self.candidate()), [])

    def test_owned_proof_body_hash_update(self):
        c = self.candidate(); c['modules'][EXACT]['git_blob'] = 'b' * 40
        c['modules'][EXACT]['sha256'] = 'c' * 64
        self.assertEqual(self.validate(c), [EXACT])

    def test_exact_three_import_additions(self):
        c = self.candidate()
        c['modules'][EXACT]['imports'] = sorted(set(c['modules'][EXACT]['imports']) | set(EXTRAS[EXACT]))
        self.assertEqual(self.validate(c), [EXACT])

    def test_addition_requires_old_authenticated_closure(self):
        with self.assertRaises(ValueError): self.validate(self.candidate(), ALLOWED - {EXTRAS[EXACT][0]})

    def test_existing_import_cannot_be_removed(self):
        c = self.candidate(); c['modules'][EXACT]['imports'].pop()
        with self.assertRaises(ValueError): self.validate(c)

    def test_unlisted_import_rejected_even_if_existing(self):
        c = self.candidate(); name = 'Mathlib.Analysis.Unlisted'
        c['modules'][EXACT]['imports'] = sorted(c['modules'][EXACT]['imports'] + [name])
        with self.assertRaises(ValueError): self.validate(c, ALLOWED | {name})

    def test_audit_cannot_change(self):
        c = self.candidate(); c['modules'][R.OWNED_PREFIX + 'Audit']['sha256'] = 'd' * 64
        with self.assertRaises(ValueError): self.validate(c)

    def test_donor_config_frontier_manifest_frozen(self):
        changes = [lambda c: c['donor'].update(run=1),
                   lambda c: c['configuration_sha256'].update({'tools/lean/ci.py': '0' * 64}),
                   lambda c: c['warmup_stages'][0]['modules'].pop(),
                   lambda c: c['proof']['expected']['roots'].pop()]
        for change in changes:
            c = self.candidate(); change(c)
            with self.assertRaises(ValueError): self.validate(c)

    def test_nonowned_module_record_frozen(self):
        c = self.candidate(); c['modules']['JainFirst.Unconditional.CrossBlock.Interface']['git_blob'] = 'f' * 40
        with self.assertRaises(ValueError): self.validate(c)

    def test_export_preserves_strict_facets_and_all_receipts(self):
        owners = C['proof']['expected']['roots'] + C['proof']['expected']['audits']
        for path in ['guard.json', 'logs/full-contribution-fresh-build.log',
                     'state/latest.json', 'state/runs/123/strict-results.json',
                     'state/runs/123/strict-inherited.json',
                     'state/runs/123/logs/' + EXACT + '.log']:
            self.assertTrue(R.exportable(path, owners), path)
        for facet in ['.olean', '.olean.private', '.olean.server', '.ilean', '.ir', '.ir.sig']:
            self.assertTrue(R.exportable('state/runs/123/strict/' + EXACT.replace('.', '/') + facet, owners))

    def test_export_never_copies_source_cache_toolchain_or_paths_outside(self):
        owners = C['proof']['expected']['roots']
        for path in ['state/toolchains/x/lib/lean/Init.olean', 'source/.lake/build/a.olean',
                     '.lake/build/a.olean', '../guard.json', '/tmp/guard.json',
                     'state/runs/123/strict/JainFirst/Nonowned.olean']:
            self.assertFalse(R.exportable(path, owners), path)

    def test_duplicate_json_rejected(self):
        with self.assertRaises(ValueError): R.read_json('{"source":1,"source":2}')

    def test_baseline_tree_comparison_survives_json_roundtrip(self):
        # Regression for Python tuple -> JSON array: persisted and fresh trees
        # must retain the same representation before each subsequent round.
        t = {'JainFirst/Unchanged.lean': ['100644', 'blob', 'e' * 40]}
        self.assertEqual(json.loads(json.dumps(t)), t)

    def test_only_exact_marker_is_selected(self):
        tmp = ROOT / '.test-tmp'; tmp.mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=tmp) as directory:
            proc = Path(directory)
            for pid, marker in [('100', b'JAIN_PR262_BATCH_CHILD=owned\0'),
                                ('101', b'JAIN_PR262_BATCH_CHILD=owned-extra\0'),
                                ('102', b'OTHER=owned\0')]:
                (proc / pid).mkdir(); (proc / pid / 'environ').write_bytes(marker)
            self.assertEqual(B.marked_processes('owned', proc), [100])

    def test_original_check_restore_reference_hashes(self):
        for path, digest in P['unchanged_original_scripts_sha256'].items():
            b = (ROOT / ('reference-' + Path(path).name)).read_bytes()
            self.assertEqual(hashlib.sha256(b).hexdigest(), digest)

    def test_yaml_round_count_and_control_only_push_exclusion(self):
        text = (ROOT / 'identity-face-check-969b.yml').read_text()
        self.assertEqual(text.count('name: Run unchanged proof checks in round '), 4)
        self.assertEqual(text.count('name: Publish complete compact round '), 4)
        self.assertEqual(text.count('identity-face-batch.py bootstrap'), 1)
        self.assertEqual(text.count('identity-face-batch.py pack'), 1)
        push = text.split('    paths:\n', 1)[1].split('  workflow_dispatch:', 1)[0]
        self.assertNotIn("- 'ci/cache-transport/identity-face-969b.json'", push)
        self.assertIn('timeout-minutes: 150', text)
        self.assertIn('cancel-in-progress: false', text)


if __name__ == '__main__':
    unittest.main(verbosity=2)
