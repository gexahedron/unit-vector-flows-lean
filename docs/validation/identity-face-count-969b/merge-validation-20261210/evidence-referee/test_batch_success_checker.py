#!/usr/bin/env python3
"""Lightweight independent batch-checker source/data rejection tests; no Lean/network."""
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
import warnings
import zipfile

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('batch_checker_under_test', ROOT / 'verify_batch_success.py')
M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
EVENT = 'd3f10a9b12f9b9e7b6347babf1a33c2dfcab2519'


class Packet:
    def __init__(self, files): self.files = files
    def namelist(self): return list(self.files)
    def read(self, name): return self.files[name]


class Check(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.base = M.js(M.C.git_content(M.BASE_CONTROL_COMMIT, M.C.CONTROL))
        cls.control = M.js(M.C.git_content(EVENT, M.C.CONTROL))
        closure, fringe = M.baseline_closure(cls.base)
        cls.allowed = set(closure) | set(fringe)
        cls.source = M.source_bindings(cls.control)
        cls.snapshots = {'source-snapshots/' + m.replace('.', '/') + '.lean': b for m, b in cls.source.items()}
        for path in list(cls.control['configuration_sha256']) + [cls.control['proof']['contribution']]:
            cls.snapshots['source-snapshots/' + path] = M.C.git_content(cls.control['source_commit'], path)

    def test_real_launched_source_control_passes(self):
        M.control_rules(self.base, self.control, self.allowed)
        self.assertEqual(M.source_bindings(self.control, Packet(self.snapshots)), self.source)

    def test_real_public_and_definition_inventory(self):
        required, bodies, private = M.C.source_inventory(self.source, self.control['proof']['expected']['roots'],
                                                        self.source[M.PREFIX + 'Audit'].decode())
        self.assertEqual((len(required), len(bodies), len(private)), (70, 6, 6))

    def test_frozen_audit_rejected_if_changed(self):
        c = copy.deepcopy(self.control); c['modules'][M.PREFIX + 'Audit']['sha256'] = '0' * 64
        with self.assertRaises(ValueError): M.control_rules(self.base, c, self.allowed)

    def test_unlisted_import_rejected(self):
        c = copy.deepcopy(self.control); r = c['modules'][M.PREFIX + 'ExactConjugacy']
        r['imports'] = sorted(r['imports'] + ['Mathlib.Analysis.Unlisted'])
        with self.assertRaises(ValueError): M.control_rules(self.base, c, self.allowed | {'Mathlib.Analysis.Unlisted'})

    def test_existing_import_deletion_rejected(self):
        c = copy.deepcopy(self.control); c['modules'][M.PREFIX + 'ExactConjugacy']['imports'].remove(
            self.base['modules'][M.PREFIX + 'ExactConjugacy']['imports'][0])
        with self.assertRaises(ValueError): M.control_rules(self.base, c, self.allowed)

    def test_donor_config_manifest_and_nonowned_record_rejected(self):
        mutations = [lambda c: c['donor'].update(run=1),
                     lambda c: c['configuration_sha256'].update({'tools/lean/ci.py': '0' * 64}),
                     lambda c: c['proof']['expected']['roots'].pop(),
                     lambda c: c['modules']['JainFirst.Unconditional.CrossBlock.Interface'].update(sha256='0' * 64)]
        for f in mutations:
            c = copy.deepcopy(self.control); f(c)
            with self.assertRaises(ValueError): M.control_rules(self.base, c, self.allowed)

    def test_source_archive_tamper_rejected(self):
        files = dict(self.snapshots); path = 'source-snapshots/' + (M.PREFIX + 'ExactConjugacy').replace('.', '/') + '.lean'
        files[path] += b'\n'
        with self.assertRaises(ValueError): M.source_bindings(self.control, Packet(files))

    def test_source_archive_extra_member_rejected(self):
        files = dict(self.snapshots); files['source-snapshots/JainFirst/Unowned.lean'] = b'--unowned'
        with self.assertRaises(ValueError): M.source_bindings(self.control, Packet(files))

    def test_raw_control_blob_identity_includes_whitespace(self):
        b = M.C.git_content(EVENT, M.C.CONTROL)
        self.assertEqual(M.js(b), M.js(b + b'\n'))
        self.assertNotEqual(M.C.git_blob(b), M.C.git_blob(b + b'\n'))

    def test_zip_duplicate_and_traversal_rejected(self):
        tmp = ROOT / '.batch-checker-tests'; tmp.mkdir(exist_ok=True)
        for members in [[('same', b'a'), ('same', b'b')], [('../escape', b'x')]]:
            with tempfile.TemporaryDirectory(dir=tmp) as d:
                p = Path(d) / 'invalid.zip'
                with warnings.catch_warnings():
                    warnings.simplefilter('ignore')
                    with zipfile.ZipFile(p, 'w') as z:
                        for name, b in members: z.writestr(name, b)
                with self.assertRaises(ValueError): M.C.zip_packet(p, M.sha(p.read_bytes()))

    def test_original_single_run_checker_unchanged(self):
        recorded = json.loads((ROOT / 'batch-checker-preflight.json').read_text())
        self.assertEqual(hashlib.sha256((ROOT / 'verify_compact_success.py').read_bytes()).hexdigest(),
                         recorded['original_checker_sha256'])


if __name__ == '__main__': unittest.main(verbosity=2)
