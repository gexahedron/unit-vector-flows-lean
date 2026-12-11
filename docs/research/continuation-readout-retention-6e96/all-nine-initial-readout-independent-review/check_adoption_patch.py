from pathlib import Path
import ast, hashlib, json, re

root = Path('/tmp/jain-6e96-all-nine-initial-selection-review')
old = (root / 'production/Consumer.lean').read_bytes()
patch_bytes = (root / 'bundle-docs/Consumer.proposed.patch').read_bytes()
patch = patch_bytes.decode().splitlines(keepends=True)
lines = old.decode().splitlines(keepends=True)
result = []
cursor = 0
i = 2
hunks = []
while i < len(patch):
    match = re.fullmatch(r'@@ -(\d+),(\d+) \+(\d+),(\d+) @@\n', patch[i])
    assert match, patch[i]
    old_start, old_count, new_start, new_count = map(int, match.groups())
    assert old_start - 1 >= cursor
    result.extend(lines[cursor:old_start - 1])
    cursor = old_start - 1
    i += 1
    consumed = added = 0
    while i < len(patch) and not patch[i].startswith('@@ '):
        line = patch[i]
        if line[0] in ' -':
            assert lines[cursor] == line[1:], (cursor, lines[cursor], line)
            cursor += 1
            consumed += 1
        if line[0] in ' +':
            result.append(line[1:])
            added += 1
        assert line[0] in ' +-'
        i += 1
    assert (consumed, added) == (old_count, new_count)
    hunks.append([old_start, old_count, new_start, new_count])
result.extend(lines[cursor:])
new = ''.join(result).encode()
prov = json.loads((root / 'bundle-docs/PROVENANCE.json').read_text())
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()
assert len(new) == prov['candidate_consumer_patch']['new']['bytes']
assert sha(new) == prov['candidate_consumer_patch']['new']['sha256']
assert blob(new) == prov['candidate_consumer_patch']['new']['git_blob']
# Reverse just the two disclosed operations, independently of patch context.
updated = new.decode()
new_import = 'public import JainFirst.Unconditional.ContinuationClassLocalConstancy.InitialReadoutConsumer\n'
assert updated.count(new_import) == 1
updated = updated.replace(new_import, '', 1)
old_body = '''  obtain ⟨c, hc, hRegular⟩ := exists_oneParameter_for_paperContinuations_mem_open
    hQ W ordinaryAxes F aL hWeight problems hB hne
  exact ⟨c, hc, hRegular,
    same_selected_parameter_has_localConstant_classes hQ W ordinaryAxes F aL problems hRegular⟩'''
new_body = '''  exact exists_original_regular_parameter_with_class_constancy_from_initialReadout
    hQ W ordinaryAxes F aL hWeight problems hB hne'''
assert updated.count(new_body) == 1
assert updated.replace(new_body, old_body, 1).encode() == old
ns = {}
tool = (root / 'check_erased_contracts.py').read_text()
exec(tool[:tool.index('pd={}')], ns)
clean, decls, norm = ns['clean'], ns['decls'], ns['norm']
adopt = root / 'adoption/InitialReadoutConsumer.lean'
commands = decls(adopt)
new_header = commands['exists_original_regular_parameter_with_class_constancy_from_initialReadout'][0].split(':=',1)[0]
old_header = decls(root / 'production/Consumer.lean')['exists_original_regular_parameter_with_class_constancy'][0].split(':=',1)[0]
assert norm(new_header.replace('exists_original_regular_parameter_with_class_constancy_from_initialReadout','exists_original_regular_parameter_with_class_constancy')) == norm(old_header)
ac = clean(adopt.read_text())
assert ac.count('exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_open') == 1
assert 'public import JainFirst.Unconditional.ContinuationClassLocalConstancy.Main' in ac
assert 'import JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer' not in ac
for f in (root/'candidate').glob('*.lean'):
    assert not re.search(r'\b(sorry|admit)\b', clean(f.read_text())), f
assert not re.search(r'\b(sorry|admit)\b', ac)
for f in [root/'check_erased_contracts.py', root/'check_primary_correspondence.py', Path(__file__), root/'bundle-docs/check-project-source-closure.py']:
    ast.parse(f.read_text())
report = {
    'schema': 'independent-initial-readout-adoption-check-v1',
    'status': 'PASS source-only; proposal remains unapplied',
    'bundle_commit': '8173efa66ca14f45982370b4fc57bab05bdd706c',
    'source_sha256': sha(adopt.read_bytes()), 'bytes': len(adopt.read_bytes()), 'git_blob': blob(adopt.read_bytes()),
    'full_immutable_source_readback_matched': True,
    'weak_projection_header_identical_modulo_theorem_name_and_whitespace': True,
    'strong_selector_invocations': 1, 'imports_main_not_consumer': True,
    'patch_hunks_exact_context_matched': hunks,
    'patched_copy_bytes': len(new), 'patched_copy_sha256': sha(new), 'patched_copy_git_blob': blob(new),
    'reverse_only_import_and_one_proof_body_recovers_all_original_bytes': True,
    'production_consumer_modified': False, 'patched_copy_written': False,
    'core_and_adoption_source_no_sorry_or_admit': True,
    'python_ast_checks': 4, 'lean_or_lake_run': False,
    'independent_full_dependency_closure_execution': False,
    'independent_whole_repository_callsite_search': False
}
(root/'ADOPTION-CHECK.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
