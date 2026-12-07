#!/usr/bin/env python3
"""Verify PR 74 source-only integration without invoking Lean or restoring caches."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repo', type=Path, default=Path(__file__).resolve().parents[4])
parser.add_argument('--main', help='Main commit/ref to compare; defaults to the integrated main pin')
parser.add_argument('--output', type=Path)
args = parser.parse_args()
repo = args.repo.resolve()
base = Path(__file__).resolve().parent
context = json.loads((base / 'context.json').read_text())
main = args.main or context['integrated_main']
def sh(data): return hashlib.sha256(data).hexdigest()
def git(*a): return subprocess.check_output(['git', '-C', str(repo), *a])
def require(ok, label):
    if not ok: raise ValueError(label)
def unpack(name):
    raw = gzip.decompress((base / name).read_bytes())
    require(sh(raw) == context['durable_inputs'][name]['uncompressed_sha256'], 'durable input ' + name)
    return json.loads(raw)
actual = unpack('actual-import-closure.json.gz')
manifest = unpack('artifact-manifest.json.gz')
bindings = unpack('source-bindings.json.gz')
require(sh(gzip.decompress((base/'actual-import-closure.json.gz').read_bytes())) ==
        manifest['files']['exact-import-closure.json']['sha256'], 'provider member binding')
require(actual['compiler_sha256'] == context['compiler_sha256'], 'compiler pin')
project = {m:row for m,row in actual['modules'].items() if m == 'JainFirst' or m.startswith('JainFirst.')}
require(len(actual['modules']) == 9641 and len(project) == 1461, 'full actual closure counts')
# Independently rebind every consumed project source to the immutable proof Git objects.
paths = {m:m.replace('.', '/') + '.lean' for m in project}
requests = ''.join(context['proof_source'] + ':' + p + '\n' for p in paths.values()).encode()
raw = subprocess.check_output(['git','-C',str(repo),'cat-file','--batch'], input=requests)
offset = 0
for m, path in paths.items():
    end = raw.index(b'\n', offset)
    header = raw[offset:end].split()
    require(len(header) == 3 and header[1] == b'blob', 'proof Git source ' + path)
    length = int(header[2]); data = raw[end+1:end+1+length]; offset = end+length+2
    require(sh(data) == project[m]['source_sha256'], 'proof epoch source ' + path)
    require(sh((repo/path).read_bytes()) == project[m]['source_sha256'], 'integrated consumed source ' + path)
require(offset == len(raw), 'complete Git source batch')
for category in ['configuration','owned_sources','parent_sources','paper']:
    for path, digest in bindings[category].items():
        require(sh((repo/path).read_bytes()) == digest, category + ' ' + path)
# The exact parent epoch is separately retained, including parents outside this import closure.
for path, digest in bindings['parent_sources'].items():
    require(sh(git('show',context['parent_source']+':'+path)) == digest, 'parent original source ' + path)
for path, digest in bindings['paper'].items():
    require(sh(git('show',context['proof_source']+':'+path)) == digest, 'accepted paper epoch ' + path)
# Preserve every active blueprint/math/layout/header byte from the integrated main.
protected = []
for record in git('ls-tree','-rz','--full-tree',main,'--','blueprint').split(b'\0'):
    if not record: continue
    meta, path_b = record.split(b'\t',1)
    path = path_b.decode()
    if path.startswith('blueprint/evidence/'): continue
    require((repo/path).read_bytes() == git('show',main+':'+path), 'main blueprint preservation ' + path)
    protected.append(path)
nodes = {n['id']:n for n in json.loads((repo/'blueprint/milestones.json').read_text())['nodes']}
actions = ['continuation-analysis--parameter-data','cylindrical-continuation-energy--analytic-correction-bound']
require(all(nodes[a]['status'] == 'open' for a in actions), 'broad actions remain Open')
main_nodes = {n['id']:n for n in json.loads(git('show',main+':blueprint/milestones.json'))['nodes']}
require(all(nodes[a] == main_nodes[a] for a in actions), 'original action records preserved')
owned = set(bindings['owned_sources'])
allowed_exact = owned | set(bindings['paper']) | {
    context['contribution_manifest'],
    'blueprint/evidence/native-relative-continuation-curvature.md',
    'blueprint/evidence/native-relative-continuation-contract.md'}
changed = git('diff','--name-only','--no-renames',main).decode().splitlines()
unexpected = [p for p in changed if p not in allowed_exact and
              not p.startswith('blueprint/evidence/native-relative-continuation-curvature/')]
require(not unexpected, 'unrelated main differences: ' + repr(unexpected))
contribution = json.loads((repo/context['contribution_manifest']).read_text())
audit = 'JainFirst.Pairwise.NativeRelativeContinuationCurvatureAudit'
require(contribution['action'] == actions[1] and contribution['audits'] == [audit], 'single action/audit manifest')
require(set(contribution['roots']) == {p[:-5].replace('/','.') for p in owned
                                      if p != audit.replace('.','/')+'.lean'}, 'six implementation roots')
result = {
    'schema':'relative-continuation-pr74-executed-integration-guard/v1',
    'passed':True, 'integrated_main':git('rev-parse',main).decode().strip(),
    'integration_merge_commit':context['integration_merge_commit'],
    'checked_head':git('rev-parse','HEAD').decode().strip(),
    'proof_source':context['proof_source'], 'evidence_head':context['evidence_head'],
    'parent_source':context['parent_source'], 'run_id':47806765541, 'attempt':1,
    'artifact_id':16052889251, 'artifact_sha256':context['artifact_sha256'],
    'actual_import_modules':len(actual['modules']), 'project_sources_checked':len(project),
    'configuration_files_checked':len(bindings['configuration']),
    'owned_sources_checked':len(owned), 'parent_sources_checked':len(bindings['parent_sources']),
    'accepted_paper_files_checked':len(bindings['paper']),
    'protected_main_blueprint_files_checked':len(protected),
    'original_actions':{a:nodes[a]['status'] for a in actions},
    'unrelated_main_differences':unexpected, 'compiler_invoked':False,
    'scope':'Exact consumed project sources/configuration, retained parent sources, accepted TeX/PDF and unchanged active blueprint. Existing accepted strict evidence is reused; no fresh ancestor rebuild or action promotion.'}
if args.output:
    args.output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
