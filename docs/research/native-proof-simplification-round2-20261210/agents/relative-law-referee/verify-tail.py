#!/usr/bin/env python3
"""Independent bounded control and direct-import reconciliation; no artifact code execution."""
import collections,hashlib,json,pathlib,subprocess,zipfile
R=pathlib.Path(__file__).resolve().parent
P=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean/blueprint/evidence/initial-relative-chain-law-20261209/acceptance-candidate/run-48417844523-attempt1');X=P/'extracted'
read=lambda f:json.loads((X/f).read_bytes());sha=lambda b:hashlib.sha256(b).hexdigest()
SOURCE='70f879b8eedad0d8814643051272a71b029b7fcc';I='JainFirst.Pairwise.NativeAllStageRetainedConservation';A='JainFirst.Unconditional.InitialRelativeChainLaw.Audit'
frozen=read('qualification/frozen-inputs.json');ad=read('qualification/admission.json');records=read('run/strict-results.json')['records'];out={'result':'INCOMPLETE','checks':{}}
controls=0
for name in ['qualification/current-controls.json','qualification/logical-controls.json']:
 d=read(name);assert d['source_commit']==SOURCE and len(d['files'])==6
 for rel,row in d['files'].items():
  b=(X/'source'/rel).read_bytes();assert sha(b)==row['sha256']==frozen[row['path']]
  assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==row['git_blob'];controls+=1
out['checks']['all_twelve_current_logical_controls']={'result':'PASS','rows':controls}
borrowed=read('run/strict-inherited.json');assert borrowed['inputs_stable'] is True
sources={row['source']:row['sha256'] for row in borrowed['borrowed'].values()};assert len(sources)==19986 and set(sources)==set(ad['project_namespace_files'])
for dest,row in borrowed['borrowed'].items():
 assert row['sha256']==frozen[row['source']]
 assert dest.split('/strict/')[1]==row['source'].split('/.lake/build/lib/lean/')[1]
out['checks']['every_actual_borrowed_companion_bound']={'result':'PASS','companions':19986}
with zipfile.ZipFile('/tmp/jain-base-breaking-47977004173-independent/provider.zip') as z:
 old=json.loads(z.read('run-strict-results.json'));stdlib={p:h for record in old['records'] for p,h in record.get('imports_sha256',{}).items() if '/toolchain/lean-4.36.0-linux/lib/lean/' in p}
fresh={}
for rec in records:
 for rel,h in rec['outputs_sha256'].items():fresh[rel]=h
roles=collections.Counter()
for rec in records:
 for path,h in rec['imports_sha256'].items():
  if path in borrowed['borrowed']:
   assert borrowed['borrowed'][path]['sha256']==h;roles['qualified_inherited']+=1
  elif '/strict/'+I.replace('.','/')+'.' in path:
   assert fresh['strict/'+I.replace('.','/')+path.split('/'+I.replace('.','/'))[1]]==h;roles['fresh_implementation']+=1
  else:
   assert path in stdlib and stdlib[path]==h;roles['pinned_toolchain_correlated_to_original_fresh_receipts']+=1
assert roles=={'qualified_inherited':18,'fresh_implementation':6,'pinned_toolchain_correlated_to_original_fresh_receipts':18}
out['checks']['all_fresh_direct_import_occurrences']={'result':'PASS','roles':dict(roles)}
# Cross-contribution source continuity only: PR162's six new owned files match
# its accepted packet. This tail does not re-audit PR162's historical dependencies.
T=pathlib.Path('/Users/n.ulyanov/.codex/worktrees/trine-profile-breaking-20261209/unit-vector-flows-lean');TP=T/'blueprint/evidence/trine-profile-breaking-20261209/accepted/run-48401085557-attempt1'
M=json.loads((TP/'manifest.json').read_bytes());paths={p:h for p,h in M['source_sha256'].items() if p.startswith('JainFirst/')}
for p,h in paths.items():assert sha((T/p).read_bytes())==h
out['checks']['PR162_owned_sources_still_match_accepted_packet']={'result':'PASS','files':len(paths),'note':'This is source compatibility, not a second complete audit of PR162 historical evidence.'}
out['result']='PASS';(R/'verification-tail.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
