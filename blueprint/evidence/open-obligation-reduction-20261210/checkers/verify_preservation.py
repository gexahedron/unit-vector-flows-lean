#!/usr/bin/env python3
"""Verify reconstruction preservation independently of its migration script."""
import argparse, hashlib, json, re, subprocess
from collections import Counter
from pathlib import Path

def sha(b): return hashlib.sha256(b).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--repo',type=Path,required=True);ap.add_argument('--integration-base',default='66fd24c6e772ed443a11acc99ccca074eee4425a');a=ap.parse_args();r=a.repo
 base='66fd24c6e772ed443a11acc99ccca074eee4425a';p=r/'blueprint/evidence/open-obligation-reduction-20261210'
 def old(f):return json.loads(subprocess.check_output(['git','show',base+':'+f],cwd=r))
 def new(f):return json.loads((r/f).read_text())
 before=old('blueprint/milestones.json');after=new('blueprint/milestones.json');ledger=new(str(p.relative_to(r)/'ledger.json'))
 A={n['id']:n for n in before['nodes']};B={n['id']:n for n in after['nodes']}
 removed=set(ledger['removedOpen'])|set(ledger['removedProved']);changed=set(ledger['changedSurvivingNodes'])
 assert A.keys()-B.keys()==removed and not B.keys()-A.keys()
 assert {k for k in B if B[k]!=A[k]}==changed
 assert all(A[k]==B[k] for k in B.keys()-changed)
 assert len(changed)==19 and len(B.keys()-changed)==760
 assert Counter(n['status'] for n in before['nodes'])=={'proved':608,'open':169,'conditional':14}
 assert Counter(n['status'] for n in after['nodes'])=={'proved':615,'open':155,'conditional':9}
 hist=new('blueprint/atomic/history/open-obligation-reduction-20261210-before.json')
 assert all(hist['originalNodes'][k]==A[k] for k in changed|removed)
 oldcat={n['id']:n for n in old('blueprint/atomic/catalogue.json')['nodes']};cat={n['id']:n for n in new('blueprint/atomic/catalogue.json')['nodes']}
 assert cat.keys()==oldcat.keys()
 assert all(cat[k]==oldcat[k] for k in cat if k not in changed)
 audit0=old('blueprint/evidence/complete-source-audit.json');audit=new('blueprint/evidence/complete-source-audit.json')
 assert all(audit['sourceSha256'].get(k)==v for k,v in audit0['sourceSha256'].items())
 assert all(audit['activeContracts'][k]==audit0['activeContracts'][k] for k in B.keys()-changed)
 assert all(sha((r/k).read_bytes())==v for k,v in audit['sourceSha256'].items())
 def walk(d):
  yield d
  for c in d['children']:yield from walk(c)
 def groups(d,typ):return {x['attributes']['id']:x for x in walk(d) if x['attributes'].get('class')==typ}
 x=old('blueprint/frozen_layout.json');y=new('blueprint/frozen_layout.json')
 xn,yn=groups(x,'node'),groups(y,'node');assert xn.keys()-yn.keys()=={'node-'+k for k in removed}
 assert all(yn[k]==xn[k] for k in yn)
 xe,ye=groups(x,'edge'),groups(y,'edge');assert all(ye[k]==xe[k] for k in xe.keys()&ye.keys())
 assert groups(x,'proof-area')==groups(y,'proof-area')
 areas0=old('blueprint/layout_areas.json');areas=new('blueprint/layout_areas.json')
 for area in areas0['areas']:
  for pan in area['panels']:pan['nodeIds']=[k for k in pan['nodeIds'] if k not in removed]
 assert areas0==areas
 # Independently check all required paths, acyclicity and honest statuses.
 visited=set();active=set()
 def visit(k):
  assert k in B and k not in active,k
  if k in visited:return
  active.add(k)
  n=B[k]
  if n['status']=='proved':assert all(B[d]['status']=='proved' for d in n['needs'])
  if n['status']=='conditional':assert any(B[e['node']]['status']!='proved' for e in n['conditionalOn'])
  for d in n['needs']:visit(d)
  active.remove(k);visited.add(k)
 visit('target');assert visited==B.keys()
 # No code/controller, paper or template was changed by reconstruction.
 names=subprocess.check_output(['git','diff','--name-only',a.integration_base],cwd=r,text=True).splitlines()
 peer_paths=subprocess.check_output(['git','diff','--name-only',base,a.integration_base],cwd=r,text=True).splitlines()
 assert all((r/f).read_bytes()==subprocess.check_output(['git','show',a.integration_base+':'+f],cwd=r) for f in peer_paths)
 assert all(n.startswith('blueprint/') or n in ['README.md','leftover_plan.md'] for n in names)
 assert not any(n in ['blueprint/build.py','blueprint/template.html','blueprint/organized_layout.py'] or n.endswith('.lean') for n in names)
 html=(r/'blueprint/index.html').read_text();svg=(r/'blueprint/dependency_graph.svg').read_text()
 assert 'Formalized (615)' in html and 'Open (155)' in html and 'Conditional (9)' in html
 # The generated payload has exactly the active records; archival HTML is separate.
 m=re.search(r'<script[^>]*id="blueprint-data"[^>]*>(.*?)</script>',html,re.S)
 if m:
  payload=json.loads(m.group(1));assert {n['id'] for n in payload['nodes']}==B.keys()
 # Hash binding for reconstruction inputs and review outputs.
 report={'result':'PASS','baseCommit':base,'integrationBase':a.integration_base,'preservedPeerPaths':peer_paths,'countsBefore':dict(Counter(n['status'] for n in A.values())),
  'countsAfter':dict(Counter(n['status'] for n in B.values())),'removedOpen':len(ledger['removedOpen']),
  'promotedOpen':len(ledger['promotedOpen']),'releasedConditional':len(ledger['releasedConditional']),
  'newOpenActions':0,'changedSurvivingNodeRecords':19,'unchangedSurvivingNodeRecords':760,'preservedNodeGeometries':len(yn),
  'preservedOldEdgeGeometries':len(xe.keys()&ye.keys()),'newEdges':len(ye.keys()-xe.keys()),
  'preservedPriorSourceHashes':len(audit0['sourceSha256']),'verifiedSourceHashes':len(audit['sourceSha256']),
  'targetClosureAndDag':True,'paperLeanControllersTemplateUnchanged':True,
  'files':{f:sha((r/f).read_bytes()) for f in names if f!=str(p.relative_to(r)/'preservation-verification.json')},
  'scope':'Structural/source preservation verification, not new Lean compilation or proof acceptance.'}
 (p/'preservation-verification.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps({k:v for k,v in report.items() if k not in ['files']},indent=2))
if __name__=='__main__':main()
