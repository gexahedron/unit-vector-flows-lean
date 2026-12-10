#!/usr/bin/env python3
import argparse,hashlib,json,pathlib,re
P='JainFirst.Unconditional.ContinuationIndexOneTopology.'
EXPECTED={P+'Openness':'2088b28e9a27307008297a48d878634ad71c930960c11c901524823f12d9ebaa',P+'Audit':'6f4b1b1ef86d8b5aba329e96bb876358c0a12a4c0b0a3f684e0cc849de6e5318'}
HEADS={P+'isOpen_hasRetainedIndexOneMap',P+'indexOneFibre_locallyReal',P+'indexOneFibre_secondCountable'}
ALLOWED={'propext','Classical.choice','Quot.sound'}
SOURCE='cbc16c22bf901587c5d80a5a005db05cdb2eaf25';BASE='57721fb0fd8483fda57451baae12a994f5db7b20'
def need(b,msg):
 if not b:raise RuntimeError(msg)
def read(p):return json.loads(p.read_text())
def main():
 ap=argparse.ArgumentParser();ap.add_argument('receipt_dir');a=ap.parse_args();d=pathlib.Path(a.receipt_dir)
 extraction=read(d/'extraction-receipt.json');need(all(extraction.get(k) for k in ['originalZipDigestVerified','checkpointDigestVerified','inventoryVerified','selectedMemberHashesVerified']),'Unauthenticated extraction')
 need(str(extraction['runId'])=='48640393013' and str(extraction['runAttempt'])=='1','Wrong run/attempt')
 need(extraction['sourceCommit']==SOURCE,'Wrong actual source commit')
 runs=list((d/'raw/runs').iterdir());need(len(runs)==1,'Expected one latest run');run=runs[0]
 plan=read(run/'plan.json');summary=read(run/'summary.json');strict=read(run/'strict-results.json');inherited=read(run/'strict-inherited.json');checkpoint=read(d/'raw/checkpoint.json')
 producer=checkpoint['producer'];need(producer['GITHUB_REPOSITORY']=='gexahedron/unit-vector-flows-lean' and producer['GITHUB_RUN_ID']=='48640393013' and producer['GITHUB_RUN_ATTEMPT']=='1' and producer['GITHUB_SHA']==SOURCE and producer['GITHUB_EVENT_NAME']=='pull_request','Original checkpoint producer identity differs')
 need(plan['source_commit']==SOURCE,'Plan source commit mismatch')
 need(plan['comparison_base']==BASE and plan['base']==BASE,'Plan uses wrong parent/base')
 need(plan['action']=='continuation-maps--one-dimensional-compactification','Wrong original action')
 need(set(plan['roots'])==set(EXPECTED) and plan['audits']==[P+'Audit'],'Unexpected owned roots/audits')
 need(plan['source_sha256']==EXPECTED and not plan['whole_project'],'Unexpected source hashes or whole-project scope')
 manifests=[x for x in plan['changed_paths'] if x.startswith('ci/lean/contributions/')]
 need(manifests==['ci/lean/contributions/continuation-index-one-topology-7cbd.json'],'Manifest scope is not unique')
 need(summary['status']=='strict-roots-passed-review-required' and summary['exit_code']==0,'Fresh checks did not pass')
 need(summary['plan']==plan and summary['identity']==checkpoint['identity'],'Summary/plan/config identity mismatch')
 need(inherited['inputs_stable'] is True and set(inherited['owned_roots'])==set(EXPECTED),'Borrowed inputs unstable/wrong ownership')
 need(not any('/ContinuationIndexOneTopology/Openness.' in x or '/ContinuationIndexOneTopology/Audit.' in x for x in inherited['borrowed']),'Owned cached output was borrowed')
 records=strict['records'];need(len(records)==2 and {r['module'] for r in records}==set(EXPECTED),'Incomplete fresh root receipts')
 need(strict['audits']==[P+'Audit'],'Wrong fresh audit list')
 for r in records:
  need(r['status']=='passed' and r['exit_code']==0 and r['inputs_stable'] is True,'Failed/unstable root')
  need(r['source_sha256']==EXPECTED[r['module']],'Compiled source hash mismatch')
  need('-DwarningAsError=true' in r['compiler_command'],'No warnings-as-errors fresh compilation')
  need(r['outputs_sha256'] and r['imports_sha256'],'Missing output/import provenance')
  need(r['compiler_sha256']==checkpoint['identity']['compiler_sha256'],'Fresh compiler differs from original configuration identity')
  for name,sha in r['outputs_sha256'].items():
   need(checkpoint['files_sha256'].get('runs/'+run.name+'/'+name)==sha,'Fresh owned output hash differs from original packed output')
  log=run/'logs'/(r['module']+'.log')
  need(hashlib.sha256(log.read_bytes()).hexdigest()==r['log_sha256'],'Fresh module log hash mismatch')
 need(len({r['compiler_sha256'] for r in records})==1,'Compiler changed across fresh roots')
 op=next(r for r in records if r['module']==P+'Openness');au=next(r for r in records if r['module']==P+'Audit')
 imported=[]
 for p,h in op['outputs_sha256'].items():
  if p.endswith('.olean') or p.endswith('.olean.private'):
   matches=[q for q,v in au['imports_sha256'].items() if q.endswith('/'+p) and v==h]
   if matches:imported.extend(matches)
 need(imported,'Audit lacks a hash-bound fresh implementation output')
 need(any(p.endswith('/Openness.olean') for p in imported) and any(p.endswith('/Openness.olean.private') for p in imported),'Audit must import both fresh public and private implementation outputs')
 log=(run/'logs'/(P+'Audit.log')).read_text();rows={'PUBLIC':[],'AXIOMS':[],'ORIGIN':[],'CONTRACT':[]}
 for line in log.splitlines():
  m=re.search(r'CONTINUATION_INDEX_ONE_TOPOLOGY_(PUBLIC|AXIOMS|ORIGIN|CONTRACT) (\{.*\})',line)
  if m:rows[m.group(1)].append(json.loads(m.group(2)))
 need(len(rows['PUBLIC'])==3 and {r['name'] for r in rows['PUBLIC']}==HEADS,'Full three public types missing/duplicated')
 need(not rows['CONTRACT'],'Unexpected definition contract')
 for r in rows['PUBLIC']:
  need(r['module']==P+'Openness' and r['kind']=='theorem' and r['type'] and '⋯' not in r['type'],'Wrong/incomplete theorem type')
 need(len(rows['ORIGIN'])==1,'Unexpected implementation origins')
 origin=rows['ORIGIN'][0];axs=rows['AXIOMS'];need(len({r['name'] for r in axs})==len(axs),'Duplicate actual-origin rows')
 need(len(axs)==9 and origin['private']==5,'Expected source actual-origin inventory differs')
 need(origin['module']==P+'Openness' and origin['declarations']==len(axs),'Origin inventory count mismatch')
 need(origin['private']==sum(r['private'] for r in axs),'Private-origin accounting mismatch')
 need(origin['required_public']==3 and origin['required_theorems']==3 and origin['required_definitions']==0 and origin['required_inductives']==0,'Required public inventory mismatch')
 union=set()
 for r in axs:
  need(r['module']==P+'Openness' and set(r['axioms'])<=ALLOWED,'Unexpected owner or recursive axiom')
  union.update(r['axioms'])
 need(union==set(origin['distinct_axioms']),'Axiom union differs from summary')
 need({r['name'] for r in axs if r['required_public']}==HEADS,'Required declaration-origin mismatch')
 result={'decision':'PASS fresh compiler and exhaustive audit identity; original-contract review separately completed','sourceHead':'5ec8e231f83b2a0805b6d8531187bd7ed7b39cff','actualCompiledMerge':SOURCE,'firstParent':BASE,'runId':48640393013,'runAttempt':1,'artifactId':extraction['artifactId'],'ownedSourceSha256':EXPECTED,'compilerSha256':records[0]['compiler_sha256'],'freshRoots':len(records),'publicTheorems':len(rows['PUBLIC']),'actualOriginDeclarations':len(axs),'privateDeclarations':origin['private'],'recursiveAxioms':sorted(union),'borrowedArtifacts':len(inherited['borrowed']),'freshImplementationInputsInAudit':imported,'originalZipSha256':extraction['zipSha256'],'checkpointSha256':extraction['checkpointSha256'],'allChecksPassed':True}
 (d/'fresh-audit-review.json').write_text(json.dumps(result,indent=2)+'\n')
 (d/'public-types.json').write_text(json.dumps(rows['PUBLIC'],ensure_ascii=False,indent=2)+'\n')
 (d/'actual-origin-axioms.json').write_text(json.dumps({'origin':origin,'declarations':axs},ensure_ascii=False,indent=2)+'\n')
 (d/'full-public-types.md').write_text('\n\n'.join('## '+r['name']+'\n\n```lean\n'+r['type']+'\n```' for r in rows['PUBLIC'])+'\n')
 print(json.dumps(result,indent=2))
if __name__=='__main__':main()
