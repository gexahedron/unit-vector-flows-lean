#!/usr/bin/env python3
"""Read-only bounded source and exact-target continuity check for new main."""
import hashlib
import json
import subprocess
from collections import Counter
from pathlib import Path

REPO=Path('/Users/n.ulyanov/.codex/worktrees/finish-cylindrical-energy-20261210/unit-vector-flows-lean')
OLD=Path('/private/tmp/jain-energy229-finish/contract-review')
OUT=Path('/private/tmp/jain-energy229-finish/contract-review-main6de')
PREVIOUS='188fe6093c418124f56034e20da6e59f71b024e6'
MAIN='6de4399198f148107a8957bfd65688204f14973c'
TARGET='cylindrical-continuation-energy'
source=json.loads((OLD/'source-closure-comparison.json').read_text())
old_review=json.loads((OLD/'review.json').read_text())
owned=set(source['owned'])
imports=sorted(set(source['accepted_closure'])-owned)
assert len(imports)==2969
proc=subprocess.Popen(['git','cat-file','--batch'],cwd=REPO,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def get(path):
    proc.stdin.write(f'{MAIN}:{path}\n'.encode());proc.stdin.flush()
    header=proc.stdout.readline().decode().strip()
    if header.endswith(' missing'): return None
    n=int(header.rsplit(' ',1)[1]);blob=proc.stdout.read(n);assert proc.stdout.read(1)==b'\n';return blob
def sha(b):return None if b is None else hashlib.sha256(b).hexdigest()
def show(ref,path):return subprocess.check_output(['git','show',f'{ref}:{path}'],cwd=REPO)
def walk(obj):
    if isinstance(obj,dict):
        if all(k in obj for k in ('id','title','statement','needs')):yield obj
        for value in obj.values():yield from walk(value)
    elif isinstance(obj,list):
        for value in obj:yield from walk(value)
try:
    rows={path:{'accepted_sha256':source['accepted_closure'][path]['sha256'],'new_main_sha256':sha(get(path))} for path in imports}
    changes={p:r for p,r in rows.items() if r['accepted_sha256']!=r['new_main_sha256']}
    configs={path:{'accepted_sha256':v['accepted'],'new_main_sha256':sha(get(path))} for path,v in source['configuration'].items()}
    config_changes={p:r for p,r in configs.items() if r['accepted_sha256']!=r['new_main_sha256']}
    diff=subprocess.check_output(['git','diff','--name-status',PREVIOUS,MAIN],cwd=REPO,text=True).splitlines()
    changed_paths=[line.split('\t')[-1] for line in diff]
    blueprint={ref:json.loads(show(ref,'blueprint/milestones.json')) for ref in (PREVIOUS,MAIN)}
    actions={ref:{x['id']:x for x in walk(x)} for ref,x in blueprint.items()}
    target={ref:x[TARGET] for ref,x in actions.items()}
    fields=['id','title','statement','needs','assumptions']
    contract_same=all(target[PREVIOUS].get(k)==target[MAIN].get(k) for k in fields)
    prior_needs=target[PREVIOUS]['needs'];assert len(prior_needs)==5
    action_changes={i:{'old_status':actions[PREVIOUS].get(i,{}).get('status'),'new_status':actions[MAIN].get(i,{}).get('status'),
                       'changed_fields':[k for k in set(actions[PREVIOUS].get(i,{}))|set(actions[MAIN].get(i,{})) if actions[PREVIOUS].get(i,{}).get(k)!=actions[MAIN].get(i,{}).get(k)]}
                    for i in sorted(set(actions[PREVIOUS])|set(actions[MAIN])) if actions[PREVIOUS].get(i)!=actions[MAIN].get(i)}
    new_lean=[p for p in changed_paths if p.endswith('.lean')]
    result={'schema':'independent-energy229-main6de-input-extension/v1','accepted_source':source['refs']['accepted'],
        'previous_reviewed_main':PREVIOUS,'new_main':MAIN,'target':TARGET,
        'method':'Read all 2,969 accepted imported file blobs directly from the new main Git object tree and SHA-256 compare with the prior fully enumerated accepted closure; rehash all three configurations. Compare exact target fields from both Git milestone JSON objects. No checkout writes or Lean execution.',
        'imported_paths_count':len(rows),'all_imported_sources_match':not changes,'import_changes':changes,
        'all_configurations_match':not config_changes,'configuration':configs,'configuration_changes':config_changes,
        'previous_main_diff_paths_count':len(diff),'changed_imported_paths':sorted(set(changed_paths)&set(imports)),
        'new_lean_paths':new_lean,'new_lean_outside_accepted_closure':not(set(new_lean)&set(source['accepted_closure'])),
        'exact_target_fields':fields,'target_contract_identical':contract_same,'target_full_record_identical':target[PREVIOUS]==target[MAIN],
        'target_records':target,'target_status':target[MAIN]['status'],
        'prerequisite_statuses':{i:actions[MAIN][i]['status'] for i in prior_needs},
        'action_changes':action_changes,'action_count':len(actions[MAIN]),
        'action_status_counts':dict(Counter(x['status'] for x in actions[MAIN].values())),
        'source_rows':rows,
        'prior_review_binding':{'bytes':(OLD/'review.json').stat().st_size,'sha256':sha((OLD/'review.json').read_bytes())},
        'prior_report_binding':{'bytes':(OLD/'report.md').stat().st_size,'sha256':sha((OLD/'report.md').read_bytes())}}
    assert not changes and not config_changes and contract_same
    OUT.mkdir(parents=True,exist_ok=True)
    (OUT/'source-input-extension.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('source_rows','target_records','new_lean_paths')},indent=2))
finally:
    proc.stdin.close();proc.wait()
