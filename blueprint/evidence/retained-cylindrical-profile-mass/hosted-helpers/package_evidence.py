"""Preserve complete new-target evidence plus the exact inherited receipt boundary."""
import json, os, pathlib, shutil, sys
from ci_common import BASE, BUILD, REPO, SCRIPTS, SPEC, SOURCE_HEAD, BINARY_SHA, guard, sha, write_json

def main():
    guard();out=BASE/'cylindrical-profile-mass-evidence';out.mkdir(exist_ok=True)
    for name in ['cylindrical-profile-mass-acceptance-candidate.json','current-closure.json','transitive-source-replay-policy.json','replay-status.json','ci-prepare.json','ci-cache-pin.json','ci-console.log']:
        p=BUILD/name
        if p.is_file():shutil.copy2(p,out/name)
    for name in ['receipts','logs','ci-bootstrap']:
        p=BUILD/name
        if p.is_dir():shutil.copytree(p,out/name,dirs_exist_ok=True)
    for p in SCRIPTS.iterdir():
        if p.is_file():
            q=out/'helpers'/p.name;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    workflow=SCRIPTS.parents[1]/'workflows/cylindrical-profile-mass-validation.yml'
    shutil.copy2(workflow,out/'helpers'/workflow.name)
    for name in SPEC['files']:
        q=out/'proof-sources'/name;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(REPO/name,q)
    sys.path.insert(0,str(BUILD));import lean_build as B
    nodes=B.closure(SPEC['targets'])
    for m in SPEC['targets']:
        for p in B.outputs(nodes[m]['output']):
            if p.is_file():
                q=out/'target-artifacts'/p.relative_to(B.REPO/'.lake/build/lib/lean');q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    inventory={str(p.relative_to(out)):{'bytes':p.stat().st_size,'sha256':sha(p)} for p in out.rglob('*') if p.is_file()}
    write_json(out/'manifest.json',{'schema':'cylindrical-profile-mass-evidence/v1','source_commit':SOURCE_HEAD,'compiler_sha256':BINARY_SHA,'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'candidate_complete':(out/'cylindrical-profile-mass-acceptance-candidate.json').is_file(),'files':inventory,'scope':'New target six-part artifacts and all per-project compiler receipts/logs. External caches are separately identified as inherited. Independent provider/source/receipt review remains required.'})

if __name__=='__main__':main()
