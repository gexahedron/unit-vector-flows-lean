"""Preserve complete new-target evidence plus the exact inherited receipt boundary."""
import json, os, pathlib, shutil, sys
from ci_common import BASE, BUILD, SPEC, SOURCE_HEAD, BINARY_SHA, REPO, SCRIPTS, guard, sha, write_json

def main():
    guard();out=BASE/'ordinary-boundary-evidence';out.mkdir(exist_ok=True)
    for name in ['ordinary-boundary-acceptance-candidate.json','current-closure.json','transitive-source-replay-policy.json','replay-status.json','ci-prepare.json','ci-cache-pin.json','ci-console.log','audit-summary.json','checkpoint-adoption.json','exact-import-closure.json','no-cold-rebuild-preflight.json','checkpoint-producer-qualification.json','checkpoint-restored-progress.json']:
        p=BUILD/name
        if p.is_file():shutil.copy2(p,out/name)
    for name in ['receipts','logs','ci-bootstrap']:
        p=BUILD/name
        if p.is_dir():shutil.copytree(p,out/name,dirs_exist_ok=True)
    # Failure may precede external bootstrap. Copy only the explicit owned/fresh
    # output paths; packaging must never resolve imports or start a build.
    def outputs(olean):
        return [olean,pathlib.Path(str(olean)+'.private'),pathlib.Path(str(olean)+'.server'),
                olean.with_suffix('.ir'),olean.with_suffix('.ilean'),pathlib.Path(str(olean.with_suffix('.ir'))+'.sig')]
    for m in sorted(set(SPEC['targets'])|set(SPEC['mandatory_source_replay'])):
        olean=(REPO/'.lake/build/lib/lean'/pathlib.Path(*m.split('.'))).with_suffix('.olean')
        for p in outputs(olean):
            if p.is_file():
                q=out/'target-artifacts'/p.relative_to(REPO/'.lake/build/lib/lean');q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    # Preserve the exact helper, owned proof and configuration bytes, as well as
    # their hashes. The manifest covers every exported file, including failures.
    for p in SCRIPTS.iterdir():
        if p.is_file() and p.suffix in {'.py','.json','.txt','.lean'}:
            q=out/'helpers'/p.name;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    workflow=SCRIPTS.parents[1]/'workflows/ordinary-boundary-validation.yml'
    if not workflow.is_file():raise RuntimeError('Exact workflow bytes are missing')
    shutil.copy2(workflow,out/'helpers/workflow.yml')
    for relative in list(SPEC['files'])+list(SPEC['configuration_files']):
        p=REPO/relative;q=out/'proof-source'/relative;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    if (out/'ordinary-boundary-acceptance-candidate.json').is_file():
        for m in sorted(set(SPEC['targets'])|set(SPEC['mandatory_source_replay'])):
            require_all=outputs(out/'target-artifacts'/pathlib.Path(*m.split('.')).with_suffix('.olean'))
            if not all(p.is_file() for p in require_all):raise RuntimeError('Accepted target output export is incomplete: '+m)
    inventory={str(p.relative_to(out)):{'bytes':p.stat().st_size,'sha256':sha(p)} for p in out.rglob('*') if p.is_file()}
    write_json(out/'manifest.json',{'schema':'ordinary-boundary-evidence/v1','source_commit':SOURCE_HEAD,'compiler_sha256':BINARY_SHA,'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'candidate_complete':(out/'ordinary-boundary-acceptance-candidate.json').is_file(),'files':inventory,'scope':'Owned and mandatory-fresh six-part artifacts and all per-project compiler receipts/logs. External caches are separately identified as inherited. Independent provider/source/receipt review remains required.'})

if __name__=='__main__':main()
