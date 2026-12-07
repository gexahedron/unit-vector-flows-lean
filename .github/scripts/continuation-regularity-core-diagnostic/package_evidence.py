"""Preserve complete new-target evidence plus the exact inherited receipt boundary."""
import json, os, pathlib, shutil, sys
from ci_common import BASE, BUILD, SPEC, SOURCE_HEAD, BINARY_SHA, REPO, SCRIPTS, guard, sha, write_json

def main():
    guard()
    from diagnose_failed_roots import restore_main_state
    restore_main_state()
    out=BASE/'continuation-regularity-core-diagnostic-evidence';out.mkdir(exist_ok=True)
    for name in ['continuation-regularity-core-diagnostic-result.json','current-closure.json','transitive-source-replay-policy.json','replay-status.json','ci-prepare.json','ci-cache-pin.json','ci-console.log','diagnostic-console.log','checkpoint-adoption.json','exact-import-closure.json']:
        p=BUILD/name
        if p.is_file():shutil.copy2(p,out/name)
    for name in ['receipts','logs','ci-bootstrap','diagnostics']:
        p=BUILD/name
        if p.is_dir():shutil.copytree(p,out/name,dirs_exist_ok=True)
    sys.path.insert(0,str(BUILD));import lean_build as B
    nodes=B.closure(SPEC['targets'])
    for m in SPEC['targets']:
        for p in B.outputs(nodes[m]['output']):
            if p.is_file():
                q=out/'target-artifacts'/p.relative_to(B.REPO/'.lake/build/lib/lean');q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    # Preserve the exact helper, owned proof and configuration bytes, as well as
    # their hashes. The manifest covers every exported file, including failures.
    for p in SCRIPTS.iterdir():
        if p.is_file() and p.suffix in {'.py','.json','.txt','.lean'}:
            q=out/'helpers'/p.name;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    workflow=SCRIPTS.parents[1]/'workflows/continuation-regularity-core-diagnostic.yml'
    if not workflow.is_file():raise RuntimeError('Exact workflow bytes are missing')
    shutil.copy2(workflow,out/'helpers/workflow.yml')
    for relative in list(SPEC['files'])+list(SPEC['dependency_files'])+list(SPEC['configuration_files']):
        p=REPO/relative;q=out/'proof-source'/relative;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    if (out/'continuation-regularity-core-diagnostic-result.json').is_file():
        for m in SPEC['targets']:
            require_all=B.outputs(out/'target-artifacts'/pathlib.Path(*m.split('.')).with_suffix('.olean'))
            if not all(p.is_file() for p in require_all):raise RuntimeError('Completed core target output export is incomplete: '+m)
    inventory={str(p.relative_to(out)):{'bytes':p.stat().st_size,'sha256':sha(p)} for p in out.rglob('*') if p.is_file()}
    write_json(out/'manifest.json',{'schema':'continuation-regularity-core-diagnostic-evidence/v1','source_commit':SOURCE_HEAD,'compiler_sha256':BINARY_SHA,'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'candidate_complete':False,'diagnostic_complete':(out/'continuation-regularity-core-diagnostic-result.json').is_file(),'origin_audit_performed':False,'files':inventory,'scope':'Four core targets only: six-part artifacts and all per-project compiler receipts/logs. External caches are identified as inherited. No exhaustive origin audit, whole-action acceptance or blueprint closure. Independent provider/source/receipt review remains required.'})

if __name__=='__main__':main()
