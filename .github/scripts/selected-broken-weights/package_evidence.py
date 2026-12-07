"""Preserve complete new-target evidence plus the exact inherited receipt boundary."""
import argparse, json, os, pathlib, shutil, sys
from ci_common import BASE, BUILD, SPEC, SOURCE_HEAD, BINARY_SHA, REPO, SCRIPTS, guard, sha, write_json

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--primary-failure',action='store_true',
                        help='Export a separate diagnostic snapshot before the independent diagnostic loop')
    args=parser.parse_args()
    guard()
    if args.primary_failure:
        if os.environ.get('SELECTED_BROKEN_WEIGHTS_PRIMARY_OUTCOME')!='failure':
            raise RuntimeError('Primary-failure evidence requires the recorded primary validation failure')
        if (BUILD/'selected-broken-weights-acceptance-candidate.json').exists():
            raise RuntimeError('Primary-failure evidence cannot contain an acceptance candidate')
        out=BASE/'selected-broken-weights-primary-failure-evidence'
        if out.exists() or out.is_symlink():
            raise RuntimeError('Primary-failure evidence directory must be fresh and owned')
        out.mkdir()
    else:
        from diagnose_failed_roots import restore_main_state
        restore_main_state()
        out=BASE/'selected-broken-weights-evidence';out.mkdir(exist_ok=True)
    for name in ['selected-broken-weights-acceptance-candidate.json','current-closure.json','transitive-source-replay-policy.json','replay-status.json','ci-prepare.json','ci-cache-pin.json','ci-console.log','diagnostic-console.log','audit-summary.json','checkpoint-adoption.json','exact-import-closure.json']:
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
    workflow=SCRIPTS.parents[1]/'workflows/selected-broken-weights-validation.yml'
    if not workflow.is_file():raise RuntimeError('Exact workflow bytes are missing')
    shutil.copy2(workflow,out/'helpers/workflow.yml')
    for relative in list(SPEC['files'])+list(SPEC['dependency_files'])+list(SPEC['configuration_files']):
        p=REPO/relative;q=out/'proof-source'/relative;q.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,q)
    if (out/'selected-broken-weights-acceptance-candidate.json').is_file():
        for m in SPEC['targets']:
            require_all=B.outputs(out/'target-artifacts'/pathlib.Path(*m.split('.')).with_suffix('.olean'))
            if not all(p.is_file() for p in require_all):raise RuntimeError('Accepted target output export is incomplete: '+m)
    if args.primary_failure and (out/'selected-broken-weights-acceptance-candidate.json').exists():
        raise RuntimeError('Acceptance evidence appeared during primary-failure packaging')
    inventory={str(p.relative_to(out)):{'bytes':p.stat().st_size,'sha256':sha(p)} for p in out.rglob('*') if p.is_file()}
    manifest={'schema':'selected-broken-weights-evidence/v1','source_commit':SOURCE_HEAD,'compiler_sha256':BINARY_SHA,'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'candidate_complete':(out/'selected-broken-weights-acceptance-candidate.json').is_file(),'files':inventory,'scope':'New target six-part artifacts and all per-project compiler receipts/logs. External caches are separately identified as inherited. Independent provider/source/receipt review remains required.'}
    if args.primary_failure:
        manifest.update(schema='selected-broken-weights-primary-failure-evidence/v1',
                        candidate_complete=False,acceptance_eligible=False,
                        scope='Primary compilation failure snapshot for diagnostics only. This partial artifact grants no proof acceptance or action status. The independent diagnostic loop, final evidence and checkpoint remain separate.')
    write_json(out/'manifest.json',manifest)

if __name__=='__main__':main()
