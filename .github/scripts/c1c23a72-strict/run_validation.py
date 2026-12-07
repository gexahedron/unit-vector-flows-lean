"""Run exact targets with the preserved bounded receipt and source-replay checks."""
import json, os, pathlib, subprocess, sys, time
from ci_common import BASE, BASELINE, BASELINE_DAG, BUILD, REPO, SPEC, SOURCE_HEAD, TOOLCHAIN, BINARY_SHA, guard, require, sha, write_json

def main():
    guard()
    marker=BUILD/'ci-cache-pin.json'
    require(marker.is_file() and not marker.is_symlink(),'The exact restored checkpoint marker is required')
    require(json.loads(marker.read_text())==SPEC['restore_marker'],'Restored checkpoint marker differs from the one immutable allowed producer')
    sys.path.insert(0,str(BUILD))
    import lean_build as B
    targets=SPEC['targets'];nodes=B.closure(targets)
    B.configure_source_replay(nodes)
    from verify_imports import verify_exact_imports
    verify_exact_imports(B,nodes)
    owned_before={p:sha(REPO/p) for p in SPEC['files']}
    # Every owned source is compiled freshly in this job. Preserve inherited
    # progress, and retain every original exact-source/child/output guard.
    for m in targets:
        B.archive_receipt(m)
        rp=B.RECEIPTS/(m+'.json')
        if rp.exists():rp.unlink()
        for p in B.outputs(nodes[m]['output']):
            if p.exists() or p.is_symlink():p.unlink()
    start=time.time()
    strict=set(targets)|set(SPEC['strict_dependencies'])
    code=B.run(targets,2,strict)
    if code != 0:
        # Preserve the primary failure, then check every still-independent root.
        # A failed prerequisite is never bypassed or silently accepted.
        primary_status=(BUILD/'replay-status.json').read_bytes()
        (BUILD/'primary-replay-status.json').write_bytes(primary_status)
        diagnostics=[]
        def current_failures():
            result=set()
            for m in nodes:
                path=B.RECEIPTS/(m+'.json')
                if path.is_file():
                    row=json.loads(path.read_text())
                    if row.get('ciExecution',{}).get('GITHUB_RUN_ID')==os.environ['GITHUB_RUN_ID'] and row.get('exit_code')!=0:
                        result.add(m)
            return result
        for target in targets:
            if B.local_receipt_current(target,nodes[target],True):
                diagnostics.append({'module':target,'status':'already-passed'})
                continue
            branch=B.closure([target])
            blockers=sorted(set(branch)&current_failures())
            if blockers:
                diagnostics.append({'module':target,'status':'blocked-by-recorded-failure','blockers':blockers})
                continue
            print('INDEPENDENT_ROOT_DIAGNOSTIC '+target,flush=True)
            result=B.run([target],2,strict&set(branch))
            diagnostics.append({'module':target,'status':'passed' if result==0 else 'failed','exit_code':result})
        B.configure_source_replay(nodes)
        write_json(BUILD/'current-closure.json',{m:{k:str(v) if isinstance(v,pathlib.Path) else v for k,v in n.items()} for m,n in nodes.items()})
        (BUILD/'replay-status.json').write_bytes(primary_status)
        write_json(BUILD/'independent-root-diagnostics.json',{
            'source_commit':SOURCE_HEAD,'primary_exit_code':code,'results':diagnostics,
            'scope':'Diagnostic strict outcomes for roots independent of the primary failure. The overall strict gate remains failed.'})
        guard()
    require(code==0,'The strict queue failed; see retained primary and independent-root compiler logs')
    require(all(B.local_receipt_current(m,nodes[m],True) for m in targets),'A strict target has no current exact receipt')
    require(all(B.local_receipt_current(m,nodes[m],True) for m in SPEC['strict_dependencies']), 'A new dependency lacks its strict source-bound receipt')
    replay=B.validate_source_replay_closure(nodes,strict)
    from audit_evidence import validate_log
    audit=[]
    for audit_spec in SPEC['audits']:
        audit_module=audit_spec['audit_module']
        audit_log=B.LOGS/(audit_module+'.log')
        audit_receipt=json.loads((B.RECEIPTS/(audit_module+'.json')).read_text())
        require(sha(audit_log)==audit_receipt['log_sha256'],'Strict audit log differs from its compiler receipt')
        summary=validate_log(audit_log.read_text(),audit_spec)
        summary['audit_module']=audit_module
        audit.append(summary)
    write_json(BUILD/'audit-summary.json',audit)
    guard();require({p:sha(REPO/p) for p in SPEC['files']}==owned_before,'Owned proof sources changed during validation')
    write_json(BUILD/'relative-homotopy-acceptance-candidate.json',{
      'schema':'relative-homotopy-hosted-candidate/v1','status':'strict-checks-complete-independent-review-required',
      'proof_source_commit':SOURCE_HEAD,'workflow_commit':os.environ['GITHUB_SHA'],
      'workflow_sha':os.environ.get('GITHUB_WORKFLOW_SHA'),'run_id':os.environ['GITHUB_RUN_ID'],
      'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'compiler_sha256':BINARY_SHA,
      'targets':targets,'strict_dependencies':SPEC['strict_dependencies'],'owned_source_sha256':owned_before,'started_unix':start,'finished_unix':time.time(),
      'source_replay_validation':replay,'actual_origin_audit':audit,
      'audit_summary_sha256':sha(BUILD/'audit-summary.json'),
      'target_receipts':{m:sha(B.RECEIPTS/(m+'.json')) for m in targets},
      'scope':'All listed owned roots freshly strict; unchanged inherited project receipts recursively validated; official pinned external caches are an inherited foundation. This candidate does not grant blueprint status automatically.'})

if __name__=='__main__':main()

