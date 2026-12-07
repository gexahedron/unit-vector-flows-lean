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
    require(B.configure_source_replay(nodes)==set(SPEC['mandatory_source_replay']),
            'Actual changed-source replay set differs from frozen37module scope')
    from verify_imports import verify_exact_imports
    verify_exact_imports(B,nodes)
    owned_before={p:sha(REPO/p) for p in SPEC['files']}
    # Every frozen mandatory source is compiled freshly in this job. Only the
    # owned24 roots get strictwarning mode; all exact inherited guards remain.
    for m in SPEC['mandatory_source_replay']:
        B.archive_receipt(m)
        rp=B.RECEIPTS/(m+'.json')
        if rp.exists():rp.unlink()
        for p in B.outputs(nodes[m]['output']):
            if p.exists() or p.is_symlink():p.unlink()
    start=time.time()
    code=B.run(targets,1,set(targets))
    require(code==0,'The strict queue failed; see retained compiler logs')
    require(all(B.local_receipt_current(m,nodes[m],m in targets) for m in SPEC['mandatory_source_replay']),
            'A mandatory fresh module has no current exact receipt')
    for m in SPEC['mandatory_source_replay']:
        receipt=json.loads((B.RECEIPTS/(m+'.json')).read_text())
        execution=receipt.get('ciExecution',{})
        require(execution.get('GITHUB_RUN_ID')==os.environ['GITHUB_RUN_ID'] and
                execution.get('GITHUB_RUN_ATTEMPT')==os.environ['GITHUB_RUN_ATTEMPT'],
                'Mandatory fresh receipt belongs to another CI run/attempt: '+m)
        replay=receipt.get('sourceReplay',{})
        require(isinstance(replay.get('started_unix_time'),(int,float)) and
                replay['started_unix_time']>=start and
                execution.get('started_unix_time')==replay['started_unix_time'],
                'Mandatory fresh receipt predates this queue: '+m)
    replay=B.validate_source_replay_closure(nodes,set(targets))
    # The original pinned ordinary audit reader accepts the actual Lean row schemas
    # unchanged. Source-pinned required-head identities are checked in addition.
    from collect_ordinary_evidence import Collector
    reader=Collector.__new__(Collector)
    reader.targets={}
    audit=[]
    for audit_spec in SPEC['audits']:
        audit_module=audit_spec['audit_module']
        audit_log=B.LOGS/(audit_module+'.log')
        audit_receipt=json.loads((B.RECEIPTS/(audit_module+'.json')).read_text())
        require(sha(audit_log)==audit_receipt['log_sha256'],'Strict audit log differs from its compiler receipt')
        reader.targets[audit_module]={'raw_log':audit_log.read_bytes()}
        summary=reader.audit(audit_module)
        observed={row['module']:set(row['required_heads']) for row in summary['origins']}
        expected={owner:set(heads) for owner,heads in audit_spec['required_heads'].items()}
        require(observed==expected,'Actual audit required-head identities differ from the pinned source inventory')
        audit.append(summary)
    require(sum(len(a['origins']) for a in audit)==19 and
            sum(a['summary']['required_public'] for a in audit)==192,
            'Complete ordinary audit inventory changed')
    write_json(BUILD/'audit-summary.json',audit)
    guard();require({p:sha(REPO/p) for p in SPEC['files']}==owned_before,'Owned proof sources changed during validation')
    write_json(BUILD/'ordinary-boundary-acceptance-candidate.json',{
      'schema':'ordinary-boundary-hosted-candidate/v1','status':'strict-checks-complete-independent-review-required',
      'proof_source_commit':SOURCE_HEAD,'workflow_commit':os.environ['GITHUB_SHA'],
      'workflow_sha':os.environ.get('GITHUB_WORKFLOW_SHA'),'run_id':os.environ['GITHUB_RUN_ID'],
      'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'compiler_sha256':BINARY_SHA,
      'targets':targets,'owned_source_sha256':owned_before,'started_unix':start,'finished_unix':time.time(),
      'source_replay_validation':replay,'actual_origin_audit':audit,
      'audit_summary_sha256':sha(BUILD/'audit-summary.json'),
      'target_receipts':{m:sha(B.RECEIPTS/(m+'.json')) for m in targets},
      'scope':'All listed owned roots freshly strict; unchanged inherited project receipts recursively validated; official pinned external caches are an inherited foundation. This candidate does not grant blueprint status automatically.'})

if __name__=='__main__':main()
