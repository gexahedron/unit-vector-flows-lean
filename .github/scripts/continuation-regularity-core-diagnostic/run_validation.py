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
    dependency_before={p:sha(REPO/p) for p in SPEC['dependency_files']}
    # Every owned source is compiled freshly in this job. Preserve inherited
    # progress, and retain every original exact-source/child/output guard.
    for m in targets:
        B.archive_receipt(m)
        rp=B.RECEIPTS/(m+'.json')
        if rp.exists():rp.unlink()
        for p in B.outputs(nodes[m]['output']):
            if p.exists() or p.is_symlink():p.unlink()
    start=time.time()
    code=B.run(targets,2,set(targets))
    require(code==0,'The strict queue failed; see retained compiler logs')
    require(all(B.local_receipt_current(m,nodes[m],True) for m in targets),'A strict target has no current exact receipt')
    replay=B.validate_source_replay_closure(nodes,set(targets))
    guard();require({p:sha(REPO/p) for p in SPEC['files']}==owned_before,'Owned proof sources changed during validation')
    require({p:sha(REPO/p) for p in SPEC['dependency_files']}==dependency_before,'Pinned universal dependency sources changed during validation')
    write_json(BUILD/'continuation-regularity-core-diagnostic-result.json',{
      'schema':'continuation-regularity-core-diagnostic/v1','status':'four-core-roots-strict-complete',
      'candidate_complete':False,'diagnostic_complete':True,'origin_audit_performed':False,
      'proof_source_commit':SOURCE_HEAD,'workflow_commit':os.environ['GITHUB_SHA'],
      'workflow_sha':os.environ.get('GITHUB_WORKFLOW_SHA'),'run_id':os.environ['GITHUB_RUN_ID'],
      'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'compiler_sha256':BINARY_SHA,
      'targets':targets,'owned_source_sha256':owned_before,'started_unix':start,'finished_unix':time.time(),
      'dependency_source_commit':SPEC['dependency_source_commit'],'dependency_source_sha256':dependency_before,
      'source_replay_validation':replay,
      'target_receipts':{m:sha(B.RECEIPTS/(m+'.json')) for m in targets},
      'scope':'Only Local, Global, Data and Selection freshly strict; unchanged inherited project receipts recursively validated; official pinned external caches are inherited. No exhaustive origin audit, whole-action acceptance or blueprint closure is asserted.'})

if __name__=='__main__':main()

