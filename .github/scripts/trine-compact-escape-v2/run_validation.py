"""Run exact targets with the preserved bounded receipt and source-replay checks."""
import json, os, pathlib, subprocess, sys, time
from ci_common import BASE, BASELINE, BASELINE_DAG, BUILD, REPO, SPEC, SOURCE_HEAD, TOOLCHAIN, BINARY_SHA, guard, require, sha, write_json

def main():
    guard()
    marker=BUILD/'ci-cache-pin.json'
    require(marker.is_file(), 'The exact failed-run progress checkpoint marker is required')
    old=json.loads(marker.read_text())
    require(old==SPEC['checkpoint_marker'], 'Restored checkpoint marker differs from the exact published failed-run progress pin')
    # This marker grants no acceptance: all receipts and recursive source guards still apply.
    sys.path.insert(0,str(BUILD))
    import lean_build as B
    targets=SPEC['targets'];nodes=B.closure(targets)
    B.configure_source_replay(nodes)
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
    code=B.run(targets,2,set(targets))
    require(code==0,'The strict queue failed; see retained compiler logs')
    require(all(B.local_receipt_current(m,nodes[m],True) for m in targets),'A strict target has no current exact receipt')
    replay=B.validate_source_replay_closure(nodes,set(targets))
    guard();require({p:sha(REPO/p) for p in SPEC['files']}==owned_before,'Owned proof sources changed during validation')
    write_json(BUILD/'trine-compact-escape-v2-acceptance-candidate.json',{
      'schema':'trine-compact-escape-hosted-candidate/v2','status':'strict-checks-complete-independent-review-required',
      'proof_source_commit':SOURCE_HEAD,'workflow_commit':os.environ['GITHUB_SHA'],
      'workflow_sha':os.environ.get('GITHUB_WORKFLOW_SHA'),'run_id':os.environ['GITHUB_RUN_ID'],
      'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'compiler_sha256':BINARY_SHA,
      'targets':targets,'owned_source_sha256':owned_before,'started_unix':start,'finished_unix':time.time(),
      'source_replay_validation':replay,
      'target_receipts':{m:sha(B.RECEIPTS/(m+'.json')) for m in targets},
      'scope':'All owned roots freshly strict; unchanged inherited project receipts recursively validated; official pinned external caches are an inherited foundation. This candidate does not grant blueprint status automatically.'})

if __name__=='__main__':main()

