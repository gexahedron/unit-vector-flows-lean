"""Run exact targets with the preserved bounded receipt and source-replay checks."""
import json, os, pathlib, subprocess, sys, time
from ci_common import BASE, BASELINE, BASELINE_DAG, BUILD, REPO, SPEC, SOURCE_HEAD, TOOLCHAIN, BINARY_SHA, guard, require, sha, write_json

def main():
    guard()
    marker=BUILD/'ci-cache-pin.json'
    if marker.exists():
        old=json.loads(marker.read_text())
        expected={'schema':'base-conservation-exact-source-cache/v1','source_commit':BASELINE,'compiler_sha256':BINARY_SHA,'source_dag_sha256':BASELINE_DAG}
        # A foreign marker never authorizes reuse; the cache action is a transport.
        our_cache=(old.get('schema')=='cylindrical-native-zero-exact-source-cache/v1' and old.get('compiler_sha256')==BINARY_SHA and old.get('original_baseline_source')==BASELINE and isinstance(old.get('source_commit'),str) and len(old['source_commit'])==40)
        require(old==expected or our_cache,'Restored cache is not a recognized source/compiler epoch')
    sys.path.insert(0,str(BUILD))
    import lean_build as B
    targets=SPEC['targets']
    require(len(targets)==13 and set(targets)==B.OWNED_ROOT_RESOURCE_MODULES,
      'The precautionary isolated resource profile must bind exactly the unchanged thirteen owned roots')
    nodes=B.closure(targets)
    project_modules={m for m,n in nodes.items() if n['root']==REPO}
    require(SOURCE_HEAD==B.PENDING_INHERITED_RESOURCE_SOURCE and
      len(B.PENDING_INHERITED_RESOURCE_MODULES)==643 and
      B.PENDING_INHERITED_RESOURCE_MODULES<=project_modules and
      not B.PENDING_INHERITED_RESOURCE_MODULES.intersection(targets),
      'The precautionary inherited profile must bind exactly the reviewed 643 project modules at the pinned source, with no owned-root overlap')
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
    write_json(BUILD/'cylindrical-zero-acceptance-candidate.json',{
      'schema':'cylindrical-native-zero-hosted-candidate/v1','status':'strict-checks-complete-independent-review-required',
      'proof_source_commit':SOURCE_HEAD,'workflow_commit':os.environ['GITHUB_SHA'],
      'workflow_sha':os.environ.get('GITHUB_WORKFLOW_SHA'),'run_id':os.environ['GITHUB_RUN_ID'],
      'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'compiler_sha256':BINARY_SHA,
      'targets':targets,'owned_source_sha256':owned_before,'started_unix':start,'finished_unix':time.time(),
      'source_replay_validation':replay,
      'target_receipts':{m:sha(B.RECEIPTS/(m+'.json')) for m in targets},
      'scope':'All owned roots freshly strict; unchanged inherited project receipts recursively validated; official pinned external caches are an inherited foundation. This candidate does not grant blueprint status automatically.'})

if __name__=='__main__':main()

