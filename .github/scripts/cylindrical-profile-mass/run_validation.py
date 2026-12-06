"""Run exact targets with the preserved bounded receipt and source-replay checks."""
import json, os, pathlib, re, subprocess, sys, time
from ci_common import BASE, BASELINE, BASELINE_DAG, BUILD, REPO, SPEC, SOURCE_HEAD, TOOLCHAIN, BINARY_SHA, guard, require, sha, write_json

def collect_audit(log):
    """Check the fresh audit transcript as well as its successful Lean command."""
    text=log.read_text()
    rows={kind:[json.loads(value) for value in re.findall(
        r'NATIVE_CYLINDRICAL_PROFILE_MASS_'+kind+r' (\{[^\n]*\})',text)]
        for kind in ['AXIOMS','ORIGIN','SUMMARY']}
    require(len(rows['SUMMARY'])==1,'Missing or duplicate fresh profile-mass audit summary')
    summary=rows['SUMMARY'][0]
    require(summary['origins']==2 and summary['required_public']==6,'Wrong audit owner/public-head inventory')
    require(len(rows['ORIGIN'])==2 and len(rows['AXIOMS'])==summary['declarations'],'Incomplete audit transcript')
    expected_owners=set(SPEC['targets'])-{'JainFirst.Pairwise.NativeCylindricalProfileMassAudit'}
    require({row['module'] for row in rows['ORIGIN']}==expected_owners,'Unexpected implementation origins')
    require(len({row['name'] for row in rows['AXIOMS']})==len(rows['AXIOMS']),'Duplicate actual-origin declaration')
    require(sum(row['required_public'] for row in rows['AXIOMS'])==6,'Incomplete public theorem-head audit')
    allowed={'propext','Classical.choice','Quot.sound'}
    require(set(summary['distinct_axioms'])<=allowed,'Unexpected summary axiom')
    require(all(set(row['axioms'])<=allowed and row['module'] in expected_owners for row in rows['AXIOMS']),'Unexpected recursive axiom or declaration owner')
    return {'summary':summary,'origins':rows['ORIGIN'],'log_sha256':sha(log)}

def main():
    guard()
    marker=BUILD/'ci-cache-pin.json'
    require(marker.is_file(),'Exact requested checkpoint marker is missing')
    if marker.exists():
        old=json.loads(marker.read_text())
        expected={'schema':'base-conservation-exact-source-cache/v1','source_commit':BASELINE,'compiler_sha256':BINARY_SHA,'source_dag_sha256':BASELINE_DAG}
        # This draft restores exactly one completed base checkpoint. Adopting a
        # later own checkpoint needs an explicit reviewed key/marker update.
        require(old==expected,'Restored cache does not match the exact pinned base source/compiler/DAG')
    sys.path.insert(0,str(BUILD))
    import lean_build as B
    targets=SPEC['targets']
    require(len(targets)==3 and set(targets)==B.OWNED_ROOT_RESOURCE_MODULES,
      'The precautionary isolated resource profile must bind exactly the three exact owned roots')
    nodes=B.closure(targets)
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
    code=B.run(targets,3,set(targets))
    require(code==0,'The strict queue failed; see retained compiler logs')
    require(all(B.local_receipt_current(m,nodes[m],True) for m in targets),'A strict target has no current exact receipt')
    replay=B.validate_source_replay_closure(nodes,set(targets))
    audit=collect_audit(B.LOGS/'JainFirst.Pairwise.NativeCylindricalProfileMassAudit.log')
    guard();require({p:sha(REPO/p) for p in SPEC['files']}==owned_before,'Owned proof sources changed during validation')
    write_json(BUILD/'cylindrical-profile-mass-acceptance-candidate.json',{
      'schema':'cylindrical-profile-mass-hosted-candidate/v1','status':'strict-checks-complete-independent-review-required',
      'proof_source_commit':SOURCE_HEAD,'workflow_commit':os.environ['GITHUB_SHA'],
      'workflow_sha':os.environ.get('GITHUB_WORKFLOW_SHA'),'run_id':os.environ['GITHUB_RUN_ID'],
      'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'compiler_sha256':BINARY_SHA,
      'targets':targets,'owned_source_sha256':owned_before,'started_unix':start,'finished_unix':time.time(),
      'source_replay_validation':replay,
      'actual_origin_audit':audit,
      'target_receipts':{m:sha(B.RECEIPTS/(m+'.json')) for m in targets},
      'scope':'All owned roots freshly strict; unchanged inherited project receipts recursively validated; official pinned external caches are an inherited foundation. This candidate does not grant blueprint status automatically.'})

if __name__=='__main__':main()

