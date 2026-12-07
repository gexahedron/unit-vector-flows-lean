"""Run exact targets with the preserved bounded receipt and source-replay checks."""
import json, os, pathlib, subprocess, sys, time, re
from ci_common import BASE, BASELINE, BUILD, REPO, SPEC, SOURCE_HEAD, TOOLCHAIN, BINARY_SHA, guard, require, sha, write_json

def audit_summary(path, targets):
    parsed = {'AXIOMS': [], 'ORIGIN': [], 'SUMMARY': []}
    for line in path.read_text().splitlines():
        m = re.search(r'NATIVE_BASE_ALL_STAGE_CONSERVATION_(AXIOMS|ORIGIN|SUMMARY) (\{.*\})', line)
        if m:
            parsed[m[1]].append(json.loads(m[2]))
    require(len(parsed['SUMMARY']) == 1, 'Missing or duplicate actual audit summary')
    summary, rows, origins = parsed['SUMMARY'][0], parsed['AXIOMS'], parsed['ORIGIN']
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    require(summary['origins'] == 12 and summary['required_public'] == 47, 'Wrong audit scope')
    require(len(origins) == 12 and {r['module'] for r in origins} == set(targets[:-1]), 'Wrong actual audit origins')
    require({r['module'] for r in rows} == set(targets[:-1]), 'Omitted actual declaration origin')
    require(len({r['name'] for r in rows}) == len(rows) == summary['declarations'], 'Duplicate or missing declarations')
    require(sum(r['private'] for r in rows) == summary['private'], 'Wrong private declaration count')
    require(sum(r['required_public'] for r in rows) == 47, 'Wrong required public-head count')
    expected_heads={name:owner for owner,heads in SPEC['audits'][0]['required_heads'].items() for name in heads}
    actual_heads={r['name']:r['module'] for r in rows if r['required_public']}
    require(actual_heads==expected_heads,'Exact public-head names/origins differ from immutable source inventory')
    require(set(summary['distinct_axioms']) == {a for r in rows for a in r['axioms']} <= allowed,
            'Unexpected recursive axioms')
    for origin in origins:
        belonging = [r for r in rows if r['module'] == origin['module']]
        require(len(belonging) == origin['declarations']
                and sum(r['private'] for r in belonging) == origin['private']
                and sum(r['required_public'] for r in belonging) == origin['required_public'], 'Origin count mismatch')
    return parsed


def main():
    guard()
    marker=BUILD/'ci-cache-pin.json'
    require(marker.is_file() and not marker.is_symlink(),'The exact restored checkpoint marker is required')
    require(json.loads(marker.read_text())==SPEC['restore_marker'],'Restored checkpoint marker differs from the one immutable allowed producer')
    sys.path.insert(0,str(BUILD))
    import lean_build as B
    targets=SPEC['targets'];nodes=B.closure(targets)
    affected=B.configure_source_replay(nodes)
    required=set(SPEC['source_epoch_replays'])
    require(set(affected)==set(SPEC['mandatory_source_replay']),'Actual sourceepoch replay differs from frozen41 union')
    require(required <= affected,'A preserved source-epoch replay obligation is missing')
    forced=set(targets)|affected
    require(len(set(targets)|required)==41 and len(targets)==13,'The original fresh scope changed')
    write_json(BUILD/'fresh-scope.json',{'strict_roots':targets,'preserved_source_epoch_replays':sorted(required),'actual_recursive_replays':sorted(affected),'forced_fresh':sorted(forced)})
    from verify_imports import verify_exact_imports
    verify_exact_imports(B,nodes)
    def source_snapshot():
        return {m:{'source_sha256':sha(n['source']),'imports':n['imports'],'package_configuration':B.package_configuration(n),'package_options':B.package_options(m,n)} for m,n in sorted(nodes.items())}
    graph_before=source_snapshot();write_json(BUILD/'full-source-dag-before.json',graph_before)
    owned_before={p:sha(REPO/p) for p in SPEC['files']}
    # Every owned source is compiled freshly in this job. Preserve inherited
    # progress, and retain every original exact-source/child/output guard.
    for m in sorted(forced):
        B.archive_receipt(m)
        rp=B.RECEIPTS/(m+'.json')
        if rp.exists():rp.unlink()
        for p in B.outputs(nodes[m]['output']):
            if p.exists() or p.is_symlink():p.unlink()
    start=time.time()
    code=B.run(targets,1,set(targets))
    require(code==0,'The strict queue failed; see retained compiler logs')
    require(all(B.local_receipt_current(m,nodes[m],True) for m in targets),'A strict target has no current exact receipt')
    replay=B.validate_source_replay_closure(nodes,set(targets))
    for m in sorted(forced):
        q=json.loads((B.RECEIPTS/(m+'.json')).read_text());ci=q.get('ciExecution',{})
        require(ci.get('GITHUB_RUN_ID')==os.environ['GITHUB_RUN_ID'] and ci.get('GITHUB_RUN_ATTEMPT')==os.environ['GITHUB_RUN_ATTEMPT'] and ci.get('started_unix_time',0)>=start and q.get('sourceReplay',{}).get('started_unix_time',0)>=start and q.get('sourceReplay',{}).get('started_unix_time')==ci.get('started_unix_time'),'Required fresh compiler invocation is not from this run: '+m)
    audit=[audit_summary(B.LOGS/(targets[-1]+'.log'),targets)]
    write_json(BUILD/'audit-summary.json',audit)
    graph_after=source_snapshot();write_json(BUILD/'full-source-dag-after.json',graph_after)
    require(graph_before==graph_after,'Full recursive source/configuration DAG changed during validation')
    guard();require({p:sha(REPO/p) for p in SPEC['files']}==owned_before,'Owned proof sources changed during validation')
    write_json(BUILD/'base-conservation-resume-acceptance-candidate.json',{
      'schema':'base-conservation-resume-hosted-candidate/v1','status':'strict-checks-complete-independent-review-required',
      'proof_source_commit':SOURCE_HEAD,'workflow_commit':os.environ['GITHUB_SHA'],
      'workflow_sha':os.environ.get('GITHUB_WORKFLOW_SHA'),'run_id':os.environ['GITHUB_RUN_ID'],
      'run_attempt':os.environ['GITHUB_RUN_ATTEMPT'],'compiler_sha256':BINARY_SHA,
      'targets':targets,'owned_source_sha256':owned_before,'started_unix':start,'finished_unix':time.time(),
      'source_replay_validation':replay,'actual_origin_audit':audit,
      'audit_summary_sha256':sha(BUILD/'audit-summary.json'),
      'target_receipts':{m:sha(B.RECEIPTS/(m+'.json')) for m in targets},
      'scope':'All listed owned roots freshly strict; unchanged inherited project receipts recursively validated; official pinned external caches are an inherited foundation. This candidate does not grant blueprint status automatically.'})

if __name__=='__main__':main()

