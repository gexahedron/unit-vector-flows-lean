"""Identity boundary for this independently owned hosted verification job."""
import hashlib, json, os, pathlib, subprocess
SCRIPTS=pathlib.Path(__file__).resolve().parent
SPEC=json.loads((SCRIPTS/'expected-sources.json').read_text())
SOURCE_HEAD=SPEC['source_commit']
# Keep the producer's logical paths inside this disposable runner so unchanged
# source-bound receipts can be checked without rewriting their path bindings.
BASE=pathlib.Path('/workspace/scratch/33b22a72589c')
REPO=BASE/'unit-vector-flows-lean'
BUILD=BASE/'build'
TOOLCHAIN=pathlib.Path('/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux')
METADATA=BASE/'checkpoint-metadata'
CHECKPOINT=BASE
BINARY_SHA='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
BASELINE='1cabafaff1e8a0c9833e419511dd08a774218a27'
BASELINE_DAG='e9ac5bb44689935cf4003877ed00ab420ff7f910f30d0d664395ba8b71161d9d'
HEAD_BRANCH='codex/continuation-boundary-collar-validation-20261207-382f'
BASE_BRANCH='main'
# Final origin/public inventory is pinned before publication.
EXPECTED_PUBLIC_HEADS = SPEC['required_public_heads']

def require(ok,msg):
    if not ok:raise RuntimeError(msg)

def sha(path):
    h=hashlib.sha256()
    with pathlib.Path(path).open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()

def write_json(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,indent=2,sort_keys=True)+'\n')

def guard(prepared=True):
    require(SPEC.get('publication_ready') is True, 'Draft helper must be fully pinned and reviewed before publication')
    require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted' and os.environ.get('RUNNER_OS')=='Linux','Run only on this owned isolated GitHub-hosted Linux runner')
    require(os.environ.get('GITHUB_REPOSITORY')=='gexahedron/unit-vector-flows-lean' and os.environ.get('GITHUB_EVENT_NAME')=='pull_request' and os.environ.get('GITHUB_HEAD_REF')==HEAD_BRANCH and os.environ.get('GITHUB_BASE_REF')==BASE_BRANCH,'Unexpected repository or validation-only pull request')
    event=json.loads(pathlib.Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    require(event['pull_request']['head']['repo']['full_name']=='gexahedron/unit-vector-flows-lean','Only the same-repository owned validation branch is accepted')
    require(len(SOURCE_HEAD)==40 and all(c in '0123456789abcdef' for c in SOURCE_HEAD),'Pin exact immutable proof source before publication')
    require(subprocess.check_output(['git','-C',str(SCRIPTS.parents[2]),'rev-parse','HEAD'],text=True).strip()
            ==event['pull_request']['head']['sha'],'Helper checkout is not the event exact head')
    require(type(SPEC['target_count']) is int and SPEC['target_count'] > 1
            and len(SPEC['targets'])==len(set(SPEC['targets']))==SPEC['target_count']
            and set(SPEC['files'])=={m.replace('.','/')+'.lean' for m in SPEC['targets']},'The pinned fresh target inventory changed')
    require(len(SPEC['audits'])==1 and len({a['audit_module'] for a in SPEC['audits']})==1,'The single exhaustive audit root changed')
    origins=[m for a in SPEC['audits'] for m in a['required_heads']]
    require(type(SPEC['origin_count']) is int and SPEC['origin_count'] > 0
            and len(origins)==len(set(origins))==SPEC['origin_count'] and set(SPEC['targets'])==set(origins)|{a['audit_module'] for a in SPEC['audits']},'Implementation origin coverage changed')
    require(isinstance(EXPECTED_PUBLIC_HEADS, int) and EXPECTED_PUBLIC_HEADS > 0, 'Pin the final public inventory before publication')
    require(sum(len(h) for a in SPEC['audits'] for h in a['required_heads'].values())==EXPECTED_PUBLIC_HEADS,'Required public inventory changed')

    require(isinstance(SPEC.get('dependency_source_commit'), str)
            and len(SPEC['dependency_source_commit']) == 40
            and all(c in '0123456789abcdef' for c in SPEC['dependency_source_commit']),
            'Pin the exact immutable boundary-collar dependency source')
    require(isinstance(SPEC.get('dependency_files'), dict) and SPEC['dependency_files'],
            'Pin the boundary-collar dependency file inventory')
    require(not set(SPEC['dependency_files']) & set(SPEC['files']), 'Dependency and owned-root source sets overlap')

    if prepared:
        marker=json.loads((BASE/'.continuation-boundary-collar-ci-owned.json').read_text())
        require(marker['run_id']==os.environ['GITHUB_RUN_ID'] and marker['source_commit']==SOURCE_HEAD,'Workspace belongs to another job/source')
        require(subprocess.check_output(['git','-C',str(REPO),'rev-parse','HEAD'],text=True).strip()==SOURCE_HEAD,'Proof checkout changed')
        require(sha(TOOLCHAIN/'bin/lean')==BINARY_SHA,'Compiler identity changed')
        require({p:sha(REPO/p) for p in SPEC['files']}==SPEC['files'],'Exact target sources changed')
        require({p:sha(REPO/p) for p in SPEC['configuration_files']}==SPEC['configuration_files'],'Pinned root configuration changed')

        require({p:sha(REPO/p) for p in SPEC['dependency_files']}==SPEC['dependency_files'],'Unchanged permitted universal dependency sources differ')
