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
BASELINE='4f7368f19dd0fb0f637d6dfeeb7795edbfab1a3f'
HEAD_BRANCH='codex/base-conservation-verification-20261206-33b22'
BASE_BRANCH='main'
# Final origin/public inventory is pinned before publication.
EXPECTED_PUBLIC_HEADS = 47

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
    require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted' and os.environ.get('RUNNER_OS')=='Linux','Run only on this owned isolated GitHub-hosted Linux runner')
    require(os.environ.get('GITHUB_REPOSITORY')=='gexahedron/unit-vector-flows-lean' and os.environ.get('GITHUB_EVENT_NAME')=='push' and os.environ.get('GITHUB_REF')=='refs/heads/'+HEAD_BRANCH,'Unexpected repository or validation-only push')
    event=json.loads(pathlib.Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    require(len(SOURCE_HEAD)==40 and all(c in '0123456789abcdef' for c in SOURCE_HEAD),'Pin exact immutable proof source before publication')
    require(subprocess.check_output(['git','-C',str(SCRIPTS.parents[2]),'rev-parse','HEAD'],text=True).strip()
            ==os.environ['GITHUB_SHA'],'Helper checkout is not the event exact head')
    require(len(SPEC['targets'])==len(set(SPEC['targets']))==13
            and set(SPEC['files'])=={m.replace('.','/')+'.lean' for m in SPEC['targets']},'The thirteen fresh targets changed')
    require(len(SPEC['audits'])==1 and len({a['audit_module'] for a in SPEC['audits']})==1,'The single exhaustive audit root changed')
    origins=[m for a in SPEC['audits'] for m in a['required_heads']]
    require(len(origins)==len(set(origins))==12 and set(SPEC['targets'])==set(origins)|{a['audit_module'] for a in SPEC['audits']},'Implementation origin coverage changed')
    require(isinstance(EXPECTED_PUBLIC_HEADS, int) and EXPECTED_PUBLIC_HEADS > 0, 'Pin the final public inventory before publication')
    require(sum(len(h) for a in SPEC['audits'] for h in a['required_heads'].values())==EXPECTED_PUBLIC_HEADS,'Required public inventory changed')

    require(len(SPEC['incremental_frontier'])==119 and len(SPEC['mandatory_source_replay'])==41,
            'The fixed119 frontier/41mandatory sourceepoch contract changed')
    require(not set(SPEC['incremental_frontier'])&set(SPEC['mandatory_source_replay']),
            'Frontier overlaps mandatory current-run fresh scope')
    require(set(SPEC['mandatory_source_replay'])==set(SPEC['targets'])|set(SPEC['source_epoch_replays']),
            'Original34 replay union13 fresh scope changed')
    require(len(SPEC['shared_frontier'])==98 and set(SPEC['shared_frontier'])<=set(SPEC['incremental_frontier']) and
            all(h==SPEC['incremental_frontier'][m] for m,h in SPEC['shared_frontier'].items()),
            'Shared98 differs from frozen119 source scope')
    require(all(len(h)==64 and all(c in '0123456789abcdef' for c in h)
                for table in (SPEC['incremental_frontier'],SPEC['mandatory_source_replay']) for h in table.values()),
            'Invalid frozen project source identity')
    preserved={'JainFirst.Floer.GraphStageDiscClass','JainFirst.Floer.GraphStageDiscSupport','JainFirst.Pairwise.GraphStageDiscDegrees'}
    require(set(SPEC['preserved_frontier_recipes'])==preserved and
            set(SPEC['resource_adjustments'])==set(SPEC['incremental_frontier'])-preserved and
            len(SPEC['resource_adjustments'])==116,'Static116 remaining frontier resource scope changed')
    for module,profile in SPEC['resource_adjustments'].items():
        require(profile['source_sha256']==SPEC['incremental_frontier'][module] and
                profile['previous_initial_memory_mib'] in (4096,6144,10000) and
                profile['initial_memory_mib']==10000 and profile['minimum_available_mib']==12048 and
                profile['isolated'] is True,'Static frontier resource/source profile changed: '+module)
    for module,profile in SPEC['preserved_frontier_recipes'].items():
        require(profile['source_sha256']==SPEC['incremental_frontier'][module] and
                profile['initial_memory_mib']==4096,'Successful4k recipe changed: '+module)
    require(set(SPEC['fresh_resource_adjustments'])==set(SPEC['mandatory_source_replay']) and
            len(SPEC['fresh_resource_adjustments'])==41,'Current-run-fresh41 resource scope changed')
    require(all(row['source_sha256']==SPEC['mandatory_source_replay'][module] and
                row['initial_memory_mib']==10000 and row['minimum_available_mib']==12048 and
                row['isolated'] is True
                for module,row in SPEC['fresh_resource_adjustments'].items()),
            'Current-run-fresh support source/resource profile changed')
    if prepared:
        marker=json.loads((BASE/'.base-conservation-resume-ci-owned.json').read_text())
        require(marker['run_id']==os.environ['GITHUB_RUN_ID'] and marker['source_commit']==SOURCE_HEAD,'Workspace belongs to another job/source')
        require(subprocess.check_output(['git','-C',str(REPO),'rev-parse','HEAD'],text=True).strip()==SOURCE_HEAD,'Proof checkout changed')
        require(sha(TOOLCHAIN/'bin/lean')==BINARY_SHA,'Compiler identity changed')
        require({p:sha(REPO/p) for p in SPEC['files']}==SPEC['files'],'Exact target sources changed')
        require({p:sha(REPO/p) for p in SPEC['configuration_files']}==SPEC['configuration_files'],'Pinned root configuration changed')

