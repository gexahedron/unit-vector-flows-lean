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
HEAD_BRANCH='codex/verify-ordinary-boundary-20261205-cbf0'
BASE_BRANCH='main'
# Final origin/public inventory is pinned before publication.
EXPECTED_PUBLIC_HEADS = 192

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
    require(os.environ.get('CONSERVATION_CI_WORKFLOW_SHA')==os.environ.get('GITHUB_SHA'),'Helper workflow is not the exact pushed helper revision')
    require(len(SOURCE_HEAD)==40 and all(c in '0123456789abcdef' for c in SOURCE_HEAD),'Pin exact immutable proof source before publication')
    require(subprocess.check_output(['git','-C',str(SCRIPTS.parents[2]),'rev-parse','HEAD'],text=True).strip()
            ==os.environ['GITHUB_SHA'],'Helper checkout is not the event exact head')
    require(len(SPEC['targets'])==len(set(SPEC['targets']))==24
            and set(SPEC['files'])=={m.replace('.','/')+'.lean' for m in SPEC['targets']},'The24 fresh targets changed')
    require(len(SPEC['audits'])==4 and len({a['audit_module'] for a in SPEC['audits']})==4,'The four exhaustive audit roots changed')
    origins=[m for a in SPEC['audits'] for m in a['required_heads']]
    require(len(origins)==len(set(origins))==19 and set(SPEC['targets'])==set(origins)|{a['audit_module'] for a in SPEC['audits']}|{'JainFirst.Pairwise.NativeOrdinaryCurvedPackage'},'Implementation origin/aggregation coverage changed')
    require(isinstance(EXPECTED_PUBLIC_HEADS, int) and EXPECTED_PUBLIC_HEADS > 0, 'Pin the final public inventory before publication')
    require(sum(len(h) for a in SPEC['audits'] for h in a['required_heads'].values())==EXPECTED_PUBLIC_HEADS,'Required public inventory changed')

    require(len(SPEC['incremental_frontier'])==139 and len(SPEC['mandatory_source_replay'])==40,
            'The explicit139 frontier or mandatory40 replay inventory changed')
    require(not (set(SPEC['incremental_frontier'])&set(SPEC['mandatory_source_replay'])) and
            set(SPEC['targets'])<=set(SPEC['mandatory_source_replay']),
            'Frontier/fresh owned scope overlap or omission')
    require(all(m.startswith('JainFirst.') and len(h)==64 and all(c in '0123456789abcdef' for c in h)
                for table in (SPEC['incremental_frontier'],SPEC['mandatory_source_replay'])
                for m,h in table.items()),'Invalid frozen project source identity')

    require(len(SPEC['shared_frontier'])==98 and set(SPEC['shared_frontier'])<=set(SPEC['incremental_frontier']) and
            all(h==SPEC['incremental_frontier'][m] for m,h in SPEC['shared_frontier'].items()),
            'Shared98 priority inventory differs from frozen139 source scope')
    replay=SPEC['replay_authorization']
    require(len(replay['original_mandatory_source_replay'])==37 and
            len(replay['additional_named_sources'])==3 and
            set(SPEC['mandatory_source_replay'])==set(replay['original_mandatory_source_replay'])|set(replay['additional_named_sources']) and
            replay['additional_named_sources']==SPEC['graph_identity']['additional_named_project_sources'] and
            all(SPEC['mandatory_source_replay'][m]==h for m,h in replay['additional_named_sources'].items()),
            'Old37 freshness or exact3 named Main additions changed')
    require(set(SPEC['fresh_resource_adjustments'])==set(SPEC['mandatory_source_replay']) and
            all(row['source_sha256']==SPEC['mandatory_source_replay'][module] and
                row['initial_memory_mib']==10000 and row['minimum_available_mib']==12048 and row['isolated'] is True
                for module,row in SPEC['fresh_resource_adjustments'].items()),
            'Static40 source-pinned fresh support resource scope changed')
    successful4k={'JainFirst.Floer.GraphStageDiscClass','JainFirst.Floer.GraphStageDiscSupport',
                  'JainFirst.Pairwise.GraphStageDiscDegrees'}
    require(set(SPEC['preserved_frontier_recipes'])==successful4k and
            set(SPEC['resource_adjustments'])==set(SPEC['incremental_frontier'])-successful4k and
            len(SPEC['resource_adjustments'])==136,
            'Static remaining136 initial resource scope changed')
    require(all(row['source_sha256']==SPEC['incremental_frontier'][module] and
                row['initial_memory_mib']==10000 and row['minimum_available_mib']==12048 and
                row['isolated'] is True
                for module,row in SPEC['resource_adjustments'].items()) and
            all(row['source_sha256']==SPEC['incremental_frontier'][module] and
                row['initial_memory_mib']==4096
                for module,row in SPEC['preserved_frontier_recipes'].items()),
            'Source-pinned initial frontier or successful4GiB recipe changed')
    if prepared:
        marker=json.loads((BASE/'.ordinary-boundary-ci-owned.json').read_text())
        require(marker['run_id']==os.environ['GITHUB_RUN_ID'] and marker['source_commit']==SOURCE_HEAD,'Workspace belongs to another job/source')
        require(subprocess.check_output(['git','-C',str(REPO),'rev-parse','HEAD'],text=True).strip()==SOURCE_HEAD,'Proof checkout changed')
        require(sha(TOOLCHAIN/'bin/lean')==BINARY_SHA,'Compiler identity changed')
        require({p:sha(REPO/p) for p in SPEC['files']}==SPEC['files'],'Exact target sources changed')
        require({p:sha(REPO/p) for p in SPEC['configuration_files']}==SPEC['configuration_files'],'Pinned root configuration changed')
        for table in (SPEC['incremental_frontier'],SPEC['mandatory_source_replay']):
            require({m:sha(REPO/(m.replace('.','/')+'.lean')) for m in table}==table,
                    'Frozen frontier or mandatory replay source changed')
