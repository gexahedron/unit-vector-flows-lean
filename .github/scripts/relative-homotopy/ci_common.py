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
HEAD_BRANCH='codex/relative-homotopy-validation-20261207-f785'
BASE_BRANCH='main'
# Exact fresh implementation/audit targets and the exhaustive public API are pinned.
EXPECTED_TARGETS = ["JainFirst.Pairwise.NativeRelativeContinuationScale","JainFirst.Pairwise.NativeRelativeContinuationPerturbation","JainFirst.Pairwise.NativeRelativeContinuationCompactCore","JainFirst.Pairwise.NativeRelativeContinuationCompact","JainFirst.Pairwise.NativeRelativeContinuationCompactSelected","JainFirst.Pairwise.NativeRelativeContinuationWindows","JainFirst.Pairwise.NativeRelativeContinuationCompactRelative","JainFirst.Pairwise.NativeRelativeContinuationJets","JainFirst.Pairwise.NativeRelativeContinuationMovingClock","JainFirst.Pairwise.NativeRelativeContinuationMovingData","JainFirst.Pairwise.NativeRelativeContinuationMovingTracks","JainFirst.Pairwise.NativeRelativeContinuationMovingSelected","JainFirst.Pairwise.NativeRelativeContinuationDensity","JainFirst.Pairwise.NativeRelativeContinuationCompactJets","JainFirst.Pairwise.NativeRelativeContinuationMovingConfinement","JainFirst.Pairwise.NativeRelativeContinuationMovingRelative","JainFirst.Pairwise.NativeRelativeContinuationMovingJets","JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeGeometry","JainFirst.Pairwise.NativeRelativeContinuationMovingRelativeSupport","JainFirst.Pairwise.NativeRelativeContinuationTranslatedDensity","JainFirst.Pairwise.NativeRelativeContinuationAudit"]
EXPECTED_AUDIT_SHA256 = "fdefe706b3e6f3ce70405f05074a4fc6f4406dfbf1f8fbb170e49476c04e0953"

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
    require(os.environ.get('GITHUB_REPOSITORY')=='gexahedron/unit-vector-flows-lean' and os.environ.get('GITHUB_EVENT_NAME')=='pull_request' and os.environ.get('GITHUB_HEAD_REF')==HEAD_BRANCH and os.environ.get('GITHUB_BASE_REF')==BASE_BRANCH,'Unexpected repository or validation-only pull request')
    event=json.loads(pathlib.Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    require(event['pull_request']['head']['repo']['full_name']=='gexahedron/unit-vector-flows-lean','Only the same-repository owned validation branch is accepted')
    require(len(SOURCE_HEAD)==40 and all(c in '0123456789abcdef' for c in SOURCE_HEAD),'Pin exact immutable proof source before publication')
    require(subprocess.check_output(['git','-C',str(SCRIPTS.parents[2]),'rev-parse','HEAD'],text=True).strip()
            ==event['pull_request']['head']['sha'],'Helper checkout is not the event exact head')
    require(SPEC['validation_mode'] == 'full-audit'
            and hashlib.sha256(json.dumps(SPEC['audits'], sort_keys=True,
                separators=(',', ':'), ensure_ascii=True).encode()).hexdigest() == EXPECTED_AUDIT_SHA256,
            'The exact exhaustive origin/public-kind/Std3 audit inventory changed')
    require(SPEC['targets'] == EXPECTED_TARGETS and len(set(EXPECTED_TARGETS)) == 21
            and set(SPEC['files']) == {m.replace('.', '/') + '.lean' for m in EXPECTED_TARGETS},
            'The twenty implementation roots plus their fresh audit changed')
    require(len(SPEC['audits']) == 1
            and SPEC['audits'][0]['audit_module'] == EXPECTED_TARGETS[-1]
            and set(SPEC['audits'][0]['required_heads']) == set(EXPECTED_TARGETS[:-1])
            and sum(len(v) for v in SPEC['audits'][0]['required_heads'].values()) == 260,
            'The exact twenty origins and 260 required public heads are mandatory')
    require(not (BUILD/'relative-homotopy-diagnostic-result.json').exists(),
            'A full-audit run must not inherit an earlier diagnostic result')

    if prepared:
        marker=json.loads((BASE/'.relative-homotopy-ci-owned.json').read_text())
        require(marker['run_id']==os.environ['GITHUB_RUN_ID'] and marker['source_commit']==SOURCE_HEAD,'Workspace belongs to another job/source')
        require(subprocess.check_output(['git','-C',str(REPO),'rev-parse','HEAD'],text=True).strip()==SOURCE_HEAD,'Proof checkout changed')
        require(sha(TOOLCHAIN/'bin/lean')==BINARY_SHA,'Compiler identity changed')
        require({p:sha(REPO/p) for p in SPEC['files']}==SPEC['files'],'Exact target sources changed')
        require({p:sha(REPO/p) for p in SPEC['configuration_files']}==SPEC['configuration_files'],'Pinned root configuration changed')

