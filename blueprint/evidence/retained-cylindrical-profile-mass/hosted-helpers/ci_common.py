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
BINARY_SHA='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
BASELINE='1cabafaff1e8a0c9833e419511dd08a774218a27'
BASELINE_DAG='e9ac5bb44689935cf4003877ed00ab420ff7f910f30d0d664395ba8b71161d9d'
HEAD_BRANCH='codex/profile-mass-verification-20261206-606cb5'
BASE_BRANCH='codex/base-conservation-verification-20261206-33b22'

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

def checkpoint_identity():
    """One explicitly reviewed checkpoint, never a prefix or fallback search."""
    checkpoint=SPEC['checkpoint']
    source=checkpoint['source_commit'];run=checkpoint['run_id'];attempt=checkpoint['run_attempt']
    require(isinstance(source,str) and len(source)==40 and all(c in '0123456789abcdef' for c in source),'Checkpoint source must be an immutable commit')
    require(isinstance(run,str) and run.isdigit() and isinstance(attempt,str) and attempt.isdigit(),'Checkpoint must identify one producer run and attempt')
    schema=checkpoint['marker']['schema']
    if schema=='cylindrical-profile-mass-exact-source-cache/v1':
        marker={'schema':schema,'source_commit':source,'original_baseline_source':BASELINE,
          'compiler_sha256':BINARY_SHA,'run_id':run,'run_attempt':attempt,
          'scope':'Per-module receipt and full changed-source replay guards remain mandatory on restoration.'}
        key='cylindrical-profile-mass-v1-linux-x64-606cb5-run-'+run+'-attempt-'+attempt
    elif schema=='base-conservation-exact-source-cache/v1':
        require(source==BASELINE,'The base checkpoint must retain the exact baseline source')
        marker={'schema':schema,'source_commit':BASELINE,'compiler_sha256':BINARY_SHA,
          'source_dag_sha256':BASELINE_DAG}
        key='base-conservation-v1-linux-x64-'+BASELINE+'-'+BINARY_SHA[:16]+'-run-'+run+'-attempt-'+attempt
    else:
        raise RuntimeError('Unrecognized exact checkpoint schema')
    require(checkpoint['marker']==marker,'Checkpoint marker differs from its declared source/compiler/run identity')
    require(checkpoint['key']==key,'Checkpoint key differs from its exact producer identity')
    return checkpoint

def guard(prepared=True):
    require(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted' and os.environ.get('RUNNER_OS')=='Linux','Run only on this owned isolated GitHub-hosted Linux runner')
    require(os.environ.get('GITHUB_REPOSITORY')=='gexahedron/unit-vector-flows-lean' and os.environ.get('GITHUB_EVENT_NAME')=='pull_request' and os.environ.get('GITHUB_HEAD_REF')==HEAD_BRANCH and os.environ.get('GITHUB_BASE_REF')==BASE_BRANCH,'Unexpected repository or validation-only pull request')
    event=json.loads(pathlib.Path(os.environ['GITHUB_EVENT_PATH']).read_text())
    require(event['pull_request']['head']['repo']['full_name']=='gexahedron/unit-vector-flows-lean','Only the same-repository owned validation branch is accepted')
    require(len(SOURCE_HEAD)==40 and all(c in '0123456789abcdef' for c in SOURCE_HEAD),'Pin exact immutable proof source before publication')
    checkpoint_identity()
    if prepared:
        marker=json.loads((BASE/'.cylindrical-profile-mass-ci-owned.json').read_text())
        require(marker['run_id']==os.environ['GITHUB_RUN_ID'] and marker['source_commit']==SOURCE_HEAD,'Workspace belongs to another job/source')
        require(subprocess.check_output(['git','-C',str(REPO),'rev-parse','HEAD'],text=True).strip()==SOURCE_HEAD,'Proof checkout changed')
        require(subprocess.run(['git','-C',str(REPO),'diff','--quiet','HEAD','--','JainFirst','lean-toolchain','lakefile.toml','lake-manifest.json']).returncode==0,'Tracked proof sources or root configuration changed')
        require(not subprocess.check_output(['git','-C',str(REPO),'ls-files','--others','--exclude-standard','--','JainFirst/**/*.lean'],text=True).strip(),'Unexpected untracked project proof source')
        require(sha(TOOLCHAIN/'bin/lean')==BINARY_SHA,'Compiler identity changed')
        require({p:sha(REPO/p) for p in SPEC['files']}==SPEC['files'],'Exact target sources changed')

