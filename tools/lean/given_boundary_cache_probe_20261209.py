#!/usr/bin/env python3
"""One named Linux native-cache experiment; no fresh proof/compiler acceptance."""
from __future__ import annotations
import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import urllib.error
import urllib.request
import zipfile

HERE = Path(__file__).resolve().parent
REPOSITORY, REPOSITORY_ID = 'gexahedron/unit-vector-flows-lean', 1477884363
RUN, ATTEMPT, JOB, ARTIFACT = 48268937741, 1, 148181437046, 16266754563
CONTROLLER = '2a78f33cd8390049050510e39cf2f87b0e08fb75'
PROOF = '48d2cf79ff4e0394e1ade73797eb36e80d83b733'
PROVIDER_WORKFLOW = '.github/workflows/native-limit-diagnostic-ba51.yml'
CONTROLLER_WORKFLOW_SHA = 'd9498af6d5e374d7147c859f2a37c54d57682b76ca2390edde19195dd01240cf'
ZIP_SHA = 'cd8587a50dd9183c448cd4f14b50ef5358f39c1df72b5397c9633b9d8fe2d2d4'
INNER_SHA = 'faa0adc2d09e4070e7f49627bc2490284ea4b9f978ebf38342e06fc11a53e783'
MARKER_SHA = 'a6af154514dcc3495d30b648239129444e23933a47598e602179313fd0cfb666'
ZIP_BYTES, INNER_BYTES, UNPACKED_BYTES, FILE_COUNT = 3771479174, 3771478816, 12303174942, 105580
RESERVE = 4*1024**3
COMPILER_SHA = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
CONFIG_SHA = {'lean-toolchain':'582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a',
              'lakefile.toml':'112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d',
              'lake-manifest.json':'540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10'}
PREFIX = 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.'
TARGETS = tuple(PREFIX+n for n in ('PositiveFaceWeightedContribution','PositiveFaceWeightReadback',
                  'PositiveBoundaryWeightCore','PositiveBoundaryWeightTrine','PositiveBoundaryWeightStage'))
AUDIT = PREFIX+'GivenBoundaryWeightAudit20261209'
CONTRIBUTION = 'ci/lean/contributions/given-boundary-weights-20261209.json'
HELPER = 'tools/lean/given_boundary_cache_probe_20261209.py'
WORKFLOW = '.github/workflows/given-boundary-cache-probe-20261209.yml'
CONTROLS = (HELPER, WORKFLOW, 'tools/lean/tests/test_given_boundary_cache_probe_20261209.py',
            'docs/given-boundary-cache-probe-20261209.md','tools/lean/ci.py','tools/lean/lean_gate.py',CONTRIBUTION)
COMMON_SHA = '8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be'
GATE_SHA = '83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e'
STATE = '.given-boundary-cache-probe-ci'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    require(path.is_file() and not path.is_symlink(), 'Missing or linked file: '+str(path))
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1024**2), b''):
            h.update(block)
    return h.hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True)+'\n')


def validate_spec(spec):
    require(spec == {'action':'pair-square--boundary-weight-identity',
                    'roots':list(TARGETS),'audits':[AUDIT]}, 'Different contribution/owner roles')
    return list(TARGETS)


def validate_provider(run, artifact, job, controller_bytes):
    expected = {'id':RUN,'run_attempt':ATTEMPT,'head_sha':CONTROLLER,'event':'push',
                'path':PROVIDER_WORKFLOW,'status':'completed','conclusion':'success'}
    require(all(run.get(k)==v for k,v in expected.items()), 'Wrong named producer run')
    for key in ('repository','head_repository'):
        require(run.get(key,{}).get('id')==REPOSITORY_ID and
                run.get(key,{}).get('full_name')==REPOSITORY, 'Wrong provider repository')
    expected = {'id':ARTIFACT,'name':'lean-checkpoint-1','size_in_bytes':ZIP_BYTES,
                'digest':'sha256:'+ZIP_SHA,'expired':False}
    require(all(artifact.get(k)==v for k,v in expected.items()), 'Wrong named provider artifact')
    expected = {'id':RUN,'head_sha':CONTROLLER,'repository_id':REPOSITORY_ID,
                'head_repository_id':REPOSITORY_ID}
    require(all(artifact.get('workflow_run',{}).get(k)==v for k,v in expected.items()),
            'Artifact producer differs')
    expected = {'id':JOB,'run_id':RUN,'run_attempt':ATTEMPT,'head_sha':CONTROLLER,
                'status':'completed','conclusion':'success'}
    require(all(job.get(k)==v for k,v in expected.items()), 'Wrong successful provider job')
    required_steps = ('Check out the exact proof commit',
        'Bind all source inputs and the explicit contribution scope',
        'Restore locked package sources and official mathlib cache',
        'Build exact dependencies and freshly elaborate the entire contribution',
        'Verify unchanged proof inputs','Package compatible dependency progress',
        'Upload portable dependency checkpoint')
    for name in required_steps:
        rows = [r for r in job.get('steps',[]) if r.get('name')==name]
        require(len(rows)==1 and rows[0].get('status')=='completed' and rows[0].get('conclusion')=='success',
                'Named producer step did not complete successfully: '+name)
    # This one reviewed controller explicitly checked out PROOF. The general
    # same-head guard and ci.py fetch trust policy are deliberately unchanged.
    require(sha(controller_bytes)==CONTROLLER_WORKFLOW_SHA, 'Changed named controller bytes')


def validate_marker(raw, identity):
    require(sha(raw)==MARKER_SHA, 'Changed original checkpoint marker')
    marker = json.loads(raw)
    require(marker.get('schema')=='jain-lean-checkpoint-v1' and marker.get('identity')==identity
            and marker.get('source_commit')==PROOF and marker.get('acceptance')=='cache-and-progress-only',
            'Provider marker/source/ABI mismatch')
    require(identity.get('platform')=='Linux' and identity.get('architecture')=='x86_64'
            and identity.get('compiler_sha256')==COMPILER_SHA
            and identity.get('configuration')==CONFIG_SHA, 'Unsupported current compiler/configuration')
    require(marker.get('producer')=={'GITHUB_REPOSITORY':REPOSITORY,'GITHUB_RUN_ID':str(RUN),
            'GITHUB_RUN_ATTEMPT':str(ATTEMPT),'GITHUB_EVENT_NAME':'push',
            'GITHUB_SHA':CONTROLLER,'GITHUB_WORKFLOW_SHA':CONTROLLER}, 'Original producer roles differ')
    require(isinstance(marker.get('files_sha256'),dict) and len(marker['files_sha256'])==FILE_COUNT,
            'Original inventory differs')
    return marker


def validate_zip(infos):
    require(len(infos)==2 and {i.filename for i in infos}=={'checkpoint.tar.gz','checkpoint.sha256'},
            'Unexpected/duplicate ZIP members')
    for i in infos:
        require(not i.is_dir() and stat.S_IFMT(i.external_attr>>16) in (0,stat.S_IFREG)
                and i.file_size=={'checkpoint.tar.gz':INNER_BYTES,'checkpoint.sha256':84}[i.filename],
                'Linked or incorrectly bounded ZIP member')


def require_space(path, required):
    free = shutil.disk_usage(path).free
    require(free>=required, f'Insufficient disk space: need {required} bytes, have {free}')
    return {'free_bytes':free,'required_bytes':required}


def classification(code, blocked=0):
    if blocked:
        return 'unexpected-compiler-invocation'
    return {0:'cache-only-completed',3:'build-required'}.get(code,'probe-failed')


def compiler_guard(args):
    blocked = args not in (['--version'],['--print-prefix'],['--githash'])
    with Path(os.environ['JAIN_PROBE_GUARD_LOG']).open('a') as f:
        f.write(json.dumps({'args':args,'blocked':blocked})+'\n')
    if blocked:
        print('cache-probe: refusing a compiler invocation', file=sys.stderr)
        return 97
    real = os.environ['JAIN_PROBE_REAL_LEAN']
    os.execv(real,[real,*args])


def source_binding(repo, source):
    git = lambda *a:subprocess.check_output(['git',*a],cwd=repo)
    require(re.fullmatch('[0-9a-f]{40}',source) and git('rev-parse','HEAD').decode().strip()==source,
            'Source checkout moved or is not exact')
    validate_spec(json.loads((repo/CONTRIBUTION).read_text()))
    for name in (*CONTROLS,*CONFIG_SHA,*(m.replace('.','/')+'.lean' for m in (*TARGETS,AUDIT))):
        require(git('show',source+':'+name)==(repo/name).read_bytes(), 'Changed control/source: '+name)
    require(digest(repo/'tools/lean/ci.py')==COMMON_SHA and digest(repo/'tools/lean/lean_gate.py')==GATE_SHA,
            'Common controls differ from reviewed bytes')
    require({p:digest(repo/p) for p in CONFIG_SHA}==CONFIG_SHA, 'Configurations differ')
    names = [p for p in git('ls-files','-z').decode().split('\0') if p]
    return {name:digest(repo/name) for name in names}


def packages(repo):
    lock = json.loads((repo/'lake-manifest.json').read_text())
    result = {}
    for row in lock['packages']:
        require(row['type']=='git' and re.fullmatch('[A-Za-z0-9_-]+',row['name']), 'Unexpected package')
        path = repo/lock['packagesDir']/row['name']
        head = subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
        require(head==row['rev'], 'Package revision differs')
        subprocess.run(['git','-C',str(path),'diff','--exit-code','HEAD','--'],check=True)
        result[row['name']] = {'revision':head,'url':row['url']}
    return result


def download(archive):
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self,*_args,**_kwargs):
            return None
    token = os.environ['GH_TOKEN']
    request = urllib.request.Request(f'https://api.github.com/repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}/zip',
              headers={'Authorization':'Bearer '+token,'Accept':'application/vnd.github+json'})
    try:
        urllib.request.build_opener(NoRedirect).open(request,timeout=60)
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308), 'Artifact download did not redirect')
        url = error.headers['Location']
    else:
        raise ValueError('Artifact redirect missing')
    require(url.startswith('https://'), 'Unsafe artifact transport')
    total = 0
    with urllib.request.urlopen(url,timeout=60) as response, archive.open('xb') as f:
        for block in iter(lambda:response.read(8*1024**2),b''):
            total += len(block)
            require(total<=ZIP_BYTES, 'Artifact exceeded exact byte bound')
            f.write(block)
    require(total==ZIP_BYTES and digest(archive)==ZIP_SHA, 'ZIP size/digest mismatch')


def load_common(repo):
    require(digest(repo/'tools/lean/ci.py')==COMMON_SHA, 'Common restore control changed')
    spec = importlib.util.spec_from_file_location('given_boundary_probe_common_ci',repo/'tools/lean/ci.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def probe(repo, source):
    require(platform.system()=='Linux' and platform.machine()=='x86_64', 'Probe is Linux x86_64 only')
    state = repo/STATE
    require(not state.exists() and not (repo/'.lake').exists(), 'Probe needs a fresh isolated checkout/state')
    # The peak bound includes both archives and the complete 12.303GB namespace,
    # plus four GiB reserve, before package/cache/transport materialization.
    disk = require_space(repo,2*ZIP_BYTES+UNPACKED_BYTES+RESERVE)
    before = source_binding(repo,source)
    evidence = state/'evidence'; evidence.mkdir(parents=True)
    write(evidence/'disk-before.json',disk)
    write(evidence/'source-before.json',{'source_commit':source,'files_sha256':before})
    write(evidence/'consumer.json',{'source_commit':source,'targets':list(TARGETS),'excluded_new_audit':AUDIT,
          'producer':{k:os.environ.get(k) for k in ('GITHUB_REPOSITORY','GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT',
          'GITHUB_SHA','GITHUB_WORKFLOW_SHA','GITHUB_EVENT_NAME')},'mathematical_acceptance':False})
    ci = load_common(repo)
    result = {'source_commit':source,'status':'started','lake_exit_code':None,
              'fresh_owned_compilation':False,'mathematical_acceptance':False}
    env = os.environ.copy(); env['JAIN_LEAN_CACHE']=str(state/'cache')
    try:
        api = lambda path:json.loads(subprocess.check_output(['gh','api',f'repos/{REPOSITORY}/{path}'],text=True))
        run = api(f'actions/runs/{RUN}/attempts/{ATTEMPT}')
        artifact = api(f'actions/artifacts/{ARTIFACT}')
        job = api(f'actions/jobs/{JOB}')
        controller = api(f'contents/{PROVIDER_WORKFLOW}?ref={CONTROLLER}')
        raw_controller = base64.b64decode(controller['content'])
        validate_provider(run,artifact,job,raw_controller)
        for name,value in [('provider-run.json',run),('provider-artifact.json',artifact),('provider-job.json',job),
                           ('provider-controller-api.json',controller)]:
            write(evidence/name,value)
        (evidence/'provider-controller.yml').write_bytes(raw_controller)
        identity = ci.identity(repo)
        write(evidence/'identity.json',identity)
        require(identity['configuration']==CONFIG_SHA and identity['compiler_sha256']==COMPILER_SHA,
                'Current official compiler/configuration differs')
        env.update(LAKE_CACHE_DIR=str(state/'cache'/ci.abi_key(identity)),
                   LAKE_ARTIFACT_CACHE='true',LAKE_RESTORE_ARTIFACTS='true')
        require(ci.run_logged(['lake','--keep-toolchain','env','true'],repo,env,evidence/'package-setup.log')==0,
                'Locked package/configuration setup failed')
        package_before = packages(repo);write(evidence/'packages-before.json',package_before)
        require(source_binding(repo,source)==before, 'Source changed during package setup')
        write(evidence/'disk-before-download.json',require_space(repo,2*ZIP_BYTES+UNPACKED_BYTES+RESERVE))
        transport = state/'transport'; transport.mkdir()
        archive = transport/'provider.zip'; download(archive)
        write(evidence/'transport.json',{'artifact':ARTIFACT,'zip_bytes':ZIP_BYTES,'zip_sha256':ZIP_SHA,
              'inner_archive_sha256':INNER_SHA,'artifact_url':f'https://github.com/{REPOSITORY}/actions/runs/{RUN}/artifacts/{ARTIFACT}'})
        inner = transport/'checkpoint.tar.gz'
        with zipfile.ZipFile(archive) as z:
            validate_zip(z.infolist())
            require(z.read('checkpoint.sha256').decode().split()==[INNER_SHA,'checkpoint.tar.gz'], 'Wrong inner checksum')
            require_space(repo,INNER_BYTES+UNPACKED_BYTES+RESERVE)
            with z.open('checkpoint.tar.gz') as src, inner.open('xb') as dst:
                shutil.copyfileobj(src,dst)
        require(inner.stat().st_size==INNER_BYTES and digest(inner)==INNER_SHA, 'Inner archive checksum mismatch')
        with tarfile.open(inner,'r|gz') as tar:
            first = tar.next()
            require(first is not None and first.name=='checkpoint.json' and first.isfile()
                    and first.size<=64*1024**2, 'Invalid first checkpoint marker')
            raw = tar.extractfile(first).read()
        validate_marker(raw,identity)
        (evidence/'original-checkpoint.json').write_bytes(raw)
        archive.unlink()  # Original verified ZIP remains retained on the Mac; no second uploaded copy.
        write(evidence/'disk-before-restore.json',require_space(repo,UNPACKED_BYTES+RESERVE))
        command = [sys.executable,str(repo/'tools/lean/ci.py'),'--repo',str(repo),'--state',str(state),
                   'restore',str(inner),'--sha256',INNER_SHA]
        write(evidence/'restore-command.json',{'argv':command})
        require(ci.run_logged(command,repo,env,evidence/'restore.log')==0, 'Unchanged common restore rejected checkpoint')
        inner.unlink()
        require(ci.identity(repo)==identity and source_binding(repo,source)==before, 'Inputs changed during restore')
        # Same official sysroot view used by common CI, with a stricter query-only
        # executable. Every ordinary compiler invocation is refused before exec.
        prefix = Path(ci.output(['lean','--print-prefix'],repo)); overlay=state/'query-only-toolchain'
        (overlay/'bin').mkdir(parents=True)
        for p in prefix.iterdir():
            if p.name!='bin':
                (overlay/p.name).symlink_to(p,target_is_directory=p.is_dir())
        for p in (prefix/'bin').iterdir():
            if p.name!='lean':
                (overlay/'bin'/p.name).symlink_to(p)
        guard = overlay/'bin/lean'
        guard.write_text('#!/bin/sh\nexec '+shlex.quote(sys.executable)+' '+shlex.quote(str(repo/HELPER))+' _compiler_guard "$@"\n')
        guard.chmod(0o755)
        env.update(LEAN=str(guard),LEAN_SYSROOT=str(overlay),LAKE_OVERRIDE_LEAN='true',
                   LAKE_ARTIFACT_CACHE='true',LAKE_RESTORE_ARTIFACTS='true',
                   LAKE_CACHE_DIR=str(state/'cache'/ci.abi_key(identity)),
                   JAIN_PROBE_GUARD_LOG=str(evidence/'compiler-guard.jsonl'),JAIN_PROBE_REAL_LEAN=str(prefix/'bin/lean'))
        env['PATH']=str(overlay/'bin')+os.pathsep+env['PATH']
        command = ['lake','--no-ansi','--wfail','--rehash','--no-build','--verbose','build',*('+'+m+':olean' for m in TARGETS)]
        write(evidence/'probe-command.json',{'argv':command,'cwd':str(repo),'compiler_guard_sha256':digest(guard),
              'cache_abi':ci.abi_key(identity),'no_build':True,'audit_excluded':AUDIT,'whole_native_candidate':True})
        code = ci.run_logged(command,repo,env,evidence/'lake-no-build.log')
        guard_rows = [json.loads(x) for x in (evidence/'compiler-guard.jsonl').read_text().splitlines()] if (evidence/'compiler-guard.jsonl').exists() else []
        blocked = sum(row['blocked'] for row in guard_rows)
        result.update(status=classification(code,blocked),lake_exit_code=code,blocked_compiler_invocations=blocked)
        require(packages(repo)==package_before and ci.identity(repo)==identity, 'Compiler/package inputs changed')
        return 97 if blocked else code
    except BaseException as error:
        result.update(status='interrupted' if isinstance(error,(KeyboardInterrupt,SystemExit)) else 'probe-failed',
                      exception=type(error).__name__+': '+str(error))
        raise
    finally:
        try:
            after=source_binding(repo,source);write(evidence/'source-after.json',{'source_commit':source,'files_sha256':after})
            result['source_inputs_unchanged']=after==before
            require(after==before,'Tracked inputs changed during probe')
        except BaseException as error:
            result.update(status='inputs-invalidated',source_inputs_unchanged=False,
                          postcheck_exception=type(error).__name__+': '+str(error))
            raise
        finally:
            write(evidence/'result.json',result)


def package(repo, source, output):
    before=source_binding(repo,source); state=repo/STATE; evidence=state/'evidence'
    require(not output.exists() and not output.is_relative_to(state) and output!=repo,'Unsafe/existing evidence output')
    files={}
    for name in (*CONTROLS,*CONFIG_SHA,*(m.replace('.','/')+'.lean' for m in (*TARGETS,AUDIT))):
        files['source/'+name]=repo/name
    if evidence.exists():
        require(evidence.is_dir() and not evidence.is_symlink(),'Linked evidence directory')
        for p in evidence.rglob('*'):
            require(not p.is_symlink(),'Linked evidence payload')
            if p.is_file():
                require(p.suffix in ('.json','.jsonl','.log','.txt','.yml'),'Non-metadata probe payload')
                files['probe/'+p.relative_to(evidence).as_posix()]=p
    require(sum(p.stat().st_size for p in files.values())<=192*1024**2,'Probe evidence exceeds192MiB raw bound')
    inventory={k:{'bytes':p.stat().st_size,'sha256':digest(p)} for k,p in sorted(files.items())}
    result=json.loads((evidence/'result.json').read_text()) if (evidence/'result.json').exists() else {'status':'probe-not-started','lake_exit_code':None}
    require(result.get('source_commit',source)==source,'Result belongs to another consumer source')
    manifest={'schema':'given-boundary-cache-only-probe-20261209/v1','source_commit':source,'result':result,
              'targets':list(TARGETS),'excluded_new_audit':AUDIT,'provider_source':PROOF,'provider_controller':CONTROLLER,
              'provider_run':RUN,'provider_attempt':ATTEMPT,'provider_artifact':ARTIFACT,'zip_sha256':ZIP_SHA,
              'inner_archive_sha256':INNER_SHA,'marker_sha256':MARKER_SHA,'files':inventory,
              'borrowed_outputs_or_archives_included':False,'fresh_owned_compilation':False,'mathematical_acceptance':False}
    output.mkdir(parents=True)
    write(output/'manifest.json',manifest)
    archive=output/'evidence.tar.gz'
    with tarfile.open(archive,'w:gz',compresslevel=6) as tar:
        tar.add(output/'manifest.json',arcname='manifest.json',recursive=False)
        for name,path in sorted(files.items()):
            tar.add(path,arcname=name,recursive=False)
            require(digest(path)==inventory[name]['sha256'],'Evidence changed while packaging')
    require(archive.stat().st_size<=64*1024**2,'Probe evidence exceeds64MiB transfer bound')
    require(source_binding(repo,source)==before,'Source moved during packaging')
    (output/'evidence.sha256').write_text(digest(archive)+'  evidence.tar.gz\n')


def main():
    if len(sys.argv)>1 and sys.argv[1]=='_compiler_guard':
        return compiler_guard(sys.argv[2:])
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',required=True)
    parser.add_argument('operation',choices=('probe','package'))
    parser.add_argument('--output',type=Path)
    args=parser.parse_args();repo=HERE.parent.parent
    if args.operation=='probe':
        try:
            return probe(repo,args.source)
        except BaseException as error:
            # Even a preflight disk/platform rejection has a small honest record;
            # never replace an existing state's receipts. No cache is created here.
            if not (repo/STATE).exists():
                write(repo/STATE/'evidence/result.json',{'source_commit':args.source,
                      'status':'preflight-failed','lake_exit_code':None,
                      'exception':type(error).__name__+': '+str(error),
                      'fresh_owned_compilation':False,'mathematical_acceptance':False})
            raise
    require(args.output is not None,'Package output required')
    package(repo,args.source,args.output.resolve())
    return 0


if __name__=='__main__':
    signal.signal(signal.SIGTERM,lambda signum,_frame:(_ for _ in ()).throw(SystemExit(128+signum)))
    try:
        sys.exit(main())
    except (ValueError,OSError,KeyError,subprocess.CalledProcessError,tarfile.TarError,zipfile.BadZipFile) as error:
        print('given-boundary-cache-probe: '+str(error),file=sys.stderr)
        sys.exit(1)
