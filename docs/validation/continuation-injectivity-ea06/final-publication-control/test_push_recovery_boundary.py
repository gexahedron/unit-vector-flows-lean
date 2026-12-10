import ast, hashlib, json, os, pathlib, runpy, subprocess, tempfile
p=pathlib.Path('/tmp/ea06-publisher-repair/continuation_injectivity_ea06_publish_reviewed.py')
s=p.read_text(); ast.parse(s); ns=runpy.run_path(str(p))
block=s[s.index('    # Preserve the complete'):s.index('    result = {"schema"')]
exec('def exercise(repo, head, commit, result_path, staged, manifest):\n'+block,ns)
def run(repo,*args):
 return subprocess.check_output(['git','-C',str(repo),*args],stderr=subprocess.PIPE).decode().strip()
with tempfile.TemporaryDirectory(prefix='ea06-publish-test-') as tmp:
 root=pathlib.Path(tmp); repo=root/'repo'; repo.mkdir(); run(repo,'init','-q')
 run(repo,'config','user.name','Local test'); run(repo,'config','user.email','local-test@example.invalid')
 (repo/'seed').write_text('base\n'); run(repo,'add','seed'); run(repo,'commit','-qm','base');base=run(repo,'rev-parse','HEAD')
 (repo/'evidence').write_text('complete checked candidate fixture\n');run(repo,'add','evidence');run(repo,'commit','-qm','candidate');candidate=run(repo,'rev-parse','HEAD')
 remote=root/'remote.git';subprocess.check_call(['git','init','--bare','-q',str(remote)]);run(repo,'remote','add','origin',str(remote))
 hook=remote/'hooks/pre-receive';hook.write_text('#!/bin/sh\nprintf "%s\\n" "test rejection https://test:synthetic@github.com/repo Authorization: Bearer ghp_SYNTHETIC123" >&2\nexit 1\n');hook.chmod(0o755)
 ns['remote_head']=lambda repo,expected:None
 os.environ['GITHUB_RUN_ID']='offline-fixture';os.environ['GITHUB_RUN_ATTEMPT']='1'
 result=root/'ea06-publication-result.json'
 try:ns['exercise'](repo,base,candidate,result,{'evidence'},{'fixture':True})
 except RuntimeError as e:assert str(e)=='Ordinary branch push failed; sanitized cause and candidate preserved'
 else:raise AssertionError('push rejection was swallowed')
 failure=json.loads(result.read_text());assert failure['result']=='ordinary_push_failed' and failure['returncode']!=0
 diagnostic=failure['stdout']['text']+failure['stderr']['text'];assert 'synthetic@' not in diagnostic and 'ghp_SYNTHETIC123' not in diagnostic and '[redacted]' in diagnostic
 bundle=root/'ea06-publication-candidate.bundle';recovery=json.loads((root/'ea06-publication-candidate.json').read_text());assert recovery['commit']==candidate and recovery['expected_parent']==base and recovery['bundle_sha256']==hashlib.sha256(bundle.read_bytes()).hexdigest()
 consumer=root/'consumer';consumer.mkdir();run(consumer,'init','-q');run(consumer,'fetch',str(repo),base);run(consumer,'fetch',str(bundle),'HEAD')
 assert run(consumer,'rev-parse','FETCH_HEAD^{tree}')==recovery['tree'];assert run(consumer,'show','FETCH_HEAD:evidence')=='complete checked candidate fixture'
 receipt={'schema':'ea06-publication-recovery-boundary-checks/v1','result':'passed','publisher_sha256':hashlib.sha256(s.encode()).hexdigest(),'checks':['python_ast_parse','actual_rejected_ordinary_push_stays_failure','credential_patterns_redacted','candidate_bundle_restores_exact_tree_and_bytes'],'proof_or_lean_tests_run':False}
 pathlib.Path('/tmp/ea06-publisher-repair/boundary-checks.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))

