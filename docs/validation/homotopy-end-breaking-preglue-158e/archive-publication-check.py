import json, hashlib, io, zipfile, gzip
from pathlib import Path
p=Path('/home/agent/homotopy-evidence-resume-158e49')
state=json.loads((p/'archive-state.json').read_text())
prefix='docs/validation/homotopy-end-breaking-preglue-158e/hosted-48511475276/'
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
assert state['commit']=='037a8d8fc850cb75b4883e8941ef1af5aacc4c79'
assert state['parents']==['7d3a35e95d121c0426b9aa7089f1ccbb96e9ddbf']
files={x['path'][len(prefix):]:x for x in state['files']}
assert len(files)==18 and all(x['path'].startswith(prefix) and x['status']=='added' for x in state['files'])
raw=(p/'receiver-artifact.zip').read_bytes()
assert len(raw)==9602996 and sha(raw)=='8b86b5fcfc6b1574c5362f44e20b41289dba8c5e89d97dd67c581b34e543b9f9'
assert blob(raw)==files['receiver-artifact.zip']['git_blob']=='5417a52d9a804f4c87ab03fbf46769fb6b66c770'
receipt_raw=state['receipt_text'].encode()
receipt=json.loads(receipt_raw)
assert blob(receipt_raw)==files['archive-receipt.json']['git_blob']=='c43da2d2bf09e613c077be9ff36539cb2a39c52a'
assert sha(receipt_raw)=='1c7fe136c71459471f741d2ffdc5a31cfbecfe3eb5779025916b64b44fb7879e'
assert receipt['archive_run_id']==48531315755 and receipt['archive_run_attempt']==1
assert receipt['activation_commit']==state['parents'][0]
assert receipt['status']=='authenticated-original-evidence-preserved'
assert set(receipt['files'])==set(files)-{'archive-receipt.json'}
observed={}
with zipfile.ZipFile(io.BytesIO(raw)) as z:
 assert len(z.infolist())==15 and len(set(z.namelist()))==15
 original=z.read('original-artifact.zip')
 assert len(original)==9273610 and sha(original)=='848f0727405cac7cb1309d5f0a298968c45b83060e1dd8033a11bcfa52e054f1'
 for name in z.namelist():
  if name!='original-artifact.zip':observed[name]=z.read(name)
 with zipfile.ZipFile(io.BytesIO(original)) as q:
  assert set(q.namelist())=={'evidence.tar.gz','evidence.sha256','manifest.json'}
  assert sha(q.read('evidence.tar.gz'))=='3d53f6721b60d17eff0e73b1f5c427c96b1774f90f48629a4278b109f69f013a'
  assert sha(q.read('manifest.json'))=='e0568d34bcd5b62dcf6d59b7e4230563cdfbd42c09685f139cd55048d3bbed52'
observed['receiver-artifact.zip']=raw
observed['archive-receiver-artifact.json']=state['provider_artifact_text'].encode()
observed['archive-receiver-run.json']=state['provider_run_text'].encode()
assert set(observed)==set(receipt['files'])
for name,b in observed.items():
 assert {'bytes':len(b),'sha256':sha(b)}==receipt['files'][name]
 assert blob(b)==files[name]['git_blob']
run=json.loads(state['provider_run_text']); artifact=json.loads(state['provider_artifact_text'])
assert run['id']==48514895467 and run['run_attempt']==1 and run['status']=='completed' and run['conclusion']=='success'
assert run['head_sha']=='cda7a7237376afe0c9ca91a9e97f84cacd612b05'
assert artifact['id']==16390016158 and artifact['size_in_bytes']==len(raw) and artifact['digest']=='sha256:'+sha(raw)
assert artifact['workflow_run']['head_sha']==run['head_sha'] and artifact['workflow_run']['id']==run['id']
assert state['archive_run']['id']==48531315755 and state['archive_run']['conclusion']=='success'
assert state['archive_job']['id']==149099160163 and state['archive_job']['conclusion']=='success'
assert all(s['conclusion']=='success' for s in state['archive_job']['steps'])
closure=json.loads((p/'import-closure-844de0b8.json').read_text())
metadata=json.loads((p/'closure-artifact-metadata.json').read_text())
assert closure['project_modules']==3036 and len(closure['files'])==3036
assert closure['missing_project_sources']==closure['changed_project_sources']==[]
assert all(x['sha256']==x['expected_sha256'] for x in closure['files'].values())
report={
 'schema':'homotopy-end-preglue-post-stall-evidence-review-158e49/v1','result':'pass',
 'current_main':'844de0b8beaa113bbe1dacbf871737da4f50b42b',
 'accepted_proof_reference':'03e2ca015909fe867d0acea53cc67f34e4ad63a7',
 'archive_publication':{'commit':state['commit'],'tree':state['tree'],'parents':state['parents'],
  'run':state['archive_run'],'job_id':149099160163,'publication_artifact':state['archive_publication_artifact'],
  'paths':state['files'],'complete_committed_zip_bytes':len(raw),'complete_committed_zip_sha256':sha(raw),
  'complete_committed_zip_git_blob':blob(raw),'embedded_original_zip_bytes':len(original),
  'embedded_original_zip_sha256':sha(original),'original_text_members_verified':14,
  'all_eighteen_published_git_blobs_verified':True,'receipt_sha256':sha(receipt_raw),
  'report_sha256':sha(observed['report.json'])},
 'unchanged_source_closure':metadata,
 'configuration_pins':closure['configuration_pins'],
 'source_check_method':{'path':'source-import-closure-check.py','sha256':closure['source_check_method_sha256'],
  'project_resolution':'All tracked repository module paths considered; the reached project modules all have JainFirst prefix.',
  'method':'Header import graph traversal including public/private/meta import and import all, with nested comments and strings removed; every reached project source checked against authenticated original inventory.'},
 'independent_header_completeness':closure['independent_header_completeness'],
 'six_changed_existing_sources_outside_closure':[
  'JainFirst/Pairwise/NativeRelativeContinuationSectionMovingAttachment.lean',
  'JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean',
  'JainFirst/Unconditional/ContinuationLevelClass/InteriorActualForestSphericalLeaf.lean',
  'JainFirst/Unconditional/ContinuationLevelClass/InteriorFixedSphericalLeaf.lean',
  'JainFirst/Unconditional/ContinuationLevelClass/InteriorLeafActualSurgery.lean',
  'JainFirst/Unconditional/ContinuationLevelClass/InteriorLeafHomotopy.lean'],
 'new_lean_build_required':False,
 'reason':'Every actual project input of all three accepted roots is source-identical; external dependency and compiler/toolchain/configuration pins and common controllers are unchanged. Other source additions/changes are outside this import closure.',
 'acceptance_boundary':'Original fresh Generic/Main/Audit compiler checks and complete actual contract/origin/axiom review remain applicable. This review rechecks archival bytes and source-preserving integration; it does not assert a new Lean build or independent inherited-binary replay.'}
assert not set(report['six_changed_existing_sources_outside_closure']) & set(closure['files'])
b=(json.dumps(report,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode();(p/'post-stall-evidence-review.json').write_bytes(b)
print(json.dumps({'result':'pass','report_bytes':len(b),'report_sha256':sha(b),'report_git_blob':blob(b),'archive_paths':18,'closure_modules':3036,'external_leaves':1084}))

