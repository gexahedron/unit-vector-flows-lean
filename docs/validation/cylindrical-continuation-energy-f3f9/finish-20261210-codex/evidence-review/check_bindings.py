#!/usr/bin/env python3
"""Independent read-only binding join for the original PR229 energy packet."""
import collections
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess

REPO = Path('/Users/n.ulyanov/.codex/worktrees/finish-cylindrical-energy-20261210/unit-vector-flows-lean')
OUT = Path('/private/tmp/jain-energy229-finish/evidence-review')
BASE = REPO / 'docs/validation/cylindrical-continuation-energy-f3f9'
RUN = BASE / 'run-48502473923'
SOURCE = 'a28a9a0d9208e82a3b438a48ca3500458aa3a452'
PRODUCER = {'run_id':48502473923,'run_attempt':1,'job_id':148999926128,'artifact_id':16383541792}

def sha(b): return hashlib.sha256(b).hexdigest()
def identity(p):
    b=p.read_bytes()
    return {'bytes':len(b),'sha256':sha(b)}
def pairs(xs):
    d={}
    for k,v in xs:
        assert k not in d, ('duplicate JSON key',k)
        d[k]=v
    return d
def read(p): return json.loads(p.read_bytes(),object_pairs_hook=pairs)
def git(*args): return subprocess.check_output(['git',*args],cwd=REPO)
def check_bindings(d):
    for rel,expected in d.items(): assert identity(REPO/rel)==expected,rel
def name(n):
    if n==['anonymous']: return ''
    assert len(n)==3 and n[0] in ('str','num')
    return '.'.join(x for x in (name(n[1]),n[2]) if x)

head=git('rev-parse','HEAD').decode().strip()
accept=read(BASE/'actual-full-contract-acceptance-a28.json')
public=read(BASE/'actual-exported-contract-review-a28.json')
private=read(RUN/'generated-definition-review.json')
report=read(OUT/'verification-report.json')
index=read(OUT/'audit-review/audit-review-index.json')
assert accept['source_commit']==public['source_commit']==private['source_commit']==SOURCE
assert accept['producer']==public['producer']==private['producer']==PRODUCER
assert accept['evidence_bindings']==public['evidence_bindings']==private['evidence_bindings']
check_bindings(accept['reviews'])
check_bindings(accept['evidence_bindings'])
assert (OUT/'verification-report.json').read_bytes()==(RUN/'verification-report.json').read_bytes()
for p in (OUT/'audit-review').iterdir():
    assert p.read_bytes()==(RUN/'audit-review'/p.name).read_bytes(),p.name

raw=(OUT/'original-extracted/run/logs/JainFirst.Unconditional.CylindricalContinuationEnergy.Audit.log').read_bytes()
nodes={}; actual={k:{} for k in ('axioms','types','definition_bodies','origins')}; payload={}; offset=0
for line_no,line in enumerate(raw.splitlines(keepends=True),1):
    assert line.endswith(b'\n')
    marker,b=line.split(b' ',1)
    marker=marker.decode().removeprefix('CYLINDRICAL_CONTINUATION_ENERGY_')
    r=json.loads(b,object_pairs_hook=pairs)
    loc={'line':line_no,'byte_offset':offset,'bytes':len(line),'sha256':sha(line)}
    offset+=len(line)
    if marker=='EXPR_NODE':
        assert r['id']==len(nodes)
        nodes[r['id']]=r
        continue
    if marker=='TOTAL': continue
    k={'AXIOMS':'axioms','PUBLIC':'types','PRIVATE_TYPE':'types','DEFINITION':'definition_bodies','ORIGIN':'origins'}[marker]
    key=r['module'] if k=='origins' else r['name']
    assert key not in actual[k]
    actual[k][key]=r
    payload[(k,key)]=b
    metadata=dict(r)
    field='type' if k=='types' else 'body' if k=='definition_bodies' else None
    if field:
        v=metadata.pop(field).encode()
        metadata[field+'_bytes']=len(v)
        metadata[field+'_sha256']=sha(v)
    independent={'marker':marker,'original_stdout':loc,'json_payload_sha256':sha(b),'metadata':metadata}
    assert index['records'][k][key]==independent,(k,key)
for k in actual: assert set(actual[k])==set(index['records'][k])
assert len(nodes)==45842
assert len(actual['types'])==len(actual['axioms'])==244
assert len(actual['definition_bodies'])==213
assert set(actual['types'])==set(actual['axioms'])
assert set(actual['definition_bodies'])=={n for n,r in actual['axioms'].items() if r['kind']=='definition'}
assert set(accept['required_public_heads'])=={n for n,r in actual['axioms'].items() if r['required_public']}
assert len(accept['required_public_heads'])==17
assert all(not r['unsafe'] and not r['partial'] for r in actual['axioms'].values())
assert {a for r in actual['axioms'].values() for a in r['axioms']}=={'Classical.choice','Quot.sound','propext'}

pn=[r['name'] for r in public['records']]; qn=[r['name'] for r in private['records']]
assert len(pn)==len(set(pn))==35
assert len(qn)==len(set(qn))==209
assert not set(pn)&set(qn)
assert set(pn)|set(qn)==set(actual['types'])
assert set(pn)=={n for n,r in actual['types'].items() if r['exported']}
assert set(qn)=={n for n,r in actual['types'].items() if r['private']}
for row in public['records']:
    n=row['name']
    assert row['module']==actual['types'][n]['module']
    assert row['kind']==actual['types'][n]['kind']
    assert row['required_public']==actual['types'][n]['required_public']
    assert row['type_record']==index['records']['types'][n]
    assert row['recursive_axiom_record']==index['records']['axioms'][n]
    if row['kind']=='definition':
        assert row['definition_body_record']==index['records']['definition_bodies'][n]
        assert row['definition_body']==actual['definition_bodies'][n]['body']
    else: assert 'definition_body_record' not in row

children={'app':('fn','arg'),'lam':('type','body'),'forallE':('type','body'),'letE':('type','value','body'),'mdata':('expr',),'proj':('expr',)}
role_counts=collections.Counter(); notations=set()
for row in private['records']:
    n=row['name']; t=actual['types'][n]; b=actual['definition_bodies'][n]; a=actual['axioms'][n]
    assert row['module']==t['module']==b['module']==a['module']
    for k,field,label in [('types','type','type'),('definition_bodies','body','body')]:
        r=actual[k][n]; idx=index['records'][k][n]
        assert row[label+'_root']==r[field+'_expr']['root']
        assert row[label+'_payload_sha256']==idx['json_payload_sha256']
        assert row[label+'_utf8_sha256']==sha(r[field].encode())
        assert row[label+'_original_stdout']==idx['original_stdout']
    assert row['axiom_payload_sha256']==index['records']['axioms'][n]['json_payload_sha256']
    assert row['axiom_original_stdout']==index['records']['axioms'][n]['original_stdout']
    assert row['recursive_axioms']==a['axioms']==[]
    assert row['unsafe']==a['unsafe']==False and row['partial']==a['partial']==False
    root=nodes[row['type_root']]
    assert root['ctor']=='const' and name(root['name'])==row['role']
    assert row['role'] in ('Lean.Macro','Lean.ParserDescr','Lean.PrettyPrinter.Unexpander')
    role_counts[row['role']]+=1
    reachable=set(); todo=[row['body_root']]
    while todo:
        i=todo.pop()
        if i in reachable: continue
        reachable.add(i); node=nodes[i]
        todo.extend(node[k] for k in children.get(node['ctor'],()))
    assert len(reachable)==row['body_reachable_nodes'],n
    assert sorted({name(nodes[i]['name']) for i in reachable if nodes[i]['ctor']=='const'})==row['called_constants'],n
    notation=row['source_notation']; src=private['source_inputs'][row['module']]
    text=(REPO/src['path']).read_text()
    assert identity(REPO/src['path'])=={k:src[k] for k in ('bytes','sha256')}
    rhs=notation['rhs']; assert sha(rhs.encode())==notation['rhs_utf8_sha256']
    lines=text.splitlines(keepends=True); start=sum(len(l) for l in lines[:notation['line']-1])
    assert re.match(r'local notation "'+re.escape(notation['symbol'])+r'"\s*=>',text[start:])
    assert text.index(rhs,start)<text.index('=>',start)+10
    notations.add((row['module'],notation['symbol'],notation['line']))
assert role_counts=={'Lean.Macro':73,'Lean.ParserDescr':73,'Lean.PrettyPrinter.Unexpander':63}
assert len(notations)==73
assert len([r for r in public['records'] if r['kind']=='definition'])==4
for d in (public,private):
    assert d['uncompressed_audit']=={'bytes':len(raw),'sha256':sha(raw)}
for key,filename in [('audit','audit.log.gz'),('types','complete-types.jsonl.gz'),('definition_bodies','complete-definition-bodies.jsonl.gz')]:
    data=gzip.decompress((RUN/'audit-review'/filename).read_bytes())
    assert {'bytes':len(data),'sha256':sha(data)}==accept['uncompressed_views'][key]
for k,n in [('types','complete-types.jsonl.gz'),('definition_bodies','complete-definition-bodies.jsonl.gz')]:
    data=gzip.decompress((RUN/'audit-review'/n).read_bytes())
    assert {json.loads(line)['name'] for line in data.splitlines()}==set(actual[k])

for d,key in [(public,'implementation_sources'),(private,'source_inputs')]:
    for path,row in d[key].items():
        rel=row.get('path',path)
        assert identity(REPO/rel)=={k:row[k] for k in ('bytes','sha256')}
        assert (REPO/rel).read_bytes()==git('show',SOURCE+':'+rel)
auth=read(RUN/'original-authentication.json')
assert {k:auth[k] for k in PRODUCER}==PRODUCER and auth['source']==SOURCE
for n,digest in auth['provider_metadata_sha256'].items(): assert identity(RUN/n)['sha256']==digest
preserved={k:read(RUN/('provider-'+k+'.json')) for k in ('run','jobs','artifacts')}
live={k:read(OUT/('live-provider-'+k+'.json')) for k in preserved}
for k in ('id','head_branch','head_sha','path','status','conclusion','run_attempt','event','workflow_id','head_commit','head_repository','repository'):
    assert preserved['run'][k]==live['run'][k],k
assert preserved['jobs']==live['jobs'] and preserved['artifacts']==live['artifacts']
run=live['run']; job,=live['jobs']['jobs']; artifact,=live['artifacts']['artifacts']
assert run['id']==job['run_id']==artifact['workflow_run']['id']==PRODUCER['run_id']
assert run['run_attempt']==job['run_attempt']==1
assert job['id']==PRODUCER['job_id'] and artifact['id']==PRODUCER['artifact_id']
assert run['head_sha']==job['head_sha']==artifact['workflow_run']['head_sha']==SOURCE
assert run['status']==job['status']=='completed' and run['conclusion']==job['conclusion']=='success'
assert run['path']=='.github/workflows/cylindrical-continuation-energy-f3f9.yml'
assert run['repository']['full_name']==run['head_repository']['full_name']=='gexahedron/unit-vector-flows-lean'
zip_identity=identity(RUN/'original.zip')
assert zip_identity=={'bytes':artifact['size_in_bytes'],'sha256':artifact['digest'].removeprefix('sha256:')}
assert zip_identity=={'bytes':auth['outer_zip_bytes'],'sha256':auth['outer_zip_sha256']}
assert auth['zip_members']==84 and auth['uncompressed_bytes']==52286394

source_diffs=git('diff','--name-only',SOURCE,head,'--','*.lean','tools/lean/ci.py','tools/lean/local_ci.py','tools/lean/lean_gate.py','lean-toolchain','lakefile.toml','lake-manifest.json').decode().splitlines()
assert source_diffs==[],source_diffs
owned_current_diffs=[]
for path,expected in report['source_control_sha256'].items():
    assert identity(REPO/path)['sha256']==expected,path
    assert (REPO/path).read_bytes()==git('show',SOURCE+':'+path),path
parent_working_tree_status_entries=len(git('status','--porcelain','-z').split(b'\0'))-1
result={
    'status':'passed-original-evidence-and-complete-binding-join',
    'source_commit':SOURCE,'observed_checkout_commit':head,'producer':PRODUCER,
    'original_zip':zip_identity,'acceptance_reference_occurrences_checked':sum(len(accept[k]) for k in ('reviews','evidence_bindings')),
    'acceptance_unique_bound_paths_checked':len(set(accept['reviews'])|set(accept['evidence_bindings'])),
    'replayed_verification_report':identity(OUT/'verification-report.json'),
    'reextracted_audit_index':identity(OUT/'audit-review/audit-review-index.json'),
    'all_reextracted_views_byte_equal_to_preserved':True,
    'raw_record_locations_independently_recomputed':True,
    'disjoint_complete_type_review_join':{'public':35,'private':209,'total':244},
    'disjoint_complete_definition_body_join':{'public':4,'private':209,'total':213},
    'private_actual_type_roles':dict(role_counts),'source_local_notations_rebound':len(notations),
    'private_body_reachability_and_constant_footprints_recomputed':209,
    'required_public_heads':17,'recursive_axiom_records':244,
    'tracked_Lean_source_and_common_controller_differences_between_proof_and_observed_commit':source_diffs,
    'owned_source_and_controller_files_rehashed_at_join':len(report['source_control_sha256']),
    'parent_integration_in_progress_working_tree_status_entries':parent_working_tree_status_entries,
    'live_provider_authentication':'Exact run/attempt/job/artifact IDs, source, workflow, completed-success, ZIP digest and size confirmed with GitHub connector. Preserved jobs/artifacts exactly equal fresh data; stable run fields equal, while mutable pull-request metadata is excluded.',
    'limitations':['Only 48 owned binary facets are present and locally rehashed. Compiler and nonowned binaries are recorded provenance under pinned CI, not locally available binary hashes.','This audit authenticates compiler/audit evidence and prior review coverage; it does not independently replace the mathematical original-contract review.','Scope is exact proof commit and the observed source-identical checkout; later integration must retain source/controller/input compatibility.'],
    'worktree_mutations_performed_by_this_review':False,'lean_compilation_performed':False,'blockers':[]}
assert git('rev-parse','HEAD').decode().strip()==head
with (OUT/'binding-join.json').open('x') as f: json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps(result,indent=2,sort_keys=True))
