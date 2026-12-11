#!/usr/bin/env python3
"""Small transport/parser checks only; never substitutes for a real proof packet."""
import argparse, copy, gzip, hashlib, importlib.util, io, json, tempfile
from pathlib import Path

p=argparse.ArgumentParser()
p.add_argument('--verifier',type=Path,required=True)
p.add_argument('--report',type=Path,required=True)
a=p.parse_args()
spec=importlib.util.spec_from_file_location('ea06_stream_fixture',a.verifier)
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
checks=[]
def passed(name): checks.append(name)
def reject(name, f, contains):
    try: f()
    except ValueError as e:
        assert contains in str(e),(name,str(e));passed(name)
    else: raise AssertionError('Invalid synthetic input accepted: '+name)

with tempfile.TemporaryDirectory(prefix='ea06-stream-fixture-') as tmp:
    root=Path(tmp)
    f=m.PacketMembers(root/'good')
    raw=('A synthetic λ type, not proof evidence.\n'*500).encode()
    f.add('tiny.txt',len(raw),io.BytesIO(raw))
    assert f.inventory('tiny.txt')=={'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest()}
    assert f['tiny.txt']==raw and set(f)=={'tiny.txt'}
    assert gzip.decompress((f.root/f.records['tiny.txt']['gzip_path']).read_bytes())==raw
    passed('lossless-stream-hash-size-mapping-roundtrip')
    truncated=m.PacketMembers(root/'truncated')
    overlong=m.PacketMembers(root/'overlong')
    reject('truncated-member-rejected',
           lambda:truncated.add('truncated',5,io.BytesIO(b'abc')),'Truncated')
    reject('overlong-member-rejected',
           lambda:overlong.add('overlong',2,io.BytesIO(b'abc')),'length differs')
    old=m.MAX_MATERIALIZED_MEMBER_BYTES;m.MAX_MATERIALIZED_MEMBER_BYTES=1
    reject('large-member-materialization-is-fail-closed',lambda:f['tiny.txt'],'dedicated streaming')
    m.MAX_MATERIALIZED_MEMBER_BYTES=old
    (f.root/f.records['tiny.txt']['gzip_path']).write_bytes(gzip.compress(raw+b'x'))
    reject('changed-local-member-rejected',lambda:f['tiny.txt'],'spool changed')
    module=m.PREFIX+'Alignment'
    row={'name':module+'.syntheticHead','module':module,'kind':'definition',
         'public':True,'private':False,'required_public':True,'unsafe':False,'partial':False,
         'axioms':['propext','Classical.choice','Quot.sound'],
         'full_type':'Synthetic ∀ (x : Nat), Nat','required_type':'Synthetic ∀ (x : Nat), Nat',
         'definition_body':'fun x => x'}
    heads={row['name']:{'module':module,'kind':'definition'}}
    def audit_case(label, record, expected=None):
        files=m.PacketMembers(root/label)
        raw_json=(json.dumps(record,ensure_ascii=False)+'\n').encode()
        log=b'header\nCONTINUATION_INJECTIVITY_AXIOMS '+raw_json
        log+=b'CONTINUATION_INJECTIVITY_ORIGIN {"module":"synthetic"}\n'
        log+=b'CONTINUATION_INJECTIVITY_SUMMARY {"origins":1}\n'
        files.add('audit.log',len(log),io.BytesIO(log))
        if expected is not None:
            reject(label,lambda:m.stream_audit(files,'audit.log',heads),expected);return
        rows,origins,summaries=m.stream_audit(files,'audit.log',heads)
        assert len(rows)==len(origins)==len(summaries)==1
        assert rows[0]['definition_body_present'] and 'full_type' not in rows[0]
        idx=files.audit_records[0]
        assert idx['raw_json_sha256']==hashlib.sha256(raw_json).hexdigest()
        assert idx['full_type_sha256']==hashlib.sha256(record['full_type'].encode()).hexdigest()
        assert gzip.decompress((files.root/idx['gzip_path']).read_bytes())==raw_json
        passed(label)
    audit_case('complete-actual-row-predicates-and-lossless-row-retention',row)
    invalid_utf8=m.PacketMembers(root/'invalid-utf8')
    invalid_utf8.add('audit.log',2,io.BytesIO(b'\xff\n'))
    reject('invalid-utf8-on-nonmarker-line-rejected',
           lambda:m.stream_audit(invalid_utf8,'audit.log',heads),'utf-8')
    bad=copy.deepcopy(row);bad['required_type']='different'
    audit_case('required-type-mismatch-rejected',bad,'type/visibility')
    bad=copy.deepcopy(row);bad['definition_body']=None
    audit_case('missing-semantic-body-rejected',bad,'body absent')
    bad=copy.deepcopy(row);bad['axioms'].append('sorryAx')
    audit_case('nonstandard-axiom-rejected',bad,'axiom/type boundary')
    bad=copy.deepcopy(row);bad['unsafe']=True
    audit_case('unsafe-declaration-rejected',bad,'axiom/type boundary')
    bad=copy.deepcopy(row);bad['private']=0
    audit_case('nonboolean-flag-rejected',bad,'Boolean')
    bad=copy.deepcopy(row);bad['full_type']='';bad['required_type']=''
    audit_case('empty-full-type-rejected',bad,'axiom/type boundary')
    old=m.MAX_LOCAL_SPOOL_BYTES;m.MAX_LOCAL_SPOOL_BYTES=1
    capped=m.PacketMembers(root/'bounded-write')
    reject('local-compressed-spool-limit-enforced-before-write',
           lambda:capped.add('x',len(raw),io.BytesIO(raw)),'finite bound')
    assert sum(p.stat().st_size for p in capped.root.rglob('*') if p.is_file())<=1
    m.MAX_LOCAL_SPOOL_BYTES=old

report={'schema':'ea06-streaming-verifier-focused-checks/v1',
        'verifier_sha256':hashlib.sha256(a.verifier.read_bytes()).hexdigest(),
        'test_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'checks':checks,'passed':len(checks),
        'network_or_lean_executed':False,'actual_packet_verified':False,
        'mathematical_acceptance':False}
a.report.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'passed':len(checks),'actual_packet_verified':False}))
