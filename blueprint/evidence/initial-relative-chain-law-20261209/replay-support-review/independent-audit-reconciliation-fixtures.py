import copy,hashlib,importlib.util,json,re,tempfile
from pathlib import Path
repo=Path('/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean');helper=repo/'tools/lean/initial_relative_chain_replay_20261209.py';initial=hashlib.sha256(helper.read_bytes()).hexdigest();assert initial=='eeed6fe9a99e9c4380615b5d4f7b57e96a24387d33393453758bbbf7828c54d6'
s=importlib.util.spec_from_file_location('initial_audit_fixture_review',helper);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);m.activate_support('/tmp/trine-review-immutable-base-support.py')
native=repo/'.lean-ci/initial-relative-chain-law-native-20261209/run/logs/JainFirst.Unconditional.InitialRelativeChainLaw.Audit.log';text=native.read_text();entries=[]
for line in text.splitlines():
 q=re.search(r'INITIAL_RELATIVE_CHAIN_LAW_(PUBLIC|AXIOMS|ORIGIN|TOTAL) (\{.*\})',line)
 if q:entries.append([q[1],json.loads(q[2])])
assert len([x for x in entries if x[0]=='AXIOMS'])==20
root=Path(tempfile.mkdtemp(prefix='initial-law-audit-fixtures-',dir='/tmp')).resolve()
def invoke(name,rows):
 run=root/name;(run/'logs').mkdir(parents=True);(run/'logs'/(m.AUDIT+'.log')).write_text('\n'.join('info: INITIAL_RELATIVE_CHAIN_LAW_'+tag+' '+json.dumps(row,separators=(',',':'))for tag,row in rows)+'\n');m.reconcile_actual_audit(run)
invoke('native-transcript-FIXTURE-ONLY',entries)
def alter(tag,fn):
 rows=copy.deepcopy(entries);idx=next(i for i,(t,r)in enumerate(rows)if t==tag);fn(rows[idx][1]);return rows
cases={}
rows=copy.deepcopy(entries);rows.pop(next(i for i,(t,r)in enumerate(rows)if t=='AXIOMS'));cases['missing-generated-row']=rows
rows=copy.deepcopy(entries);ix=[i for i,(t,r)in enumerate(rows)if t=='AXIOMS'];rows[ix[-1]]=copy.deepcopy(rows[ix[-2]]);cases['duplicate-row']=rows
cases['count-drift']=alter('TOTAL',lambda x:x.update(declarations=19))
cases['private-drift']=alter('AXIOMS',lambda x:x.update(private=True))
cases['export-drift']=alter('AXIOMS',lambda x:x.update(exported=False))
cases['public-kind-drift']=alter('PUBLIC',lambda x:x.update(kind='inductive'))
cases['public-origin-drift']=alter('PUBLIC',lambda x:x.update(module='JainFirst.Other'))
cases['declaration-origin-drift']=alter('AXIOMS',lambda x:x.update(module='JainFirst.Other'))
cases['forbidden-axiom']=alter('AXIOMS',lambda x:x.update(axioms=['sorryAx']))
cases['public-type-empty']=alter('PUBLIC',lambda x:x.update(type=''))
cases['public-type-not-string']=alter('PUBLIC',lambda x:x.update(type={}))
cases['public-fingerprint-bool']=alter('PUBLIC',lambda x:x.update(type_fingerprint=True))
for tag,fn in [('generated-name-drift',lambda x:x.update(name=m.IMPLEMENTATION+'.FORGED_GENERATED')),('generated-kind-drift',lambda x:x.update(kind='not-a-ConstantInfo-kind'))]:
 rows=copy.deepcopy(entries);idx=next(i for i,(t,r)in enumerate(rows)if t=='AXIOMS'and not r['required_public']);fn(rows[idx][1]);cases[tag]=rows
cases['summary-axiom-union-omission']=alter('TOTAL',lambda x:x.update(distinct_axioms=[]))
cases['public-type-whitespace']=alter('PUBLIC',lambda x:x.update(type=' '))
cases['public-fingerprint-negative']=alter('PUBLIC',lambda x:x.update(type_fingerprint=-1))
cases['public-type-text-drift']=alter('PUBLIC',lambda x:x.update(type='FORGED TYPE'))
results={}
for name,rows in cases.items():
 try:invoke(name,rows)
 except (ValueError,KeyError,TypeError)as e:results[name]={'rejected':True,'error':str(e)}
 else:results[name]={'rejected':False}
report={'schema':'initial-law-reconcile-source-fixtures-20261209/v1','reviewer':'/root/trine_artifact_review/audit_expectations','helper_sha256':initial,'native_transcript_sha256':hashlib.sha256(native.read_bytes()).hexdigest(),'native_transcript_role':'FIXTURE_ONLY_NOT_LINUX_EVIDENCE_OR_ACCEPTANCE','unmodified_fixture_parses':True,'mutations':results,'compiler_network_or_workflow_launched':False}
p=root/'review-report.json';p.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps({'report':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'rejected':[n for n,r in results.items()if r['rejected']],'accepted_mutations':[n for n,r in results.items()if not r['rejected']]},indent=2))
