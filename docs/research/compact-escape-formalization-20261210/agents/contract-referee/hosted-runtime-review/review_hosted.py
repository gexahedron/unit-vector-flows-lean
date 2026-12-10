#!/usr/bin/env python3
"""Read preserved first-party hosted transcript/source files; no Git/network/build."""
import collections,hashlib,json,pathlib
OUT=pathlib.Path(__file__).resolve().parent;ROOT=OUT.parents[5]
EV=ROOT/'docs/research/compact-escape-formalization-20261210/agents/evidence-referee/hosted-review'
RUN='1796899554105920714';R=EV/'checkpoint/runs'/RUN
PRODUCER='818bc7a947782ee0f68fa9088523a7cf434eecb2';HEAD='8e342f9580bfc4bb190da0c334ca77a512af7f0f';BASE='ddc2111ff6485e9b656cdde41bac2a3cef309ff1'
sha=lambda b:hashlib.sha256(b).hexdigest()
load=lambda p:json.loads(p.read_text())
plan,summary,strict=[load(R/n) for n in ['plan.json','summary.json','strict-results.json']]
assert plan==summary['plan'] and plan['source_commit']==PRODUCER and plan['comparison_base']==BASE and not plan['whole_project']
assert summary['status']=='strict-roots-passed-review-required' and summary['exit_code']==0
assert summary['identity']['platform']=='Linux' and summary['identity']['architecture']=='x86_64'
assert summary['identity']['compiler_sha256']=='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
impl='JainFirst.Analysis.CompactEscape';audit='JainFirst.Analysis.CompactEscapeAudit'
expected={impl:'5c8201a5b8b3e91e79dd2ebe56ae2f13124998328fd36edbc8a451cf6cea32ae',audit:'e685d176c945af5950d50f7c6d0eff3066222495fbf5f032047e2a87287a4690'}
assert plan['source_sha256']==expected and plan['action']=='generic-topology--escape-from-unique-limits' and plan['roots']==[impl,audit]
rec={x['module']:x for x in strict['records']};assert set(rec)==set(expected)
for mod,h in expected.items():
 x=rec[mod];assert x['source_sha256']==h and x['status']=='passed' and x['exit_code']==0 and x['inputs_stable']
 assert '-DwarningAsError=true' in x['compiler_command'] and '-j1' in x['compiler_command'] and '-M10000' in x['compiler_command']
 assert x['compiler_sha256']==summary['identity']['compiler_sha256']
 assert sha((R/'logs'/(mod+'.log')).read_bytes())==x['log_sha256']
bindings=load(EV/'producer-source-bindings.json');assert len(bindings)==9
for src,v in bindings.items():
 b=(EV/'provider/producer-files'/(src+'.txt')).read_bytes()
 assert v['producer_ref']==PRODUCER and v['contribution_ref']==HEAD and v['producer_head_current_bytes_identical']
 assert len(b)==v['bytes'] and sha(b)==v['sha256'] and (ROOT/src).read_bytes()==b
 assert hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()==v['git_blob']
for mod,h in expected.items():assert bindings[mod.replace('.','/')+'.lean']['sha256']==h
assert bindings['ci/lean/contributions/compact-escape-20261210.json']['sha256']=='000be44cd8526957d2d78747e152f777217194576817d4edc06365cd7b7c65b8'
provider=load(EV/'provider/run-terminal.json');jobs=load(EV/'provider/jobs-terminal.json');commit=load(EV/'provider/producer-commit.json')
assert provider['id']==48524277770 and provider['run_attempt']==1 and provider['head_sha']==HEAD
assert provider['event']=='pull_request' and provider['status']=='completed' and provider['conclusion']=='success'
job=next(x for x in jobs['jobs'] if x['id']==149074769662);assert job['run_id']==provider['id'] and job['conclusion']=='success'
assert commit['sha']==PRODUCER and [x['sha'] for x in commit['parents']]==[BASE,HEAD]
assert PRODUCER!=HEAD
logpath=R/'logs'/(audit+'.log');lb=logpath.read_bytes();assert sha(lb)=='a7a55e88ca083d276dcc5864e1fe76f70a49dea0d64a6b74029b5e691ce44e6b'
rows=collections.defaultdict(list)
for line in lb.decode().splitlines():
 tag,payload=line.split(' ',1);assert tag in ['COMPACT_ESCAPE_PUBLIC','COMPACT_ESCAPE_DECL','COMPACT_ESCAPE_SUMMARY','COMPACT_ESCAPE_AUDIT_LOCAL','COMPACT_ESCAPE_AUDIT_SCOPE'];rows[tag].append(json.loads(payload))
pub,decl=rows['COMPACT_ESCAPE_PUBLIC'],rows['COMPACT_ESCAPE_DECL'];assert len(pub)==2 and len(decl)==3 and len(rows['COMPACT_ESCAPE_SUMMARY'])==len(rows['COMPACT_ESCAPE_AUDIT_SCOPE'])==1
heads={impl+'.eventually_not_mem_compact_of_no_divergent_subsequence',impl+'.exists_ray_bound_of_no_divergent_subsequence'}
assert {x['name'] for x in pub}==heads and len({x['name'] for x in decl})==3
for x in pub:
 assert x['module']==impl and x['kind']=='theorem' and x['level_parameters']==['u_1'] and x['exact_contract_defeq']
 assert '⋯' not in x['type'] and 'T2Space' not in x['type'] and 'Continuous' not in x['type']
 assert x['type'].count('TopologicalSpace.')==1 and x['type'].count('FirstCountableTopology.')==1
 assert '∀ (s : ℕ →' in x['type'] and '∀ (φ : ℕ → ℕ), StrictMono.' in x['type'] and '∀ (x : X), ¬Tendsto.' in x['type']
 d=next(y for y in decl if y['name']==x['name']);assert d['type']==x['type'] and d['required_public'] and d['exported'] and not d['private']
allowed={'Quot.sound','Classical.choice','propext'}
for d in decl:assert d['module']==impl and d['kind']=='theorem' and not d['unsafe'] and not d['partial'] and set(d['axioms'])==allowed
priv=[x for x in decl if x['private']];assert len(priv)==1
assert priv[0]['name'].endswith('._simp_1_1') and priv[0]['type']=='∀ {a : Prop}, Eq.{1} (¬¬a) a'
assert not priv[0]['exported'] and not priv[0]['required_public'] and priv[0]['auxiliary_not_required']
s=rows['COMPACT_ESCAPE_SUMMARY'][0];assert s['origins']==1 and s['declarations']==3 and s['private']==1 and s['required_public']==s['exported']==s['required_theorems']==2 and set(s['distinct_axioms'])==allowed
scope=rows['COMPACT_ESCAPE_AUDIT_SCOPE'][0];assert scope['audit_local_declarations_visible_before_command_finishes']==0 and not scope['audit_local_mathematical_credit'] and not scope['later_audit_compiler_helpers_covered_as_implementation']
# Independently connect the selected strict log to actual first-party output,
# after fresh strict commands, excluding earlier incremental audit rows.
providerlog=EV/'provider/job-149074769662.decoded.log';pl=providerlog.read_text().splitlines()
assert sha(providerlog.read_bytes())=='a674f39523e7ec1d8c584aa0c817a188b4428603213283f4bf8700e0251c3075'
ix=max(i for i,line in enumerate(pl) if '+ /home/runner/' in line and '/bin/lean ' in line and '/strict/JainFirst/Analysis/CompactEscapeAudit.olean' in line)
strict_lines=[line.split('Z ',1)[1] for line in pl[ix+1:] if 'Z COMPACT_ESCAPE_' in line]
assert ('\n'.join(strict_lines)+'\n').encode()==lb and len(strict_lines)==7
local=load(OUT.parent/'runtime-review.json');assert local['source_commit']==HEAD and local['actual_public_heads']==pub and local['actual_implementation_origins']==decl
stream=load(EV/'checkpoint-stream-review.json');artifact=load(EV/'independent-hosted-evidence-review.json')
assert stream['status']=='PASS_PROVIDER_ZIP_AND_COMPLETE_CHECKPOINT_STREAM' and stream['actual_plan_source_commit']==PRODUCER and stream['selected_run']=='checkpoint/runs/'+RUN+'/'
assert artifact['decision']=='PASS_AUTHENTICATED_HOSTED_FRESH_OWNED_EVIDENCE' and artifact['strict_run']==RUN
assert sha((EV/'independent-hosted-evidence-review.json').read_bytes())=='5155b868e0528a7ab995058f06a553fb2817686dde68c7bd2a108f6f9ec42a51'
paths=['provider/run-terminal.json','provider/jobs-terminal.json','provider/producer-commit.json','provider/job-149074769662.decoded.log','producer-source-bindings.json','checkpoint-stream-review.json','independent-hosted-evidence-review.json']
paths+=['checkpoint/runs/'+RUN+'/'+n for n in ['plan.json','summary.json','strict-results.json','logs/'+audit+'.log']]
inputhash={n:sha((EV/n).read_bytes()) for n in paths}
(OUT/'actual-hosted-audit.log').write_bytes(lb)
(OUT/'actual-public-types.json').write_text(json.dumps(pub,indent=2,ensure_ascii=False)+'\n')
(OUT/'actual-origin-rows.json').write_text(json.dumps(decl,indent=2,ensure_ascii=False)+'\n')
out={'verdict':'ACCEPTED_HOSTED_ORIGINAL_CONTRACT_COMPLETE_TYPES_AND_EXHAUSTIVE_AXIOMS','action':plan['action'],'original_action_record':local['original_action_record'],'contribution_head':HEAD,'actual_producer_checkout_workflow_source':PRODUCER,'producer_parents':[BASE,HEAD],'provider_run':48524277770,'provider_attempt':1,'provider_job':149074769662,'selected_strict_run':RUN,'preserved_first_party_input_sha256':inputhash,'producer_source_config_control_bindings':bindings,'actual_public_heads':pub,'actual_origin_rows':decl,'actual_summary':s,'actual_audit_scope':scope,'strict_results_read':[{k:x[k] for k in ['module','exit_code','status','source_sha256','log_sha256','compiler_sha256','inputs_stable','started_unix','elapsed_seconds']} for x in strict['records']],'compiler_identity_recorded':summary['identity'],'selected_strict_rows_match_provider_output_after_fresh_commands':True,'complete_actual_types_equal_independently_reviewed_local_types':True,'all_three_origins_safe_nonpartial_and_Std3_only':True,'artifact_authentication_scope':'Separate artifact referee authenticated ZIP/inner archive/inventory/inputs/outputs; this review independently checked preserved source/receipt/log/type/axiom links and actual strict first-party rows.','artifact_referee_freeze_sha256':inputhash['independent-hosted-evidence-review.json'],'blanket_checkpoint_cache_mathematical_acceptance_claimed':False,'whole_project_replay_claimed':False,'native_geometry_ray_or_coverage_credit_claimed':False,'root_current_main_and_publication_acceptance_claimed':False,'no_Git_network_build_cache_or_canonical_action_by_referee':True}
(OUT/'review.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:out[k] for k in ['verdict','contribution_head','actual_producer_checkout_workflow_source','provider_run','provider_attempt','provider_job','selected_strict_run','selected_strict_rows_match_provider_output_after_fresh_commands']},indent=2))
