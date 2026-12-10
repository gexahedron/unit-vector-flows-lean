#!/usr/bin/env python3
"""Independent local runtime contract/axiom readout; no Lean/build/network."""
import collections,hashlib,json,pathlib,subprocess
BASE='61607d9d81dc6be81a988d753e797a2e6d5eaa59'
COMMIT='8e342f9580bfc4bb190da0c334ca77a512af7f0f'
RUN='1796898120307960000'
ROOT=pathlib.Path(__file__).resolve().parents[5]
OUT=pathlib.Path(__file__).resolve().parent
R=ROOT/'.lean-ci/runs'/RUN
sha=lambda b:hashlib.sha256(b).hexdigest()
def raw(c,p):return subprocess.check_output(['git','-C',str(ROOT),'show',c+':'+p])
summary=json.loads((R/'summary.json').read_text());plan=json.loads((R/'plan.json').read_text());strict=json.loads((R/'strict-results.json').read_text())
assert summary['status']=='strict-roots-passed-review-required' and summary['exit_code']==0
assert summary['plan']==plan and plan['source_commit']==COMMIT and plan['comparison_base']==BASE and not plan['whole_project']
impl='JainFirst.Analysis.CompactEscape';audit='JainFirst.Analysis.CompactEscapeAudit'
heads=[impl+'.eventually_not_mem_compact_of_no_divergent_subsequence',impl+'.exists_ray_bound_of_no_divergent_subsequence']
expected={impl:'5c8201a5b8b3e91e79dd2ebe56ae2f13124998328fd36edbc8a451cf6cea32ae',audit:'e685d176c945af5950d50f7c6d0eff3066222495fbf5f032047e2a87287a4690'}
assert plan['source_sha256']==expected and plan['action']=='generic-topology--escape-from-unique-limits' and plan['roots']==[impl,audit]
records={r['module']:r for r in strict['records']};assert set(records)==set(expected)
source_bindings={}
for mod,h in expected.items():
 p=mod.replace('.','/')+'.lean';b=raw(COMMIT,p);assert sha(b)==h and (ROOT/p).read_bytes()==b
 source_bindings[p]=h
 rec=records[mod];assert rec['status']=='passed' and rec['exit_code']==0 and rec['inputs_stable'] and rec['source_sha256']==h
 assert rec['compiler_sha256']==summary['identity']['compiler_sha256']
 assert '-DwarningAsError=true' in rec['compiler_command'] and '-j1' in rec['compiler_command'] and '-M4096' in rec['compiler_command']
 log=(R/'logs'/(mod+'.log')).read_bytes();assert sha(log)==rec['log_sha256']
mf='ci/lean/contributions/compact-escape-20261210.json';mb=raw(COMMIT,mf);assert (ROOT/mf).read_bytes()==mb
assert sha(mb)=='000be44cd8526957d2d78747e152f777217194576817d4edc06365cd7b7c65b8'
source_bindings[mf]=sha(mb)
changed=subprocess.check_output(['git','-C',str(ROOT),'diff','--name-only',BASE,COMMIT],text=True).splitlines();assert sorted(changed)==sorted(source_bindings)
node=next(n for n in json.loads(raw(BASE,'blueprint/milestones.json'))['nodes'] if n['id']==plan['action'])
assert node['status']=='open' and node['needs']==[]
logpath=R/'logs'/(audit+'.log');log=logpath.read_text();rows=collections.defaultdict(list)
for line in log.splitlines():
 tag,payload=line.split(' ',1);assert tag in ['COMPACT_ESCAPE_PUBLIC','COMPACT_ESCAPE_DECL','COMPACT_ESCAPE_SUMMARY','COMPACT_ESCAPE_AUDIT_LOCAL','COMPACT_ESCAPE_AUDIT_SCOPE'];rows[tag].append(json.loads(payload))
pub=rows['COMPACT_ESCAPE_PUBLIC'];decl=rows['COMPACT_ESCAPE_DECL'];srows=rows['COMPACT_ESCAPE_SUMMARY'];arows=rows['COMPACT_ESCAPE_AUDIT_SCOPE']
assert len(pub)==2 and len(decl)==3 and len(srows)==len(arows)==1 and len(rows['COMPACT_ESCAPE_AUDIT_LOCAL'])==0
assert {p['name'] for p in pub}==set(heads) and len({d['name'] for d in decl})==3
for p in pub:
 assert p['module']==impl and p['kind']=='theorem' and p['level_parameters']==['u_1'] and p['exact_contract_defeq']
 assert '⋯' not in p['type'] and 'T2Space' not in p['type'] and 'Continuous' not in p['type']
 assert p['type'].count('TopologicalSpace.')==1 and p['type'].count('FirstCountableTopology.')==1
 assert '∀ (s : ℕ →' in p['type'] and '∀ (φ : ℕ → ℕ), StrictMono.' in p['type'] and '∀ (x : X), ¬Tendsto.' in p['type']
 assert '∀ (K : Set.' in p['type'] and 'IsCompact.' in p['type']
 match=next(d for d in decl if d['name']==p['name']);assert match['type']==p['type'] and match['required_public'] and match['exported'] and not match['private']
allowed={'Quot.sound','Classical.choice','propext'}
for d in decl:
 assert d['module']==impl and d['kind']=='theorem' and not d['unsafe'] and not d['partial'] and set(d['axioms'])==allowed
private=[d for d in decl if d['private']];assert len(private)==1
private=private[0];assert private['name'].endswith('._simp_1_1') and private['type']=='∀ {a : Prop}, Eq.{1} (¬¬a) a'
assert private['auxiliary_not_required'] and not private['required_public'] and not private['exported'] and private['internal_name_diagnostic']
s=srows[0];assert s['implementation_owner']==impl and s['origins']==1 and s['declarations']==3 and s['private']==1 and s['exported']==2 and s['required_public']==2 and s['required_theorems']==2 and s['auxiliary_not_required']==1 and set(s['distinct_axioms'])==allowed
scope=arows[0];assert scope['audit_local_declarations_visible_before_command_finishes']==0 and not scope['audit_local_mathematical_credit'] and not scope['later_audit_compiler_helpers_covered_as_implementation'] and scope['implementation_declarations']==3
bindings={str(p.relative_to(R)):{'sha256':sha(p.read_bytes()),'bytes':p.stat().st_size} for p in [R/'plan.json',R/'summary.json',R/'strict-results.json',logpath,R/'logs'/(impl+'.log')]}
assert bindings['logs/'+audit+'.log']['sha256']=='a7a55e88ca083d276dcc5864e1fe76f70a49dea0d64a6b74029b5e691ce44e6b'
(OUT/'actual-public-types.json').write_text(json.dumps(pub,indent=2,ensure_ascii=False)+'\n')
(OUT/'actual-origin-rows.json').write_text(json.dumps(decl,indent=2,ensure_ascii=False)+'\n')
(OUT/'actual-audit.log').write_bytes(logpath.read_bytes())
out={'verdict':'ACCEPTED_LOCAL_RUNTIME_ORIGINAL_CONTRACT_AND_AXIOM_SCOPE','source_commit':COMMIT,'comparison_base':BASE,'local_run':RUN,'original_action_record':node,'committed_source_and_manifest_sha256':source_bindings,'run_file_bindings':bindings,'source_qualified_plan':plan,'actual_public_heads':pub,'actual_implementation_origins':decl,'actual_summary':s,'actual_audit_scope':scope,'strict_root_results':[{k:r[k] for k in ['module','source_sha256','compiler_sha256','exit_code','status','inputs_stable','log_sha256']} for r in strict['records']],'compiler_identity_recorded':summary['identity'],'manual_original_contract_readout':['Arbitrary universe u_1; original X with exactly given topology and first countability.','Same c on nonnegative real half-ray; hNo quantifies every divergent actual-time sequence, every strict natural subsequence and every candidate point in X.','Primary conclusion is eventual avoidance of each arbitrary compact K by the same c.','Bound corollary has an actual nonnegative time T and avoidance at every t≥T; no uniform bound over all K.','No T2, continuity, native geometric premise, alternate topology, new selector or physical injectivity conclusion.','Private generated helper is exactly double-negation propositional equality, safe/nonpartial, not another public or blueprint theorem.'],'actual_receipt_import_output_integrity_review':'separate artifact referee; this packet independently verifies source/commit/log links and actual complete contract/axiom readout only','hosted_Linux_replay_acceptance_claimed':False,'hosted_replay_brief_reference':{'run':48524277770,'status_reported_by_parent_at_brief':'queued; no runtime outcome inspected here'},'whole_project_replay_claimed':False,'native_or_proper_ray_credit_claimed':False,'builds_network_or_canonical_edits_by_referee':False}
(OUT/'runtime-review.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:out[k] for k in ['verdict','source_commit','local_run','hosted_Linux_replay_acceptance_claimed']},indent=2))
print('actual_origins',len(decl),'public',len(pub),'private',1,'recursive_axioms',sorted(allowed))
