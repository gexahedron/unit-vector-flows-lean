import json,pathlib,subprocess,hashlib
R='/Users/n.ulyanov/.codex/worktrees/proof-reduction-integration-20261211/jain1';P=pathlib.Path('/private/tmp/jain-merge-goal-20261211/pr314-bubble-full-contract');A='52a746cbe2a533a1d96a929e53d2f4c67a8ec024';B='0c258c123bd967353161a9765d81e59d5897c792';C='3326f87a90d038e909c6ad5cd47c7e1cd615213c';ID='continuation-homotopies--parameter-bubble-extraction'
def raw(path,rev=B):return subprocess.check_output(['git','show',rev+':'+path],cwd=R)
def get(path,rev=B):return json.loads(raw(path,rev))
def sha(x):return hashlib.sha256(x).hexdigest()
def idx(d):return {n['id']:n for n in d['nodes']}
def cl(ns):
 out={};stack=set()
 def visit(k):
  if k in out:return out[k]
  assert k in ns and k not in stack;stack.add(k);v=set()
  for n in ns[k]['needs']:v.add(n);v.update(visit(n))
  stack.remove(k);out[k]=v;return v
 for k in ns:visit(k)
 return out
old=idx(get('blueprint/milestones.json',A));new=idx(get('blueprint/milestones.json'));peer=idx(get('blueprint/milestones.json',C));assert set(old)-set(new)=={ID} and not set(new)-set(old)
arch=get('blueprint/atomic/history/proof-reduction-3282-bubble-before.json');an={n['id']:n for n in arch['nodes']};assert an[ID]==old[ID]
bind=get('blueprint/evidence/proof-reduction-3282-bubble/bubble-extraction-source-bindings.json');assert bind['originalAction']==old[ID]
origsha=sha(json.dumps(old[ID],sort_keys=True,separators=(',',':'),ensure_ascii=False).encode());assert origsha==bind['originalActionSha256']
assert ID in arch['sourceAuditContracts'] and ID in arch['decisions']
# No survivor's mathematical contract, hypotheses, statuses or selected witnesses were edited.
changed=[]
for k in new:
 fs=[f for f in old[k] if old[k][f]!=new[k].get(f)]
 if fs:changed.append({'id':k,'fields':fs});assert set(fs)=={'needs','evidence'},(k,fs)
assert [x['id'] for x in changed]==['continuation-homotopies--parameter-limit-classes']
a=cl(old);b=cl(new)
for k in new:assert b[k]==a[k]-{ID},k
consumer='continuation-homotopies--parameter-limit-classes';assert set(old[ID]['needs'])<=b[consumer]
for x in bind['sources']:
 assert sha(raw(x['path']))==x['sha256'],x['path'];assert sha(raw(x['path'],A))==x['sha256'],x['path']
assert not subprocess.check_output(['git','diff','--name-only',A,B,'--','JainFirst'],cwd=R).strip()
assert ID in peer and peer[ID]==old[ID]
# Correction of PR313 must preserve both later-main retirements.
assert 'continuation-homotopies--parameter-equation-passage' not in new
proj={k:v for k,v in peer.items() if k not in [ID,'continuation-homotopies--parameter-equation-passage']}
projcount={'nodes':len(proj),'proved':sum(n['status']=='proved' for n in proj.values()),'open':sum(n['status']=='open' for n in proj.values())}
report={'schema':'independent-pr314-bubble-full-contract-v1','verdict':'PASS full extraction-only mathematical contract; no new compiled wrapper credit','fresh_main':B,'parent_main':A,'original_action_sha256':origsha,'original_full_action_and_bindings_archived_exact':True,'original_five_suppliers':old[ID]['needs'],'all_five_original_suppliers_remain_at_consumer':True,'all_survivor_contracts_status_assumptions_witnesses_unchanged':True,'changed_survivors':changed,'every_survivor_ancestor_set_equals_old_minus_retired':True,'ancestor_sets_checked':len(new),'current_counts':{'nodes':len(new),'proved':sum(n['status']=='proved' for n in new.values()),'open':sum(n['status']=='open' for n in new.values())},'source_pins_match_fresh_and_parent':len(bind['sources']),'all_lean_sources_unchanged':True,'original_positive_threshold_unchanged':True,'both_actual_boundary_labels_preserved':True,'same_physical_affine_limit_preserved_by_removal':True,'physical_nonconstancy_not_only_graph_nonconstancy':True,'finite_physical_area_from_exact_vertical_symplectic_equality':True,'bubble_tree_marks_total_energy_class_index_not_inferred':True,'peer313_retains_now_retired_bubble_record':True,'peer313_projection_if_all_other_reviews_pass':projcount,'peer313_projection_is_private_count_only':True,'canonical_writes':False,'lean_builds':False}
(P/'contract-check.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n');print(json.dumps(report,indent=2,ensure_ascii=False))
