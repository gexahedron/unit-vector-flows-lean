#!/usr/bin/env python3
import collections,hashlib,json,pathlib,re,subprocess
BASE='57900090806fc390bb84298dbe5ea437a659ea89'
PEER='9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec'
FINAL='4d5d3ae107f391947dad9f3f33941c1b407dbc9b'
OUT=pathlib.Path(__file__).resolve().parent
sha=lambda x:hashlib.sha256(x).hexdigest()
def raw(c,p):return subprocess.check_output(['git','show',c+':'+p])
def data(c,p):return json.loads(raw(c,p))
M='blueprint/milestones.json';S='blueprint/evidence/complete-source-audit.json';CAT='blueprint/atomic/catalogue.json';MAN='blueprint/atomic/manifest.json'
bl,pe,fi=[data(c,M) for c in [BASE,PEER,FINAL]]
b,p,f=[{n['id']:n for n in x['nodes']} for x in [bl,pe,fi]]
K='continuation-maps--breaking-local-fullness'
assert bl['meta']==pe['meta'];assert b.keys()==p.keys()
assert [n for n in b if b[n]!=p[n]]==[K]
fields=[x for x in set(b[K])|set(p[K]) if b[K].get(x)!=p[K].get(x)]
assert set(fields)=={'status','files','evidence','conditionalOn'}
assert b[K]['status']=='open' and p[K]['status']=='conditional'
retired=sorted(b.keys()-f.keys());added=sorted(f.keys()-b.keys());survive=b.keys()&f.keys()
assert len(retired)==7 and K in retired and len(added)==4
assert all(b[n]==p[n] for n in survive)
assert len(f)==748 and collections.Counter(n['status'] for n in f.values())=={'proved':610,'open':129,'conditional':9}
assert sum(len(n['needs']) for n in f.values())==2022
def ancestors(ns,targets=None):
 pairs=set()
 for n in ns:
  if targets is not None and n not in targets:continue
  todo=list(ns[n]['needs']);done=set()
  while todo:
   x=todo.pop()
   if x not in done:done.add(x);todo.extend(ns[x]['needs'])
  pairs.update((x,n) for x in done if targets is None or x in targets)
 return pairs
ob,op=ancestors(b),ancestors(p);sb,sp=ancestors(b,survive),ancestors(p,survive)
assert ob==op and sb==sp and len(sb)==70409 and sb<=ancestors(f)
s0,s1=data(BASE,S),data(PEER,S)
pinnew={x:h for x,h in s1['sourceSha256'].items() if x not in s0['sourceSha256']}
assert len(s0['sourceSha256'])==3157 and len(s1['sourceSha256'])==3165 and len(pinnew)==8
assert all(s1['sourceSha256'].get(x)==h for x,h in s0['sourceSha256'].items())
block=s1['continuationLocalFullness4f58'];assert pinnew==block['sourceSha256']
for src,h in pinnew.items():
 assert raw(BASE,src)==raw(PEER,src)==raw(FINAL,src)
 assert sha(raw(PEER,src))==h
act0,act1=s0['activeContracts'],s1['activeContracts'];assert act0.keys()==act1.keys()
assert [x for x in act0 if act0[x]!=act1[x]]==[K]
reviews={x:h for x,h in s1['reviewFiles'].items() if x not in s0['reviewFiles']}
assert len(reviews)==6 and all(s1['reviewFiles'].get(x)==h for x,h in s0['reviewFiles'].items())
accepted={}
for role,v in block['acceptedEvidence'].items():
 content=raw(PEER,v['path']);assert sha(content)==v['sha256'];d=json.loads(content)
 assert d.get('result')=='accepted'
 accepted[role]={'path':v['path'],'sha256':v['sha256'],'result':d.get('result'),'scope':d.get('scope')}
cat0,cat1=data(BASE,CAT),data(PEER,CAT);cn0={x['id']:x for x in cat0['nodes']};cn1={x['id']:x for x in cat1['nodes']}
assert cn0.keys()==cn1.keys() and [x for x in cn0 if cn0[x]!=cn1[x]]==[K]
assert cn1[K]==p[K]
assert set(cat1['sourceEvidence'])-set(cat0['sourceEvidence'])=={'continuationLocalFullness4f58'}
assert all(cat1['sourceEvidence'][x]==v for x,v in cat0['sourceEvidence'].items())
catblock=cat1['sourceEvidence']['continuationLocalFullness4f58']
assert all(catblock[k]==v for k,v in block.items())
assert set(catblock)-set(block)=={'scope','current','records'}
assert len(catblock['records'])==8
assert all(r['activeSupport']==[K] and pinnew[r['path']]==r['sourceSha256'] for r in catblock['records'])
man1=data(PEER,MAN);assert man1['continuationLocalFullness4f58']==block
curve=raw(PEER,'JainFirst/Unconditional/ContinuationLocalFullness/Curve.lean').decode()
legacy=raw(PEER,'JainFirst/Unconditional/ContinuationClassLocalConstancy/Consumer.lean').decode()
def body(txt,head):
 t=txt.split('def '+head,1)[1].split(': Prop :=',1)[1]
 t=re.split(r'\n(?:/--|variable|abbrev|theorem)',t,maxsplit=1)[0]
 return re.sub(r'\s+','',t)
mapbody=body(curve,'HasRetainedIndexOneMap')
oldbody=body(legacy,'HasRetainedIndexOneWitness').replace('u.map','m.val')
oldbody=re.sub(r'\bc\b','a',body(legacy,'HasRetainedIndexOneWitness').replace('u.map','m.val'))
# Rename the bound parameter before removing whitespace.
oldtxt=legacy.split('def HasRetainedIndexOneWitness',1)[1].split(': Prop :=',1)[1].split('\n\nvariable',1)[0]
oldbody=re.sub(r'\s+','',re.sub(r'\bc\b','a',oldtxt.replace('u.map','m.val')))
assert mapbody==oldbody
newK=f['continuation-maps--breaking-collar']
need=['continuation-maps--breaking-recovered-index-one','continuation-analysis--native-local-zeros','continuation-regularity']
assert all(x in newK['needs'] for x in need)
for n in need:assert f[n]==b[n]==p[n]
rows=[line.split('\t') for line in subprocess.check_output(['git','diff','--name-status',BASE,PEER],text=True).splitlines()]
assert len(rows)==52 and collections.Counter(x[0] for x in rows)=={'A':45,'M':7}
assert not any(x[-1].endswith('.lean') for x in rows)
paths={x[-1]:{'kind':x[0],'peer_sha256':sha(raw(PEER,x[-1]))} for x in rows}
history='blueprint/atomic/history/continuation-local-fullness-4f58-before.json'
peerhistory=data(PEER,history);assert peerhistory['originalAction']==b[K]
extra=['JainFirst/Pairwise/NativeSelectedContinuationRegularityData.lean','JainFirst/Unconditional/ContinuationClassLocalConstancy/Consumer.lean']
extraHashes={x:sha(raw(PEER,x)) for x in extra}
out={'verdict':'APPROVED_EXACT_CONCURRENT_DELTA; preserve accepted peer packet and update before snapshot','baseline':BASE,'peer_merge':PEER,'reviewed_cofinal_checkpoint':FINAL,'peer_changed_active_id':K,'changed_fields':sorted(fields),'original_statement_assumptions_needs_unchanged':True,'blueprint_meta_unchanged':True,'no_Lean_body_changes':True,'peer_diff_file_counts':dict(collections.Counter(x[0] for x in rows)),'peer_path_bindings':paths,'baseline_peer_K_records':{'baseline':b[K],'peer':p[K]},'peer_K_active_source_review':act1[K],'peer_accepted_topkey':block,'peer_catalogue_sourceEvidence_topkey':catblock,'peer_reviewFiles_additions':reviews,'peer_owned_source_pins':pinnew,'extra_same_witness_source_pins':extraHashes,'accepted_evidence_bindings':accepted,'legacy_eight_clause_predicate_matches_after_literal_map_and_parameter_renaming':True,'new_K_collar_record':newK,'retained_same_derivative_owner_records':{n:f[n] for n in need},'retired_latest_records':{n:p[n] for n in retired},'new_records':{n:f[n] for n in added},'all_old_ancestor_pairs':len(ob),'old_surviving_ancestor_pairs':len(sb),'peer_does_not_change_any_ancestry':True,'all_surviving_old_ancestor_pairs_preserved_by_reviewed_final':True,'all_surviving_peer_records_equal_oldbaseline':True,'final_active_nodes_unchanged_by_peer_delta':True,'final_milestones_checkpoint_sha256':sha(raw(FINAL,M)),'latest_before_counts':dict(collections.Counter(n['status'] for n in p.values())),'retired_counts':dict(collections.Counter(p[n]['status'] for n in retired)),'introduced_counts':dict(collections.Counter(f[n]['status'] for n in added)),'final_counts':dict(collections.Counter(n['status'] for n in f.values())),'final_nodes':len(f),'final_edges':sum(len(n['needs']) for n in f.values()),'net_Open_reduction':2,'net_Conditional_reduction':1,'net_unfinished_reduction':3,'historical_proof_reviews_not_rewritten':True,'canonical_or_git_mutations':False,'new_compilation_or_status_credit':False,'integration_requirements':['Use 9be peer metadata as merge base; archive latest Conditional K record in proper-ray before-history, including its conditionalOn, sourceChecks and accepted references.','Keep PR240 original Open-history archive, all45 added files (44 docs plus the atomic history file), all8 existing unchanged Lean files, +8 source pins, +6 reviewFiles and continuationLocalFullness4f58 topkeys exactly.','Filter only retired activeContracts/active catalogue records, preserving those exact source reviews in before-history; preserve historical sourceEvidence/topkeys and counts inside accepted peer packet.','Set current aggregate final counts610/129/9; keep all748 reviewed final node records and2022edges unchanged.','Regenerate latest cofinal before snapshot/bindings/manifest hashes; keep earlier82 sourceproof46PASS report historical rather than relabelling it latest.']}
(OUT/'inventory.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:out[k] for k in ['verdict','peer_diff_file_counts','old_surviving_ancestor_pairs','latest_before_counts','retired_counts','introduced_counts','final_counts','final_nodes','final_edges','net_Open_reduction','net_Conditional_reduction','net_unfinished_reduction']},indent=2))
