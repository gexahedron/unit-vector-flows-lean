from pathlib import Path
import json, hashlib, re, collections

P=Path('/workspace/scratch/b88d032b9f5c/recovery/paper-I18-semantic')
ROOT=Path('/workspace/scratch/b88d032b9f5c')
def sha(s): return hashlib.sha256(s.encode() if isinstance(s,str) else s).hexdigest()
def git(s):
    b=s.encode() if isinstance(s,str) else s
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def read_bound(p,wanted):
    b=p.read_bytes()
    if git(b)!=wanted:
        assert b.endswith(b'\n') and git(b[:-1])==wanted
        b=b[:-1]
    return b
manifest_bytes=read_bound(P/'manifest.json','a438a68ed0376178dffc36af75867dd8ecf41192')
manifest=json.loads(manifest_bytes)
raw=(ROOT/'build-environment-recovery/forest-5821c1-terminal.log').read_bytes()
assert sha(raw)=='cacbec6c0d9281b092c87bdde4772d280658699462ae7afc9b85f3db24ea3c4b'
text=raw.decode();lines=text.splitlines();u16=text.encode('utf-16-le')
assert len(raw)==4580841 and len(u16)//2==4485877 and len(text.split('\n'))==6149
assert text.startswith('\ufeff') and len(manifest['parts'])==23
end=0
for p in manifest['parts']:
    assert p['start_utf16']==end
    s=u16[2*p['start_utf16']:2*p['end_utf16']].decode('utf-16-le')
    assert len(s.encode())==p['utf8_bytes'] and sha(s)==p['sha256'] and git(s)==p['blob_sha']
    end=p['end_utf16']
assert end==len(u16)//2
ib=(ROOT/'recovery/forest_effective_4364c.json').read_bytes()
assert sha(ib)=='4364c203c384077613f86fe02ad3469ba9f6ea858fbaa30ea95d57e98bfc3ecc' and len(ib)==613513
inv=json.loads(ib);owners={o['module']:o for o in inv['modules']}
assert len(owners)==45 and sum(o['source_bytes'] for o in owners.values())==506751
plan=json.loads('\n'.join(re.sub(r'^\S+Z ', '',l) for l in lines[2049:2183]))
assert plan['source_commit']=='5821c19227e85fc727a251b1413778cfe37cbaf3'
audit_name='JainFirst.Unconditional.ContinuationLevelClass.ConservationForestB88dAudit'
assert set(plan['roots'])-set(owners)=={audit_name} and len(plan['roots'])==46
for module,o in owners.items(): assert plan['source_sha256'][module]==o['source_sha256']
audit=(ROOT/'recovery/paper-I18-audit/new-audit.lean').read_bytes()
assert git(audit)=='84632060d1c6971a0890135b46df7ead5f94d649' and sha(audit)==plan['source_sha256'][audit_name]
mb=(ROOT/'recovery/paper-I18-audit/new-material.json').read_bytes()
assert git(mb)=='489bef6960c50703cc27c6924d187c462689830f'
material=json.loads(mb)
strict=[i+1 for i,l in enumerate(lines) if ' _strict ' in l and 'ci.py' in l and ' + ' in l]
assert strict==[3937]
fresh=[]
for n in range(3937,5608):
    l=lines[n-1]
    if re.search(r'\+ \S+/bin/lean ',l):
        assert '-DwarningAsError=true' in l and '/strict/' in l
        paths=re.findall(r'JainFirst/\S+?\.lean(?=\s|$)',l)
        assert paths
        fresh.append({'line':n,'module':paths[-1][:-5].replace('/','.')})
assert len(fresh)==46 and {r['module'] for r in fresh}==set(plan['roots'])
prefix='CONTINUATION_LEVEL_CLASS_FOREST_B88D_'
records=[]
for n in range(3937,5608):
    l=lines[n-1]
    m=re.search(re.escape(prefix)+r'(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (.*)$',l)
    if m: records.append({'kind':m[1],'line':n,'json':m[2]})
assert records==json.loads((P/'actual-records.json').read_text())
assert len(records)==1468 and records[0]['line']==4140 and records[-1]['line']==5607
counts=collections.Counter(r['kind'] for r in records)
assert counts=={'PUBLIC':138,'CONTRACT':34,'AXIOMS':1250,'ORIGIN':45,'TOTAL':1}
parsed={k:[(r,json.loads(r['json'])) for r in records if r['kind']==k] for k in counts}
pub={d['name']:(r,d) for r,d in parsed['PUBLIC']}; ax={d['name']:(r,d) for r,d in parsed['AXIOMS']}
assert len(pub)==138 and len(ax)==1250
expected={d['name']:d for d in inv['required_public_declarations']}
assert set(pub)==set(expected)
kindmap={'theorem':'theorem','def':'definition','abbrev':'definition','structure':'inductive','inductive':'inductive'}
public_bindings=[]
for name,(r,d) in pub.items():
    e=expected[name];ar,ad=ax[name]
    assert e['source_blob']==owners[e['module']]['sha']
    assert sha(e['source_header'])==e['source_header_sha256']
    assert d['module']==e['module'] and d['kind']==kindmap[e['kind']]
    assert d['type']==ad['type'] and d['type_fingerprint']==ad['type_fingerprint']
    assert ad['module']==d['module'] and ad['kind']==d['kind'] and ad['required_public'] and ad['exported'] and not ad['private']
    public_bindings.append({'name':name,'module':d['module'],'source_blob':e['source_blob'],'source_line':e['line'],'source_header_sha256':e['source_header_sha256'],'raw_line':r['line'],'kind':d['kind'],'type_sha256':sha(d['type']),'type_fingerprint':str(d['type_fingerprint'])})
std={'propext','Classical.choice','Quot.sound'}
for r,d in parsed['AXIOMS']:
    assert d['module'] in owners and set(d['axioms'])<=std and d['type']
    assert d['kind'] in ['theorem','definition','inductive','constructor','recursor']
    assert not re.search(r'\?(?:m\.|_uniq\.)',d['type'])
    assert isinstance(d['type_fingerprint'],int) and 0<=d['type_fingerprint']<2**64
contracts=parsed['CONTRACT'];body_bindings=[]
assert {d['name'] for _,d in contracts if d['material_kind']=='public'}==set(material['public_definition_names'])
assert collections.Counter(d['material_kind'] for _,d in contracts)=={'public':19,'named_private':10,'instance':5}
for r,d in contracts:
    ar,ad=ax[d['name']]
    assert d['module']==ad['module'] and d['private']==ad['private'] and d['type_fingerprint']==ad['type_fingerprint']
    assert d['body'] and isinstance(d['body_fingerprint'],int) and 0<=d['body_fingerprint']<2**64
    if d['material_kind']=='public':
        assert ad['kind']=='definition' and not d['private'] and d['name'] in pub
        source_rows=[x for x in inv['material_public_definitions_and_structure'] if x['name']==d['name']]
    elif d['material_kind']=='named_private':
        wanted=[w for w in material['named_private_definitions'] if w['owner']==d['module'] and d['name'].endswith('.'+w['name'])]
        assert len(wanted)==1 and d['private'] and ad['kind']=='definition'
        source_rows=[x for x in inv['material_private_definitions'] if x['module']==d['module'] and x['logical_source_name']==wanted[0]['name']]
    else:
        wanted=[w for w in material['anonymous_instances'] if w['owner']==d['module'] and w['class_name']==d['instance_class']]
        assert len(wanted)==1 and d['private']==wanted[0]['must_be_private'] and ad['kind']==wanted[0]['kind']
        source_rows=[x for x in inv['material_private_definitions']+inv['material_local_instances'] if x['module']==d['module'] and x['kind']=='instance' and re.search(r':\s*'+re.escape(d['instance_class'])+r'\b',x['full_source_declaration'])]
    assert len(source_rows)==1
    sr=source_rows[0]
    assert sr['source_blob']==owners[d['module']]['sha'] and sha(sr['full_source_declaration'])==sr['full_source_declaration_sha256']
    body_bindings.append({'name':d['name'],'module':d['module'],'source_blob':owners[d['module']]['sha'],'source_line':sr['line'],'source_full_declaration_sha256':sr['full_source_declaration_sha256'],'raw_line':r['line'],'actual_origin_line':ar['line'],'role':d['material_kind'],'kind':ad['kind'],'private':d['private'],'type_sha256':sha(ad['type']),'type_fingerprint':str(d['type_fingerprint']),'body_sha256':sha(d['body']),'body_fingerprint':str(d['body_fingerprint'])})
assert collections.Counter(x['kind'] for x in body_bindings)=={'definition':31,'theorem':3}
generated=[]
for e in material['generated_state_members']:
    r,d=ax[e['name']]
    assert d['module']==e['owner'] and d['kind']==e['kind']
    generated.append({'name':d['name'],'raw_line':r['line'],'kind':d['kind'],'type_sha256':sha(d['type']),'type_fingerprint':str(d['type_fingerprint'])})
assert len(generated)==20
origin_summaries=[]
for r,d in parsed['ORIGIN']:
    rows=[v for _,v in parsed['AXIOMS'] if v['module']==d['module']]
    req=[v for v in rows if v['required_public']]
    expected_count={'declarations':len(rows),'private':sum(v['private'] for v in rows),'exported':sum(v['exported'] for v in rows),'required_public':len(req),'required_theorems':sum(v['kind']=='theorem' for v in req),'required_definitions':sum(v['kind']=='definition' for v in req),'required_inductives':sum(v['kind']=='inductive' for v in req)}
    assert all(d[k]==v for k,v in expected_count.items())
    assert set(d['distinct_axioms'])==set().union(*(set(v['axioms']) for v in rows))
    origin_summaries.append({'line':r['line'],**d})
assert {x['module'] for x in origin_summaries}==set(owners)
total=parsed['TOTAL'][0][1]
assert total['declarations']==1250 and total['private']==937 and total['exported']==322
assert total['required_public']==138 and total['required_theorems']==118 and total['required_definitions']==19 and total['required_inductives']==1
assert total['modules']==45 and set(total['distinct_axioms'])==set(total['allowed_axioms'])==std
overlap=sum(d['private'] and d['exported'] for _,d in parsed['AXIOMS'])
assert overlap==9
extra=[(r,d) for r,d in parsed['AXIOMS'] if not d['required_public']]
groups={}
for r,d in extra:groups.setdefault(d['type'],[]).append((r,d))
assert len(extra)==1112 and len(groups)==265
own_seen=set(json.loads((P/'groups-viewed.json').read_text()))
claims_seen=set(json.loads((P/'claims-groups-viewed.json').read_text()))
assert set(range(133))<=own_seen and set(range(133,265))<=claims_seen
assert set(json.loads((P/'public-viewed.json').read_text()))==set(range(138))
peer_path=ROOT/'recovery/forest-I18-independent/remaining-origin-groups-133-264-local.json'
peer_bytes=peer_path.read_bytes()
assert sha(peer_bytes)=='270184d2d559f7026e626a42798870303915da28fe7a4c49cd2a0fb0a14ebf30'
peer_groups=json.loads(peer_bytes);assert len(peer_groups)==132
group_list=list(groups.items())
for p in peer_groups:
    t,members=group_list[p['index']]
    assert p['type_sha256']==sha(t) and p['type_utf8_bytes']==len(t.encode()) and p['count']==len(members)
    wanted=[{'name':d['name'],'module':d['module'],'kind':d['kind'],'private':d['private'],'exported':d['exported'],'raw_line':r['line'],'exact_json_sha256':sha(r['json'])} for r,d in members]
    assert p['members']==wanted
type_groups=[]
for i,(t,members) in enumerate(groups.items()):
    type_groups.append({'index':i,'type_sha256':sha(t),'count':len(members),'kinds':sorted({d['kind'] for _,d in members}),'private':sum(d['private'] for _,d in members),'exported':sum(d['exported'] for _,d in members),'complete_type_read':True,'reader':'paper_audit' if i<133 else 'claims_audit','member_names_sha256':sha('\n'.join(sorted(d['name'] for _,d in members)))})
packet=(ROOT/'build-environment-recovery/forest-5821c1-public-material.jsonl').read_bytes()
assert sha(packet)=='e534a9b5ea0feff175eff0856571a6d12716036cf5daba8d7b5573ec5c8035ae' and len(packet)==475061
pp=[json.loads(x) for x in packet.decode().splitlines()];subset=[r for r in records if r['kind'] in ['PUBLIC','CONTRACT']]
assert len(pp)==len(subset)==172
for p,r in zip(pp,subset):
    assert p['kind']==r['kind'] and p['line']==r['line'] and p['value']==json.loads(r['json'],parse_int=str,parse_float=str)
def rd(rs):return sha('\n'.join(r['kind']+' '+r['json'] for r in rs))
assert rd(records)=='fc16ddc049e8eb5aed89df31a22e330883c90997acd286f0a1a2990e82318fb4'
assert rd(subset)=='01ca89846a5399e34190f8db35320d54fd8f198e1cb82717a4caea2eb5c84a3f'
shared_bytes=(ROOT/'recovery/held-publication-i17-topology3/shared-forest-25.json').read_bytes()
assert sha(shared_bytes)=='442cff88e2c88d8e6578cfb9d936284489c57342b745448eb8eeaaa1a04985f9'
shared=json.loads(shared_bytes);assert len(shared)==25
for d in shared:
    assert d['blob_sha']==owners[d['module']]['sha'] and d['all_three_current_trees_equal_executed_T3']
    assert plan['source_sha256'][d['module']]==owners[d['module']]['source_sha256']
out={'schema':'moving-forest45-I18-actual-compiled-semantic-review-v1','verdict':'PASS','scope':'Actual I18 moving-stage full compiled contract/material/origin review. Final combined original-action semantic seal is a separate bound report; no publication or status is changed.','execution':{'source':plan['source_commit'],'tree':'e70161bf614b4220774072f344e9be9b2afaba9d','run':48880586750,'job':150320775193,'attempt':1,'conclusion':'success'},'bindings':{'inventory_sha256':sha(ib),'inventory_utf8_bytes':len(ib),'implementation_bytes':506751,'control_binding':'780a5577feb738c9e44afd9486177e7c504a849b','audit_blob':git(audit),'audit_sha256':sha(audit),'material_blob':git(mb),'primary_validator':'b118ac184b27a8c32d7b8d362245ab50505bdbff','independent_validator':'98214d41c6c68ab73016e143081db5012bbcd2d9','canonical_manifest':'a438a68ed0376178dffc36af75867dd8ecf41192','raw_sha256':sha(raw),'raw_utf8_bytes':len(raw),'raw_utf16_units':len(u16)//2,'packet_sha256':sha(packet),'packet_utf8_bytes':len(packet)},'receipts':{'root_structural':'c5fd34bed5817bd302492bf2078dca377b4806de','builder_execution':'f83188318625f18f78ca911aad9c63892ede1c7a','primary':'21b228ef5181125be823662f325b2ac82eb09765'},'actual_phase':{'strict_start':3937,'first_record':4140,'last_record':5607,'records':dict(counts),'fresh_commands':fresh,'all_record_digest':rd(records),'public_material_digest':rd(subset),'digest_serialization':'kind + ASCII space + literal original JSON payload, joined LF without final LF'},'checks':{'all23_canonical_parts_hash_to_complete_direct_raw':True,'all45_inventory_source_SHA256s_equal_actual_plan':True,'actual_audit_source_hash_equal_plan':True,'all138_public_types_equal_actual_origin_types_and_fingerprints':True,'all34_complete_material_values_and_origin_types_read':True,'all5_instance_kinds_and_exact_values_retained':True,'all20_required_generated_state_members_match':True,'all1250_actual_origin_rows_and45_summaries_recomputed':True,'all172_packet_values_equal_lossless_literal_raw_JSON':True,'all_numeric_tokens_preserved_without_IEEE754_rounding':True,'all_recursive_axioms_subset_Std3':True,'actual_T3_25_shared_forest_dependencies_equal_this_accepted_execution':True},'public_types':public_bindings,'material_values':body_bindings,'generated_state_members':generated,'other_actual_type_groups':type_groups,'origin_summaries':origin_summaries,'totals':{'declarations':1250,'actual_kind_counts':dict(collections.Counter(d['kind'] for _,d in parsed['AXIOMS'])),'private':937,'exported':322,'private_exported_overlap':overlap,'required_public':138,'required_theorems':118,'required_definitions':19,'required_inductives':1,'nonrequired_declarations':1112,'nonrequired_exact_type_groups':265,'nonrequired_exported':sum(d['exported'] for _,d in extra),'material_definitions':31,'material_theorem_values':3,'allowed_axioms':sorted(std)},'review_coverage':{'all138_public_types':'paper_audit','all34_material_bodies':'paper_audit; independently also claims_audit','other_exact_type_groups_0_through_132':'paper_audit','other_exact_type_groups_133_through_264':'claims_audit','display_method':'Full literal types retained in canonical raw. Review display reuses only checked identical prefixes/types and reversible namespace abbreviations; no semantic fragment is discarded.','body_limit':'Only the34 required material values are inspected as bodies. Other records provide full types and recursive axioms, not all proof bodies.'},'T3_dependency_carry':{'topology_source':'d3015c7d8024c284c9e43da1d27604886feef431','semantic_review':'75db27a1b0fad8fafb3f0c08e820ee20d851d0a1','semantic_machine':'49ec04e5433b0939411b67f8d4efe28205ca1080','known_25_membership_sha256':sha(shared_bytes),'all25_equal_current_accepted_source':True,'new_graph_walk':False},'contract':{'action':'continuation-maps--level-class-conservation','digest':'67fe3bde6087326c6764040af6f4d511a2b8694e94d6c91ec1349f9847465db9','main':'795f192cdcfa3f100692009a84bef56660ba3236','paper':'aeaac336bbbee8f7af13146961d60649dd91ac58','paper_review':'f73c702f7d9e7d9cb05df7a9461941737ef90e88','scope_review':'fcb0bd377bcc18e58639e0562d897d6db15ea111'},'mutations':'Bounded semantic evidence only; no proof/source/branch/workflow/action mutation.'}
out['receipts']['claims_structural_material']='98d2d364de9c5dc2d4510a13d0b28c3b13ab6357'
out['receipts']['claims_structural_material_machine']='96e6b0edd9a14c7ab75a1b0e908c23df5d7796cb'
out['review_coverage']['claims_132_group_exact_membership_sha256']=sha(peer_bytes)
supplement=P/'supplement-bindings.json'
if supplement.exists():out['receipts'].update(json.loads(supplement.read_text()))
(P/'machine.json').write_text(json.dumps(out,ensure_ascii=False,separators=(',',':')))
print(json.dumps({'verdict':out['verdict'],'records':dict(counts),'groups':len(groups),'machine_bytes':len((P/'machine.json').read_bytes()),'machine_sha256':sha((P/'machine.json').read_bytes())},indent=2))
