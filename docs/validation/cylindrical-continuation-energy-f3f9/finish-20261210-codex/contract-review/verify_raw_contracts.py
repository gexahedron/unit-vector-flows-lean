#!/usr/bin/env python3
"""Independent read-only raw-DAG checks of the two final actual theorem contracts."""
import functools
import gzip
import hashlib
import json
from pathlib import Path

REPO=Path('/Users/n.ulyanov/.codex/worktrees/finish-cylindrical-energy-20261210/unit-vector-flows-lean')
BASE=REPO/'docs/validation/cylindrical-continuation-energy-f3f9'
OUT=Path('/private/tmp/jain-energy229-finish/contract-review')
acc=json.loads((BASE/'actual-full-contract-acceptance-a28.json').read_text())
bindings={}
for section in ('reviews','evidence_bindings'):
    for path, meta in acc[section].items():
        blob=(REPO/path).read_bytes()
        bindings[path]={'bytes':len(blob),'sha256':hashlib.sha256(blob).hexdigest(),
                        'matches':len(blob)==meta['bytes'] and hashlib.sha256(blob).hexdigest()==meta['sha256']}
assert all(x['matches'] for x in bindings.values())
audit=gzip.decompress((BASE/'run-48502473923/audit-review/audit.log.gz').read_bytes())
types=[json.loads(s) for s in gzip.decompress((BASE/'run-48502473923/audit-review/complete-types.jsonl.gz').read_bytes()).splitlines()]
nodes={}; axioms=[]
for line in audit.splitlines():
    marker,_,payload=line.partition(b' ')
    if marker==b'CYLINDRICAL_CONTINUATION_ENERGY_EXPR_NODE':
        row=json.loads(payload); assert row['id'] not in nodes; nodes[row['id']]=row
    elif marker==b'CYLINDRICAL_CONTINUATION_ENERGY_AXIOMS': axioms.append(json.loads(payload))
assert len(nodes)==45842 and len(axioms)==len(types)==244
assert all(not x['unsafe'] and not x['partial'] and x['kind']!='axiom' and
           set(x['axioms'])<={'Quot.sound','Classical.choice','propext'} for x in axioms)
assert {x['name'] for x in axioms}=={x['name'] for x in types}

def name(x):
    if x[0]=='anonymous': return ''
    p=name(x[1]); return (p+'.' if p else '')+str(x[2])
def spine(i):
    args=[]
    while nodes[i]['ctor']=='app': args.append(nodes[i]['arg']);i=nodes[i]['fn']
    return i,list(reversed(args))
def head(i):
    h,_=spine(i); n=nodes[h]
    return name(n['name']) if n['ctor']=='const' else n['ctor']
def args_of(i,expected):
    assert head(i)==expected,(i,head(i),expected)
    return spine(i)[1]
def binders(i):
    out=[]
    while nodes[i]['ctor']=='forallE':
        n=nodes[i];out.append({'name':name(n['name']),'type_root':n['type'],'type_head':head(n['type'])});i=n['body']
    return out,i

@functools.lru_cache(None)
def normalized_inner(i,depth,local_depth):
    n=nodes[i];c=n['ctor']
    if c=='bvar':
        idx=int(n['index'])
        return ('local_binder',idx) if idx < local_depth else ('outer_binder_level',depth-1-(idx-local_depth))
    if c=='app': return (c,normalized_inner(n['fn'],depth,local_depth),normalized_inner(n['arg'],depth,local_depth))
    if c in ('lam','forallE'):
        return (c,n['binder_info'],normalized_inner(n['type'],depth,local_depth),normalized_inner(n['body'],depth,local_depth+1))
    if c=='letE':
        return (c,normalized_inner(n['type'],depth,local_depth),normalized_inner(n['value'],depth,local_depth),normalized_inner(n['body'],depth,local_depth+1))
    return tuple((k,json.dumps(v,sort_keys=True)) for k,v in sorted(n.items()) if k not in ('id',))
def normalized(i,depth): return normalized_inner(i,depth,0)
def same(a,da,b,db): return normalized(a,da)==normalized(b,db)
def digest(i,depth): return hashlib.sha256(repr(normalized(i,depth)).encode()).hexdigest()

results=[]
for short in ('exists_common_cylindrical_continuation_energy_bound','exists_selected_cylindrical_continuation_energy_bound'):
    row=next(x for x in types if x['name'].endswith('.'+short))
    assert row['required_public'] and row['exported'] and not row['private'] and row['kind']=='theorem'
    outer,conclusion=binders(row['type_expr']['root'])
    assert len(outer)==(32 if short.startswith('exists_common') else 30)
    # All hypotheses are outside the existential constant; inspect every outer head.
    assert [x['name'] for x in outer][-8:] == (['hWeight','he','K','selectedParameter','rOne','rRelative','hrOne','hrRelative'] if short.startswith('exists_common') else ['aL','δ','hWeight','he','K','selectedParameter','r','hr'])
    eargs=args_of(conclusion,'Exists'); assert len(eargs)==2 and head(eargs[0])=='Real'
    clam=nodes[eargs[1]];assert clam['ctor']=='lam' and name(clam['name'])=='C'
    parts=args_of(clam['body'],'And'); assert len(parts)==2
    nonneg=args_of(parts[0],'LE.le'); assert head(nonneg[-1])=='bvar'
    branches=args_of(parts[1],'And'); assert len(branches)==2
    reviewed=[]
    for kind,branch in zip(('one_way','round_trip'),branches):
        bs,cmp=binders(branch);depth=len(outer)+1+len(bs)
        expected=['forward','input','output']+(['T','hT','c'] if kind=='round_trip' else ([] if short.startswith('exists_selected') else ['c']))
        assert [x['name'] for x in bs[:len(expected)]]==expected
        assert len(bs)==(8 if kind=='round_trip' else (4 if short.startswith('exists_selected') else 6))
        assert bs[-1]['name']=='u' and bs[-1]['type_head']=='JainFirst.Floer.ContinuationStrip'
        if kind=='round_trip':
            hT=next(x for x in bs if x['name']=='hT')
            htargs=args_of(hT['type_root'],'LE.le')
            assert nodes[htargs[-1]]['ctor']=='bvar' and int(nodes[htargs[-1]]['index'])==0
        le=args_of(cmp,'LE.le');energy=le[-2]
        ea=args_of(energy,'JainFirst.Floer.ContinuationStrip.energy');assert len(ea)==17
        plus=args_of(le[-1],'HAdd.hAdd');coef,C=plus[-2:]
        assert nodes[C]['ctor']=='bvar' and depth-1-int(nodes[C]['index'])==len(outer)
        mul=args_of(coef,'HMul.hMul');twopi,cast=mul[-2:]
        mul2=args_of(twopi,'HMul.hMul');two,pi=mul2[-2:]
        assert head(pi)=='Real.pi'
        ofnat=args_of(two,'OfNat.ofNat');n=nodes[ofnat[1]]
        assert n['ctor']=='lit' and n['literal']==['natVal','2'],n
        castargs=args_of(cast,'Int.cast');sumargs=args_of(castargs[-1],'Finset.sum')
        assert head(sumargs[-2])=='Finset.univ'
        summand=nodes[sumargs[-1]];assert summand['ctor']=='lam'
        summandargs=args_of(summand['body'],'DFunLike.coe')
        assert nodes[summandargs[-1]]['ctor']=='bvar' and int(nodes[summandargs[-1]]['index'])==0
        cls=summandargs[-2]; ca=args_of(cls,'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass')
        assert len(ca)==18
        assert any(head(x)=='JainFirst.Pairwise.NativeCylindricalBroken.Characters.movingEvaluation' for x in summandargs)
        pairs={key:{'energy_root':a,'class_root':b,'equal':same(a,depth,b,depth+1),'normalized_sha256':digest(a,depth)}
               for key,a,b in zip(('datum','lower_track','upper_track','input_path','output_path'),ea[11:16],ca[6:11])}
        assert all(x['equal'] for x in pairs.values())
        assert same(ea[-1],depth,ca[13],depth+1)
        assert nodes[ea[-1]]['ctor']=='bvar' and int(nodes[ea[-1]]['index'])==0
        round_trip={}
        if kind=='round_trip':
            data=args_of(ea[11],'JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData')
            f1,f2,p1,p2,neck,param=data[-6:]
            env_names=[x['name'] for x in outer]+['C']+[x['name'] for x in bs]
            def variable(i,want):
                assert nodes[i]['ctor']=='bvar'
                assert env_names[depth-1-int(nodes[i]['index'])]==want
            fa1=args_of(f1,'JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family.family')
            fa2=args_of(f2,'JainFirst.Pairwise.NativeCylindricalSelectedComparison.Family.family')
            k1,k1a=spine(fa1[-1]);k2,k2a=spine(fa2[-1])
            variable(k1,'K');variable(k2,'K')
            assert len(k1a)==len(k2a)==1
            variable(k1a[0],'forward')
            neg=args_of(k2a[0],'Bool.not');assert len(neg)==1;variable(neg[0],'forward')
            for p,fwd in ((p1,k1a[0]),(p2,k2a[0])):
                ph,pa=spine(p);variable(ph,'selectedParameter')
                assert len(pa)==1 and same(pa[0],depth,fwd,depth)
            variable(neck,'T');variable(param,'c')
            round_trip={'literal_translatedData':True,'same_K':'K forward, K (!forward)',
                        'same_selected_parameters':True,'same_neck_T':True,'same_relative_parameter_c':True}
        reviewed.append({'kind':kind,'binders_after_C':bs,'comparison_root':cmp,'energy_root':energy,
                         'class_root':cls,'same_u':True,'same_C':True,'literal_coefficient':'2 * Real.pi',
                         'degree':'Int.cast (Finset.sum Finset.univ (movingEvaluation actualCollaredClass))',
                         'same_data':pairs,'round_trip':round_trip})
    results.append({'name':row['name'],'root':row['type_expr']['root'],'outer_binders':outer,
                    'existential_constant':'C : Real','branches':reviewed})

result={'schema':'independent-final-actual-contract-dag-check/v1',
        'method':'Read original raw EXPR_NODE records, traverse actual type roots, parse quantifier/Exists/And/LE/energy/degree expression heads, compare full data using binder-level-normalized recursive structure across the summand lambda. No Lean execution.',
        'source_commit':acc['source_commit'],'binding_checks':bindings,'all_recorded_hashes_match':True,
        'all_244_actual_axiom_rows_allowed_safe_total':True,'raw_expression_nodes':len(nodes),'final_actual_contracts':results}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/'raw-contract-check.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'bindings_match':len(bindings),'axiom_rows':len(axioms),'nodes':len(nodes),'final_contracts':[{k:v for k,v in r.items() if k not in ('outer_binders','branches')} for r in results]},indent=2))
