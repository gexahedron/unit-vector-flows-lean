#!/usr/bin/env python3
"""Read-only PR162 audit-transcript reconciliation; never execution acceptance.

The caller supplies the original audit log and byte-pinned audit source.
This program verifies every PUBLIC/AXIOMS/ORIGIN/TOTAL row and emits complete
parsed data. It does not authenticate a producer or inherited namespace,
run Lean, establish a fresh batch, or accept a mathematical contract.
"""
from __future__ import annotations
import argparse
import collections
from copy import deepcopy
import hashlib
import json
from pathlib import Path
import re

PREFIX = 'JainFirst.Unconditional.NativeTrineIndexTwoBreaking.'
AUDIT_SHA256 = '0e7f0f6724a53c7e21e8deb6fa7b75810217f6aed5e4488ddeea93efdf851842'
STD3 = {'propext', 'Classical.choice', 'Quot.sound'}
MARKER = 'TRINE_INDEX_TWO_BREAKING_'
SHORT = {
    'Input': {'RetainedInput': 'inductive'},
    'Check': {'Check.original_action_expanded': 'theorem', 'Check.original_selector_retains_fixed_input': 'theorem'},
    'Isolation': {'isolated_of_actualIndex_one': 'theorem'},
    'Profiles': {'local_index_eq_of_certified': 'theorem', 'source_energy_and_nonstationarity': 'theorem',
        'selected_family_nonempty': 'theorem', 'ProfileAccounting': 'inductive',
        'selected_profile_accounting': 'theorem', 'ProfileAccounting.index_two_of_one': 'theorem',
        'ProfileAccounting.index_one_of_two': 'theorem'},
    'Breaking': {'SelectedBreaking': 'inductive', 'SelectedBreaking.toBrokenStrip': 'definition',
        'SelectedBreaking.converges': 'theorem', 'SelectedBreaking.energy_eq': 'theorem',
        'SelectedBreaking.full_index_two_of_one': 'theorem', 'SelectedBreaking.full_index_one_of_two': 'theorem',
        'exists_selectedBreaking': 'theorem', 'exists_same_profile_brokenStrip': 'theorem'},
}
EXPECTED = {PREFIX+name: {'module': PREFIX+owner, 'kind': kind}
    for owner, heads in SHORT.items() for name, kind in heads.items()}
OWNERS = {PREFIX+owner for owner in SHORT}
KINDS = {'axiom', 'definition', 'theorem', 'opaque', 'quotient', 'inductive', 'constructor', 'recursor'}
PUBLIC_KEYS = {'name','module','kind','level_parameters','type_fingerprint','type'}
AXIOM_KEYS = {'name','module','kind','private','exported','required_public','type_fingerprint','axioms'}
ORIGIN_KEYS = {'module','declarations','private','exported','required_public','required_theorems',
    'required_definitions','required_inductives','distinct_axioms'}
TOTAL_KEYS = (ORIGIN_KEYS-{'module'}) | {'modules','allowed_axioms'}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def loads(raw):
    def unique(pairs):
        value = {}
        for k, v in pairs:
            require(k not in value, 'Duplicate JSON key: '+k)
            value[k] = v
        return value
    def invalid(value):
        raise ValueError('Nonfinite JSON number: '+value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)

def nat(value):
    return type(value) is int and value >= 0

def names(value):
    return isinstance(value, list) and all(isinstance(x, str) and x for x in value) and len(value)==len(set(value))

def parse_events(raw):
    events=[]
    for number,line in enumerate(raw.decode('utf-8').splitlines(),1):
        if not line.strip():
            continue
        match=re.fullmatch(re.escape(MARKER)+r'(PUBLIC|AXIOMS|ORIGIN|TOTAL) (.+)',line)
        require(match is not None, 'Unrecognized raw log line '+str(number))
        events.append((match[1],loads(match[2])))
    return events

def verify(log_raw, audit_raw):
    require(sha(audit_raw)==AUDIT_SHA256,'Audit source differs from pinned proof source')
    triples=re.findall(r'\(`([^`\s,]+),\s*`([^`\s,]+),\s*"(definition|theorem|inductive)"\)',audit_raw.decode())
    require(len(triples)==19 and len({n for n,_,_ in triples})==19,'Pinned source public inventory parse failed')
    require({n:{'module':o,'kind':k} for n,o,k in triples}==EXPECTED,'Source public inventory differs')
    events=parse_events(log_raw)
    rows=collections.defaultdict(list)
    for kind,row in events:
        require(isinstance(row,dict),'Non-object audit row')
        rows[kind].append(row)
    public=rows['PUBLIC']; axioms=rows['AXIOMS']; origins=rows['ORIGIN']; totals=rows['TOTAL']
    require(len(public)==19 and len(origins)==5 and len(totals)==1,'Public/origin/total row count differs')
    require(len(axioms)>0,'Empty declaration transcript')
    require(all(set(r)==PUBLIC_KEYS for r in public),'PUBLIC schema differs')
    require(all(set(r)==AXIOM_KEYS for r in axioms),'AXIOMS schema differs')
    require(all(set(r)==ORIGIN_KEYS for r in origins),'ORIGIN schema differs')
    total=totals[0]
    require(set(total)==TOTAL_KEYS,'TOTAL schema differs')
    require(len({r['name'] for r in public})==len(public),'Duplicate PUBLIC name')
    require(len({r['name'] for r in axioms})==len(axioms),'Duplicate declaration name')
    require(len({r['module'] for r in origins})==5,'Duplicate ORIGIN module')
    require({r['module'] for r in origins}=={r['module'] for r in axioms}==OWNERS,'Actual implementation origin set differs')
    pub={r['name']:r for r in public}; by_name={r['name']:r for r in axioms}
    require(set(pub)=={r['name'] for r in axioms if r['required_public']}==set(EXPECTED),'Required public head set differs')
    for row in axioms:
        require(isinstance(row['name'],str) and row['name'],'Invalid declaration name')
        require(row['kind'] in KINDS,'Unknown declaration kind')
        require(all(type(row[k]) is bool for k in ['private','exported','required_public']),'Non-boolean declaration flags')
        require(nat(row['type_fingerprint']) and row['type_fingerprint']<2**64,'Invalid declaration type fingerprint')
        require(names(row['axioms']) and set(row['axioms'])<=STD3,'Unexpected or repeated recursive axiom')
    for row in public:
        expected=EXPECTED[row['name']]; actual=by_name[row['name']]
        require(row['module']==actual['module']==expected['module'],'Required public actual owner differs')
        require(row['kind']==actual['kind']==expected['kind'],'Required public declaration kind differs')
        require(actual['exported'] and not actual['private'],'Required head is not public/nonprivate')
        require(nat(row['type_fingerprint']) and row['type_fingerprint']==actual['type_fingerprint'],'PUBLIC/AXIOMS type fingerprint differs')
        require(isinstance(row['type'],str) and row['type'].strip(),'Missing pretty public type view')
        require(isinstance(row['level_parameters'],list) and all(isinstance(x,str) for x in row['level_parameters']),'Invalid level-parameter view')
    for origin in origins:
        selected=[r for r in axioms if r['module']==origin['module']]
        required=[e for e in EXPECTED.values() if e['module']==origin['module']]
        require(all(nat(origin[k]) for k in ORIGIN_KEYS-{'module','distinct_axioms'}),'Invalid ORIGIN count')
        require(origin['declarations']==len(selected),'ORIGIN declaration count differs')
        for key in ['private','exported','required_public']:
            require(origin[key]==sum(r[key] for r in selected),'ORIGIN '+key+' count differs')
        require(origin['required_public']==len(required),'ORIGIN required count differs')
        for key,kind in [('required_theorems','theorem'),('required_definitions','definition'),('required_inductives','inductive')]:
            require(origin[key]==sum(e['kind']==kind for e in required),'ORIGIN '+key+' differs')
        observed=set().union(*(set(r['axioms']) for r in selected))
        require(names(origin['distinct_axioms']) and set(origin['distinct_axioms'])==observed,'ORIGIN axiom union differs')
    require(all(nat(total[k]) for k in TOTAL_KEYS-{'allowed_axioms','distinct_axioms'}),'Invalid TOTAL count')
    require(total['modules']==5 and total['declarations']==len(axioms),'TOTAL module/declaration count differs')
    for key in ['private','exported','required_public']:
        require(total[key]==sum(r[key] for r in axioms),'TOTAL '+key+' count differs')
    require(total['required_public']==19 and total['required_theorems']==15
            and total['required_definitions']==1 and total['required_inductives']==3,'TOTAL required-kind counts differ')
    require(names(total['allowed_axioms']) and set(total['allowed_axioms'])==STD3,'Allowed recursive axiom set differs')
    require(names(total['distinct_axioms']) and set(total['distinct_axioms'])==set().union(*(set(r['axioms']) for r in axioms)),'TOTAL recursive axiom union differs')
    return {'schema':'trine-index-two-independent-transcript-reconciliation/v1',
        'decision':'TRANSCRIPT_RECONCILED_EXECUTION_QUALIFICATION_NOT_CHECKED',
        'action':'ordinary-low-dimensional-compactification--trine-index-two-breaking',
        'audit_source_sha256':sha(audit_raw),'raw_log_sha256':sha(log_raw),'raw_log_bytes':len(log_raw),
        'all_nonempty_raw_lines_recognized':True,'public_rows':len(public),'axiom_rows':len(axioms),
        'origin_rows':len(origins),'total_rows':1,'required_public_heads':EXPECTED,
        'declaration_kind_counts':dict(collections.Counter(r['kind'] for r in axioms)),
        'type_display':{'pretty_views':len(public),'views_with_explicit_ellipsis':sum('⋯' in r['type'] for r in public),
            'public_and_actual_origin_fingerprints_match':True,'lossless_kernel_type_dump':False,
            'note':'Structural type fingerprints reconcile only within this environment; pretty views may abbreviate. Closed-type checking is performed by the pinned audit source. Mathematical interpretation and complete source signatures are a separate review.'},
        'public':public,'declarations':axioms,'origins':origins,'total':total,
        'limits':['No producer identity, strict fresh receipts, inherited namespace or artifact admission was verified by this transcript-only program.',
            'Counts come from this executed transcript and are not assumed equal to a native diagnostic.',
            'This result alone grants no compiler, mathematical, artifact, blueprint or publication acceptance.']}

def render(events):
    return ''.join(MARKER+k+' '+json.dumps(v,ensure_ascii=False,separators=(',',':'))+'\n' for k,v in events).encode()

def self_test(log_raw,audit_raw):
    original=parse_events(log_raw); cases=[]
    def change(label,edit):
        mutated=deepcopy(original); edit(mutated); cases.append((label,render(mutated)))
    change('missing_public_row',lambda e:e.pop(next(i for i,(k,_) in enumerate(e) if k=='PUBLIC')))
    change('missing_private_generated_row',lambda e:e.pop(next(i for i,(k,v) in enumerate(e) if k=='AXIOMS' and v['private'])))
    change('duplicate_declaration_row',lambda e:e.append(deepcopy(next(x for x in e if x[0]=='AXIOMS'))))
    change('unexpected_sorry_axiom',lambda e:next(v for k,v in e if k=='AXIOMS')['axioms'].append('sorryAx'))
    change('wrong_required_inductive_kind',lambda e:next(v for k,v in e if k=='AXIOMS' and v['required_public'] and v['kind']=='inductive').update(kind='theorem'))
    change('required_not_exported',lambda e:next(v for k,v in e if k=='AXIOMS' and v['required_public']).update(exported=False))
    change('required_private',lambda e:next(v for k,v in e if k=='AXIOMS' and v['required_public']).update(private=True))
    change('type_fingerprint_mismatch',lambda e:next(v for k,v in e if k=='PUBLIC').update(type_fingerprint=0))
    change('wrong_origin_private_count',lambda e:next(v for k,v in e if k=='ORIGIN').update(private=999))
    change('wrong_total_required_count',lambda e:next(v for k,v in e if k=='TOTAL').update(required_public=18))
    change('unknown_origin',lambda e:next(v for k,v in e if k=='ORIGIN').update(module=PREFIX+'Unlisted'))
    cases.append(('unrecognized_error_line',log_raw+b'error: unrecorded failure\n'))
    first=json.dumps(next(v for k,v in original if k=='TOTAL'),ensure_ascii=False,separators=(',',':'))
    cases.append(('duplicate_json_key',log_raw+(MARKER+'TOTAL '+first[:-1]+',"modules":5}\n').encode()))
    for label,mutated in cases:
        try: verify(mutated,audit_raw)
        except (ValueError,KeyError,TypeError): pass
        else: raise ValueError('Negative fixture was accepted: '+label)
    verify(log_raw,audit_raw)
    return {'positive_original_transcript_passed':True,'negative_mutations_rejected':len(cases),'cases':[label for label,_ in cases]}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--log',required=True,type=Path);p.add_argument('--audit-source',required=True,type=Path)
    p.add_argument('--native-summary',type=Path);p.add_argument('--self-test',action='store_true');p.add_argument('--output',type=Path)
    args=p.parse_args();log_raw=args.log.read_bytes();audit_raw=args.audit_source.read_bytes();result=verify(log_raw,audit_raw)
    if args.native_summary:
        s=loads(args.native_summary.read_bytes());require(s['audit']==result['total'],'Native diagnostic summary differs from raw transcript')
        matched=[r for r in s['records'] if r['module']==PREFIX+'Audit' and r['source_sha256']==AUDIT_SHA256 and r['log_sha256']==sha(log_raw)]
        require(matched,'No matching native diagnostic audit receipt')
        result['native_diagnostic_context']={'summary_sha256':sha(args.native_summary.read_bytes()),'same_fresh_batch':s.get('same_fresh_batch'),
            'acceptance':s.get('acceptance'),'matching_audit_receipts':len(matched),'qualification':'DIAGNOSTIC_EXPECTATION_ONLY_NOT_ACCEPTANCE'}
    if args.self_test:result['parser_self_test']=self_test(log_raw,audit_raw)
    output=(json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode()
    if args.output:args.output.write_bytes(output)
    else:print(output.decode(),end='')

if __name__=='__main__':main()
