#!/usr/bin/env python3
"""Read-only verification of a completed fresh common gate and real audit log.

Reconstructed after host replacement. This script has not accepted any run.
It preserves the plan's recorded commit and separately binds all five source
snapshots to an explicit durable commit. No Lean compilation is performed.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

P = 'JainFirst.Unconditional.ContinuationBreakingValueUniqueness'
OWNED = {P + '.' + n for n in ('Core','Family','Classes','Paper','Audit')}
ORIGINS = OWNED - {P + '.Audit'}
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
FACETS = {'.olean','.olean.private','.olean.server','.ilean','.ir','.ir.sig'}
ALLOWED = {'propext','Classical.choice','Quot.sound'}
DATA = {P+'.SuppliedCorrections.'+n for n in
        ('threshold','inverseBound','phase','inverse','correction','normBound')}
PROOFS = {P+'.SuppliedCorrections.'+n for n in
          ('start_le','inverseBound_pos','derivative_comp_inverse','norm_inverse_le',
           'inverse_range','correction_range','correction_zero','normBound_tendsto',
           'correction_norm_le')}
FIELDS = DATA | PROOFS

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):
            h.update(b)
    return h.hexdigest()

def read(path):
    return json.loads(Path(path).read_text())

def named(rows, what):
    out={r['name']:r for r in rows}
    require(len(out)==len(rows),'Duplicate '+what)
    return out

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--repo',type=Path,required=True)
    p.add_argument('--run',type=Path,required=True)
    p.add_argument('--source-commit',required=True)
    p.add_argument('--output',type=Path,required=True)
    args=p.parse_args()
    repo,run=args.repo.resolve(),args.run.resolve()
    plan=read(run/'plan.json')
    execution=read(run/'execution.json')
    receipts=read(run/'strict-results.json')
    inherited=read(run/'strict-inherited.json')
    require(execution['exit_code']==0,'Common fresh checker did not pass')
    require(plan['action']=='continuation-maps--breaking-value-uniqueness','Wrong action')
    require(set(plan['roots'])==OWNED and len(plan['roots'])==5,'Wrong owned-root set')
    require(plan['audits']==[P+'.Audit'],'Wrong audit root')
    require(not plan['whole_project'],'Unexpected whole-project scope')
    require(inherited['inputs_stable'] is True,'Inherited bytes changed')
    require(set(inherited['owned_roots'])==OWNED,'Wrong inherited-root exclusion')
    stems={Path(*n.split('.')) for n in OWNED}
    for name in inherited['borrowed']:
        rel=Path(name).relative_to(run/'strict')
        require(not any(rel.parent==s.parent and rel.name.startswith(s.name+'.') for s in stems),
                'Owned cached output was inherited: '+name)
    records={r['module']:r for r in receipts['records']}
    require(set(records)==OWNED and len(receipts['records'])==5,'Wrong completed-root set')
    checked_imports={}
    roots={}
    for name,rec in records.items():
        require(rec['status']=='passed' and rec['exit_code']==0,'Failed root '+name)
        require(rec['inputs_stable'] is True,'Changed root inputs '+name)
        require(rec['compiler_sha256']==COMPILER,'Wrong compiler identity')
        cmd=rec['compiler_command']
        require('-DwarningAsError=true' in cmd and '-j1' in cmd and '-M4096' in cmd,
                'Wrong strict compiler options')
        require(sha(cmd[0])==COMPILER,'Compiler bytes changed')
        rel=Path(*name.split('.')).with_suffix('.lean')
        expected=plan['source_sha256'][name]
        require(rec['source_sha256']==expected,'Receipt/source mismatch')
        require(sha(run/'source'/rel)==expected,'Snapshot/source mismatch')
        require(sha(repo/rel)==expected,'Current source differs from checked source')
        committed=subprocess.check_output(['git','show',args.source_commit+':'+rel.as_posix()],cwd=repo)
        require(hashlib.sha256(committed).hexdigest()==expected,'Commit/source mismatch '+name)
        log=run/'logs'/(name+'.log')
        require(sha(log)==rec['log_sha256'],'Changed compiler log')
        stem=Path('strict')/Path(*name.split('.'))
        outputs=rec['outputs_sha256']
        require(set(outputs)=={str(stem)+s for s in FACETS},'Wrong fresh output facets')
        for path,digest in outputs.items():
            require(sha(run/path)==digest,'Changed fresh output '+path)
        for path,digest in rec['imports_sha256'].items():
            if path in checked_imports:
                require(checked_imports[path]==digest,'Inconsistent imported digest')
                continue
            actual=Path(path)
            if not actual.exists():
                require(path in inherited['borrowed'],'Missing unrecorded import '+path)
                borrowed=inherited['borrowed'][path]
                require(borrowed['sha256']==digest,'Wrong borrowed import identity')
                actual=Path(borrowed['source'])
            require(sha(actual)==digest,'Changed imported artifact '+str(actual))
            checked_imports[path]=digest
        roots[name]={'source_sha256':expected,'log_sha256':rec['log_sha256'],
                     'output_facets':len(outputs),'elapsed_seconds':rec['elapsed_seconds']}
    audit_log=run/'logs'/(P+'.Audit.log')
    groups={k:[] for k in ('AXIOMS','PUBLIC','DEFINITION','PROJECTION_PROOF','ORIGIN','TOTAL')}
    marker='CONTINUATION_VALUE_UNIQUENESS_'
    # Validate semantic rows immediately; retain only metadata/digests, not
    # huge raw expression strings. The complete original log remains intact.
    with audit_log.open() as stream:
        for line in stream:
            if marker not in line:
                continue
            label,payload=line.split(marker,1)[1].split(' ',1)
            require(label in groups,'Unexpected audit row kind '+label)
            row=json.loads(payload)
            fields=()
            if label=='PUBLIC':
                require(row['type'] and row['type_expr'] and '⋯' not in row['type'],
                        'Truncated public type')
                fields=('type','type_expr')
            elif label in {'DEFINITION','PROJECTION_PROOF'}:
                require(row['body'] and row['body_expr'] and '⋯' not in row['body'],
                        'Truncated semantic body')
                fields=('body','body_expr')
            for field in fields:
                value=row.pop(field).encode()
                row[field+'_bytes']=len(value)
                row[field+'_sha256']=hashlib.sha256(value).hexdigest()
            groups[label].append(row)
    require(len(groups['TOTAL'])==1,'Missing or repeated audit total')
    total=groups['TOTAL'][0]
    axioms=named(groups['AXIOMS'],'axiom declarations')
    public=named(groups['PUBLIC'],'public types')
    definitions=named(groups['DEFINITION'],'definition bodies')
    proof_bodies=named(groups['PROJECTION_PROOF'],'proof projection bodies')
    origins={r['module']:r for r in groups['ORIGIN']}
    require(set(origins)==ORIGINS and len(groups['ORIGIN'])==4,'Wrong actual origins')
    require(set(public)=={n for n,r in axioms.items() if r['exported']},'Public type coverage mismatch')
    require(set(definitions)=={n for n,r in axioms.items() if r['kind']=='definition'},
            'Definition body coverage mismatch')
    require(set(proof_bodies)==PROOFS,'Wrong proof-projection inventory')
    require({n for n,r in public.items() if r['structure_field']}==FIELDS,'Wrong full field types')
    require({n for n,r in definitions.items() if r['structure_field']}==DATA,'Wrong data bodies')
    require(sum(bool(r['required_public']) for r in public.values())==35,'Wrong public head count')
    require(sum(bool(r['contract']) for r in definitions.values())==11,'Wrong contract count')
    observed=set()
    for name,row in axioms.items():
        require(row['module'] in ORIGINS,'Foreign actual-origin declaration')
        require(set(row['axioms'])<=ALLOWED,'Unexpected recursive axiom '+name)
        observed.update(row['axioms'])
        if name in FIELDS:
            require(row['kind']==('definition' if name in DATA else 'theorem'),'Wrong field kind')
    for owner,row in origins.items():
        members=[r for r in axioms.values() if r['module']==owner]
        require(row['declarations']==len(members),'Wrong origin declaration total')
        require(row['private']==sum(r['private'] for r in members),'Wrong private total')
        require(row['exported']==sum(r['exported'] for r in members),'Wrong exported total')
    totals={'origins':4,'declarations':len(axioms),'private':sum(r['private'] for r in axioms.values()),
            'exported':len(public),'required_public':35,'printed_definition_bodies':len(definitions),
            'printed_projection_proofs':9,'required_contract_definitions':11,
            'required_structure_fields':15,'required_data_fields':6,'required_proof_fields':9}
    for key,expected in totals.items():
        require(total[key]==expected,'Wrong final total '+key)
    require(set(total['allowed_axioms'])==ALLOWED,'Wrong axiom allow-list')
    require(set(total['distinct_axioms'])==observed,'Wrong observed axiom union')
    report={'status':'accepted','scope':'Independent exact-source/import/output/log and actual-audit review; math review separate',
            'run':str(run),'recorded_plan_source_commit':plan['source_commit'],
            'verified_source_commit':args.source_commit,'compiler_sha256':COMPILER,'roots':roots,
            'fresh_output_facets':sum(r['output_facets'] for r in roots.values()),
            'actual_import_facets_rehashed':len(checked_imports),
            'audit_log_sha256':sha(audit_log),'audit_log_bytes':audit_log.stat().st_size,
            'audit_total':total,'audit_origins':list(origins.values()),
            'semantic_rows':{'public_types':list(public.values()),'definition_bodies':list(definitions.values()),
                             'projection_proofs':list(proof_bodies.values())},
            'anchor_sha256':{n:sha(run/n) for n in ('plan.json','strict-results.json','strict-inherited.json',
                                'qualified-inputs.json','seeded-inputs.json','execution.json')}}
    args.output.parent.mkdir(parents=True,exist_ok=True)
    args.output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({'status':'accepted','roots':len(roots),'audit_total':total,
                      'report':str(args.output)},indent=2))

if __name__=='__main__':
    main()
