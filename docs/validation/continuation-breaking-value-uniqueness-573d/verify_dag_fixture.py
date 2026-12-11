#!/usr/bin/env python3
"""Check actual Lean-emitted serializer fixture against its explicit inputs.

This is serializer/schema evidence only, never project or mathematical acceptance.
"""
from __future__ import annotations
import copy
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('fixture_dag_decoder', HERE/'lean_expr_dag_v1.py')
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
DAG = module.LeanExprDAG


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def simple_name(s):
    return ['str', ['anonymous'], s]


def main():
    receipt = json.loads((HERE/'dag-fixtures.execution.json').read_text())
    log = HERE/'dag-fixtures.actual.log'
    source = HERE/'ContinuationValueDagFixtures.lean'
    require(receipt['exit_code'] == 0, 'Fixture compiler did not succeed')
    require(receipt['compiler_sha256'] == 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00', 'Wrong fixture compiler')
    require(sha(source) == receipt['source_sha256'], 'Fixture source changed')
    require(sha(log) == receipt['output_sha256'] and log.stat().st_size == receipt['output_bytes'], 'Actual fixture log changed')
    dag = DAG()
    nodes, roots, totals = [], {}, []
    with log.open() as stream:
        for line in stream:
            if line.startswith('CONTINUATION_VALUE_UNIQUENESS_EXPR_NODE '):
                row = json.loads(line.split(' ', 1)[1])
                dag.add(row)
                nodes.append(row)
            elif line.startswith('DAG_FIXTURE_ROOT '):
                row = json.loads(line.split(' ', 1)[1])
                require(row['name'] not in roots, 'Duplicate fixture root')
                roots[row['name']] = row['root']
                dag.root({'format':'lean-expr-dag-v1','root':row['root']},row['name'],'fixture',require_closed=False)
            elif line.startswith('DAG_FIXTURE_TOTAL '):
                totals.append(json.loads(line.split(' ',1)[1]))
    require(totals == [{'nodes':19,'roots':18}], 'Unexpected actual fixture size')
    graph = dag.finish(19,18,require_closed=False)
    weird = ['str',['num',['str',['anonymous'],'seg.with.dot'],'17'],'weird@name']
    uv = ['max',['param',weird],['imax',['succ',['zero']],['mvar',weird]]]
    shared = {'ctor':'const','name':weird,'levels':[['zero'],['succ',['zero']],uv]}
    sub = ['αx  end','2','4']
    original = ['original',sub,'2',sub,'4']
    syntax = ['node',original,weird,[['missing'],['atom',['synthetic','2','4',True],'token'],
              ['ident',['none'],sub,weird,[['namespace',weird],['decl',weird,['f','g']]]]]]
    metadata = [[simple_name('duplicate'),['ofString','first']],
                [simple_name('duplicate'),['ofString','second']],
                [simple_name('boolean'),['ofBool',True]],
                [simple_name('name'),['ofName',weird]],
                [simple_name('natural'),['ofNat',str(2**128)]],
                [simple_name('integer'),['ofInt','-17']],
                [simple_name('syntax'),['ofSyntax',syntax]]]
    bvar0 = {'ctor':'bvar','index':'0'}
    def binder(ctor,n,annotation):
        return {'ctor':ctor,'name':simple_name(n),'type':shared,'body':bvar0,'binder_info':annotation}
    expected = {
        'shared':shared,'app-shared':{'ctor':'app','fn':shared,'arg':shared},
        'bvar':{'ctor':'bvar','index':'2'},'fvar':{'ctor':'fvar','name':weird},
        'mvar':{'ctor':'mvar','name':weird},'sort':{'ctor':'sort','level':uv},
        'lambda-x':binder('lam','x','default'),'lambda-y':binder('lam','y','default'),
        'lambda-implicit':binder('lam','x','implicit'),
        'forall-strict':binder('forallE','x','strictImplicit'),
        'forall-instance':binder('forallE','x','instImplicit'),
        'let-dependent':{'ctor':'letE','name':simple_name('x'),'type':shared,'value':shared,'body':bvar0,'nondep':False},
        'let-nondependent':{'ctor':'letE','name':simple_name('x'),'type':shared,'value':shared,'body':bvar0,'nondep':True},
        'nat-literal':{'ctor':'lit','literal':['natVal',str(2**128)]},
        'string-literal':{'ctor':'lit','literal':['strVal','α"\\\n']},
        'metadata':{'ctor':'mdata','metadata':metadata,'body':shared},
        'metadata-reordered':{'ctor':'mdata','metadata':list(reversed(metadata)),'body':shared},
        'projection':{'ctor':'proj','type_name':weird,'index':'3','struct':shared},
    }
    require(set(roots) == set(expected), 'Wrong explicit fixture root inventory')
    expanded = []
    for node in nodes:
        row = {k:v for k,v in node.items() if k != 'id'}
        for field in module.CHILDREN.get(row['ctor'],()):
            row[field] = expanded[row[field]]
        expanded.append(row)
    for name,value in expected.items():
        require(expanded[roots[name]] == value,'Serialized constructor input differs: '+name)
    require(nodes[roots['app-shared']]['fn'] == nodes[roots['app-shared']]['arg'] == roots['shared'], 'Shared child identity lost')
    require(roots['lambda-x'] != roots['lambda-y'] and roots['lambda-x'] != roots['lambda-implicit'], 'Binder identities collapsed')
    require(roots['metadata'] != roots['metadata-reordered'], 'Metadata ordering collapsed')
    require(dag.closedness[roots['bvar']] == (3,False,False), 'Wrong independent loose-bvar range')
    require(dag.closedness[roots['lambda-x']] == (0,False,True), 'Wrong binder-adjusted closure/level-mvar flags')
    require(dag.closedness[roots['fvar']] == (0,True,False), 'Wrong free-variable flag')
    require(dag.closedness[roots['mvar']] == (0,False,True), 'Wrong expression-metavariable flag')
    require({r['owner'] for r in graph['root_references'] if r['closed']} == {'nat-literal','string-literal'}, 'Wrong fixture root closedness')
    rejected = []
    def reject(label,fn):
        try:fn()
        except (ValueError,TypeError):rejected.append(label)
        else:raise ValueError('Malformed case accepted: '+label)
    def modified(index,edit):
        candidate=DAG()
        for row in nodes[:index]:candidate.add(row)
        row=copy.deepcopy(nodes[index]);edit(row);candidate.add(row)
    reject('extra-constructor-field',lambda:modified(0,lambda r:r.update(extra=0)))
    reject('self-reference',lambda:modified(1,lambda r:r.update(fn=1)))
    reject('noncanonical-natural',lambda:modified(14,lambda r:r.update(literal=['natVal','00'])))
    reject('missing-name-prefix',lambda:modified(7,lambda r:r.update(name=['str','x'])))
    reject('open-root',lambda:dag.root({'format':'lean-expr-dag-v1','root':roots['bvar']},'bad','type',require_closed=True))
    reject('missing-root-format',lambda:dag.root({'root':0},'bad2','type'))
    orphan=DAG()
    for row in nodes:orphan.add(row)
    for name,index in roots.items():orphan.root({'format':'lean-expr-dag-v1','root':index},name,'fixture',require_closed=False)
    orphan.add({'id':19,'ctor':'lit','literal':['natVal','19']})
    reject('unassigned-node',lambda:orphan.finish(20,18,require_closed=False))
    result={'status':'serializer-fixture-and-decoder-verified-only','project_or_mathematical_acceptance':False,
            'audit_draft_sha256':sha(HERE/'Audit.dag.lean'),'decoder_sha256':sha(HERE/'lean_expr_dag_v1.py'),
            'fixture_source_sha256':sha(source),'actual_fixture_log_sha256':sha(log),
            'fixture_execution_receipt_sha256':sha(HERE/'dag-fixtures.execution.json'),
            'exact_named_constructor_inputs_verified':len(expected),'negative_cases_rejected':rejected,
            'graph':graph}
    out=HERE/'dag-independent-fixture-review.json'
    out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k!='graph'},indent=2))

if __name__=='__main__':main()
