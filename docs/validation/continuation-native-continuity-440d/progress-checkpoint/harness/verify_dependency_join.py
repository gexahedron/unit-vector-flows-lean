#!/usr/bin/env python3
"""Join final fresh owned roots to exact, recursively covered dependency inputs."""
import argparse,hashlib,json,pathlib
import qualify as q

def sha_json(value):
    return hashlib.sha256(json.dumps(value,sort_keys=True,separators=(',',':')).encode()).hexdigest()

def check_inputs(inputs,borrowed=None):
    borrowed=borrowed or {};result={}
    for path,expected in inputs.items():
        actual=pathlib.Path(path)
        if not actual.is_file():
            assert path in borrowed,('missing import facet',path)
            assert borrowed[path]['sha256']==expected,path
            actual=pathlib.Path(borrowed[path]['source'])
        assert q.sha(actual)==expected,('changed import facet',str(actual))
        result[path]={'current_source':str(actual),'sha256':expected}
    return result

def namespace_outputs(module,expected):
    result={}
    for suffix in q.SUFFIXES:
        path=q.NS/(module.replace('.','/')+suffix)
        assert path.is_file(),str(path)
        digest=q.sha(path);assert digest==expected[suffix],(module,suffix)
        result[suffix]=digest
    return result

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--run',required=True,type=pathlib.Path)
    args=ap.parse_args();run=args.run.resolve()
    active=json.loads((q.BUILD/'common-gate-active.json').read_bytes())
    assert pathlib.Path(active['run']).resolve()==run and active['status']=='finished'
    assert active['exit_code']==0 and active['inputs_stable'] is True
    invocation=json.loads((run/'invocation.json').read_bytes())
    assert invocation['exit_code']==0 and invocation['inputs_stable'] is True
    assert invocation['source_union']==invocation['source_union_after']
    plan=json.loads((run/'plan.json').read_bytes());owned=set(plan['roots'])
    assert len(owned)==8 and len(plan['audits'])==1
    final=json.loads((run/'strict-results.json').read_bytes())
    final_rows={r['module']:r for r in final['records']};assert set(final_rows)==owned
    inherited=json.loads((run/'strict-inherited.json').read_bytes())
    assert inherited['inputs_stable'] is True and set(inherited['owned_roots'])==owned
    # Exact basename exclusion checks the outer common gate's fresh-root rule.
    for path in inherited['borrowed']:
        relative=path.split('/strict/',1)[1]
        for module in owned:
            stem=module.replace('.','/')
            assert not relative.startswith(stem+'.'),('owned cached facet inherited',module,path)
    g,missing=q.graph(list(owned));assert not missing
    assert {m:q.sha(q.source(m)) for m in g}==invocation['source_sha256_after']
    baseline_path=q.BUILD/'predecessor-cone-qualification.json'
    baseline=json.loads(baseline_path.read_bytes());assert baseline['admitted']
    unchanged_path=q.BUILD/'predecessor-unaffected-qualification.json'
    unchanged=json.loads(unchanged_path.read_bytes())
    refreshed=set(json.loads((q.BUILD/'refresh-predecessor-order.json').read_bytes()))
    prerequisites={'JainFirst.Analysis.UniformBanachParameter',
      'JainFirst.Pairwise.NativeTrineRestoredEquationModel',
      'JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach',
      'JainFirst.Unconditional.DiscEquationContinuity.Generic',
      'JainFirst.Unconditional.DiscNonlinear.CompletedFaceActualGaugePhysicalValue'}
    checked=refreshed|prerequisites;assert len(checked)==21
    project={};external={};counts={};receipt_hashes={}
    for number,module in enumerate(sorted(g),1):
        source_hash=q.sha(q.source(module));imports=g[module]
        if module in owned:
            row=final_rows[module]
            assert row['status']=='passed' and row['exit_code']==0 and row['inputs_stable'] is True
            assert row['source_sha256']==source_hash and row['compiler_sha256']==q.COMPILER
            assert '-DwarningAsError=true' in row['compiler_command']
            inputs=check_inputs(row['imports_sha256'],inherited['borrowed'])
            outputs={}
            for path,h in row['outputs_sha256'].items():
                assert q.sha(run/path)==h,path
                suffix=path.split(module.replace('.','/'),1)[1];assert suffix in q.SUFFIXES
                outputs[suffix]=h
            assert set(outputs)==set(q.SUFFIXES)
            kind='fresh-owned-root';detail={'verified_immediate_imports':inputs}
        elif module in checked:
            path=q.BUILD/'receipts'/(module+'.json');row=json.loads(path.read_bytes())
            assert row['status']=='passed' and row['exit_code']==0 and row['inputs_stable'] is True
            assert row['source_sha256']==source_hash and row['compiler_sha256']==q.COMPILER
            assert '-DwarningAsError=true' in row['command']
            inputs=check_inputs(row['imports_sha256'])
            expected={p.split(module.replace('.','/'),1)[1]:h for p,h in row['outputs_sha256'].items()}
            assert set(expected)==set(q.SUFFIXES);outputs=namespace_outputs(module,expected)
            kind='fresh-dependency';receipt_hashes[module]=q.sha(path)
            detail={'receipt_sha256':q.sha(path),'source_pin':unchanged['immutable_source_pin'],
              'verified_immediate_imports':inputs,'command':row['command'],
              'wall_seconds_including_shared_slot_wait':row['elapsed_seconds']}
        elif module in unchanged['modules']:
            row=unchanged['modules'][module];assert row['source_sha256']==source_hash
            inputs=check_inputs(row['verified_consumed_imports_sha256'])
            expected={p.split(module.replace('.','/'),1)[1]:r['sha256'] for p,r in row['outputs'].items()}
            outputs=namespace_outputs(module,expected);kind='unchanged-predecessor-cache'
            detail={'verified_immediate_imports':inputs,'source_pin':unchanged['immutable_source_pin']}
        else:
            assert module in baseline['modules'],('uncovered module',module)
            row=baseline['modules'][module];assert row['source_sha256']==source_hash
            outputs=namespace_outputs(module,{s:r['sha256'] for s,r in row['outputs'].items()})
            kind='source-qualified-base-cache';detail={'donor_metadata':row['donor_metadata']}
        counts[kind]=counts.get(kind,0)+1
        record={'kind':kind,'source_sha256':source_hash,'imports':imports,'outputs_sha256':outputs,**detail}
        (project if module.startswith('JainFirst.') else external)[module]=record
        if number%2000==0:print(json.dumps({'dependency_join_verified_modules':number}),flush=True)
    assert set(project)==set(invocation['source_union']['modules'])
    assert all(d in g or d.split('.')[0] not in {'JainFirst',*q.PREFIX} for ds in g.values() for d in ds)
    assert set(checked)<=set(project)
    report={'schema':'jain-440d-recursive-dependency-join/v1',
      'acceptance':'all compiler input facets/source bindings covered; independent mathematical acceptance remains separate',
      'validation_commit':invocation['source_union']['validation_commit'],
      'primary_published_checkpoint':invocation['source_union']['primary_published_checkpoint'],
      'compiler_sha256':q.COMPILER,'configuration_sha256':invocation['configuration_sha256_after'],
      'owned_roots':sorted(owned),'source_union_sha256':sha_json(invocation['source_union']),
      'project_modules':project,'project_module_count':len(project),'module_count':len(g),
      'counts':counts,'fresh_dependency_receipt_sha256':receipt_hashes,
      'external_module_count':len(external),'external_verified_module_inventory_sha256':sha_json(external),
      'external_locked_packages':json.loads((q.REPO/'lake-manifest.json').read_bytes())['packages'],
      'baseline_qualification_sha256':q.sha(baseline_path),
      'unchanged_predecessor_qualification_sha256':q.sha(unchanged_path),
      'final_gate':{'run':str(run),'plan_sha256':q.sha(run/'plan.json'),
        'strict_results_sha256':q.sha(run/'strict-results.json'),
        'strict_inherited_sha256':q.sha(run/'strict-inherited.json'),
        'invocation_sha256':q.sha(run/'invocation.json'),
        'owned_cached_outputs_inherited':False},
      'scope':'Fresh owned8 and dependency21 have exact immediate-import receipts; recursive graph coverage joins them to40 unchanged predecessor modules and source-qualified base cache. No claim that all transitive modules were freshly rebuilt.'}
    q.write(q.BUILD/'dependency-join.json',report)
    print(json.dumps({'project_modules':len(project),'external_modules':len(external),'counts':counts,
      'report':str(q.BUILD/'dependency-join.json')}),flush=True)

if __name__=='__main__':main()
