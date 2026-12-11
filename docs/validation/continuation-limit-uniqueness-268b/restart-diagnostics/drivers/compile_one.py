#!/usr/bin/env python3
"""One qualified progress check through unchanged common strict compiler code.

This is dependency/diagnostic progress. The complete contribution must still
pass a fresh owned-root run, complete before/after authentication, and audit.
"""
import importlib.util, json, os, shutil, subprocess, sys, time
from pathlib import Path
import diagnostic as d

QUAL=d.BASE/'qualified-complete'
NS=QUAL/'namespace'

def main():
    module=sys.argv[1]; stamp=str(time.time_ns()); state=d.BASE/('progress-'+stamp)
    state.mkdir(); run=state/'run'; fresh=run/'strict'; fresh.mkdir(parents=True)
    (state/'driver.py').write_bytes(Path(__file__).read_bytes())
    (state/'helper.py').write_bytes(Path(d.__file__).read_bytes())
    qualification=json.loads((QUAL/'qualification.json').read_text())
    assert qualification['status']=='qualified-dependency-progress-only'
    driver=d.REPO/'tools/lean/ci.py'; gate=state/'lean-gate'
    gate.write_bytes((d.REPO/'tools/lean/lean_gate.py').read_bytes()); gate.chmod(0o755)
    loader=importlib.util.spec_from_file_location('common_ci',driver)
    ci=importlib.util.module_from_spec(loader); loader.loader.exec_module(ci)
    plan=ci.plan(d.REPO,roots=[module]); plan_path=state/'plan.json'; d.write(plan_path,plan)
    src=d.source(module); published=subprocess.check_output(['git','show',plan['source_commit']+':'+str(src.relative_to(d.REPO))],cwd=d.REPO)
    source_in_head=__import__('hashlib').sha256(published).hexdigest()==plan['source_sha256'][module]
    (state/'source.lean').write_bytes(src.read_bytes())
    assert d.sha(state/'source.lean')==plan['source_sha256'][module]
    inherited={}
    for p in (NS/'JainFirst').rglob('*'):
        if not p.is_file(): continue
        relative=p.relative_to(NS)
        if relative.parent==Path(module.replace('.','/')).parent and relative.name.startswith(module.rsplit('.',1)[1]+'.'): continue
        target=fresh/relative; target.parent.mkdir(parents=True,exist_ok=True); target.symlink_to(p.resolve())
        inherited[str(target)]={'source':str(p.resolve()),'sha256':d.sha(p)}
    destination=fresh/module.replace('.','/')
    assert not list(destination.parent.glob(destination.name+'.*'))
    environment={
      'PATH':str(d.RUNTIME/'bin')+os.pathsep+os.environ['PATH'],
      'LEAN_PATH':str(NS),
      'LEAN_SRC_PATH':os.pathsep.join([str(d.REPO),*(str(p) for p in sorted(d.PACKAGES.iterdir()) if p.is_dir()),str(d.RUNTIME/'src/lean')]),
      'LEAN':str(gate),'JAIN_REAL_LEAN':str(d.RUNTIME/'bin/lean'),'LEAN_SYSROOT':str(d.RUNTIME),
      'JAIN_LEAN_SLOTS':'/home/agent/jain-shared-lean-slots','JAIN_LEAN_JOBS':'1','JAIN_LEAN_MEMORY_MIB':'6000','LEAN_NUM_THREADS':'1'}
    os.environ.update(environment)
    method={'acceptance':'none-progress-only','common_function':'_strict_check_seeded','common_driver_sha256':d.sha(driver),'common_gate_sha256':d.sha(gate),'driver_sha256':d.sha(__file__),'qualification_sha256':d.sha(QUAL/'qualification.json'),'source_commit':plan['source_commit'],'source_matches_head':source_in_head,'source_sha256':plan['source_sha256'][module],'module':module,'environment':environment}
    d.write(state/'method.json',method); d.write(state/'inherited.json',inherited)
    print('START '+str(state)+' '+module,flush=True)
    code=ci._strict_check_seeded(d.REPO,state,plan_path,run,6000)
    result=json.loads((run/'strict-results.json').read_text())
    record=result['records'][0]
    stable=all(Path(v['source']).is_file() and d.sha(v['source'])==v['sha256'] for v in inherited.values())
    authenticated={str(Path(p).resolve()):h for p,h in qualification['input_hashes'].items()}
    for receipt in (QUAL/'progress-receipts').glob('*.json'):
        prior=json.loads(receipt.read_text())
        assert d.sha(prior['strict_result'])==prior['strict_result_sha256']
        prior_result=json.loads(Path(prior['strict_result']).read_text())['records'][0]
        assert prior_result['status']=='passed' and prior_result['inputs_stable']
        assert d.sha(d.source(prior_result['module']))==prior['source_sha256']
        for item in prior['outputs'].values(): authenticated[str(Path(item['path']).resolve())]=item['sha256']
    assert all(authenticated.get(str(Path(p).resolve()))==h for p,h in record.get('imports_sha256',{}).items()),'Actual compiler imports are not authenticated'
    if code==0 and stable:
        for suffix in d.PARTS:
            output=Path(str(destination)+suffix); assert output.is_file() and not output.is_symlink()
            target=NS/(module.replace('.','/')+suffix); target.parent.mkdir(parents=True,exist_ok=True)
            assert not target.exists() and not target.is_symlink(),str(target)
            target.symlink_to(output)
        d.write(QUAL/'progress-receipts'/(module+'.json'),{'method':str(state/'method.json'),'method_sha256':d.sha(state/'method.json'),'strict_result':str(run/'strict-results.json'),'strict_result_sha256':d.sha(run/'strict-results.json'),'source_sha256':record['source_sha256'],'outputs':{s:{'path':str(Path(str(destination)+s)),'sha256':d.sha(Path(str(destination)+s))} for s in d.PARTS}})
    d.write(state/'completion.json',{'exit_code':code,'inherited_project_stable':stable,'status':'progress-passed' if code==0 and stable else 'progress-failed','acceptance':'none','strict_results_sha256':d.sha(run/'strict-results.json')})
    print(json.dumps({k:v for k,v in record.items() if k not in ('imports_sha256','command','compiler_command')}),flush=True)
    return code if stable else 1

if __name__=='__main__': sys.exit(main())
