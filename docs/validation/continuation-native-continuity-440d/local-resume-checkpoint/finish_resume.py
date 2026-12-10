#!/usr/bin/env python3
"""Finish isolated dependency admission with a bounded per-module reader."""
import hashlib,json,pathlib,shutil,time
import qualify as q
from stream_json import object_members

OLD=pathlib.Path('/home/agent/jain-440d/build')

def digest(path):
    h=hashlib.sha256()
    with pathlib.Path(path).open('rb') as f:
        for b in iter(lambda:f.read(65536),b''):h.update(b)
    return h.hexdigest()

def main():
    roots=json.loads((q.BUILD/'refresh-predecessor-order.json').read_bytes())
    completed=roots[:2];remaining=set(roots[2:]);modules=set();stats={}
    copied_bytes=0;symlinks=0;copied_modules=set()
    def admit(module,outputs,private):
        nonlocal copied_bytes,symlinks
        assert module not in remaining and module not in modules,module
        assert set(outputs)==set(q.SUFFIXES),module
        for suffix,expected in outputs.items():
            rel=module.replace('.','/')+suffix;source=OLD/'namespace'/rel;dest=q.NS/rel
            assert source.is_file() and digest(source)==expected,(module,suffix)
            dest.parent.mkdir(parents=True,exist_ok=True)
            if private:
                assert not dest.is_symlink(),str(dest)
                if dest.exists():assert digest(dest)==expected,str(dest)
                else:shutil.copyfile(source,dest);assert digest(dest)==expected,str(dest)
                copied_bytes+=dest.stat().st_size;copied_modules.add(module)
            else:
                if dest.exists() or dest.is_symlink():assert dest.is_symlink() and digest(dest)==expected,str(dest)
                else:dest.symlink_to(source.resolve())
                symlinks+=1
        modules.add(module)
    for module,row in object_members(q.BUILD/'predecessor-cone-qualification.json','modules','{',stats):
        admit(module,{s:r['sha256'] for s,r in row['outputs'].items()},False)
        if len(modules)%2000==0:print(json.dumps({'bounded_resume_verified_modules':len(modules)}),flush=True)
    assert stats['file_sha256']==digest(OLD/'predecessor-cone-qualification.json')
    assert stats['member_count']==11372
    unchanged=json.loads((q.BUILD/'predecessor-unaffected-qualification.json').read_bytes())['modules']
    for m,row in unchanged.items():
        admit(m,{p.split(m.replace('.','/'),1)[1]:r['sha256'] for p,r in row['outputs'].items()},True)
    fresh=['JainFirst.Analysis.UniformBanachParameter','JainFirst.Pairwise.NativeTrineRestoredEquationModel',
      'JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach','JainFirst.Unconditional.DiscEquationContinuity.Generic',
      'JainFirst.Unconditional.DiscNonlinear.CompletedFaceActualGaugePhysicalValue',*completed,
      *['JainFirst.Unconditional.ContinuationNativeContinuity.'+x for x in ['Core','Interfaces','Families','Paper']]]
    for m in fresh:
        row=json.loads((q.BUILD/'receipts'/(m+'.json')).read_bytes())
        assert row['status']=='passed' and row['exit_code']==0 and row['inputs_stable'] is True
        assert q.sha(q.source(m))==row['source_sha256']
        admit(m,{p.split(m.replace('.','/'),1)[1]:h for p,h in row['outputs_sha256'].items()},True)
    for m in remaining:assert not any((q.NS/m.replace('.','/')).parent.glob(m.rsplit('.',1)[1]+'.*')),m
    report={'schema':'jain-440d-interrupted-loop-isolated-resume/v1',
      'status':'ready-no-compiler-started','new_build':str(q.BUILD),'old_build':str(OLD),
      'old_tool_session':58729,'old_tool_status':'unknown-process-id; no claim of old process liveness',
      'old_active_snapshot_sha256':digest(q.BUILD/'interrupted-active-snapshot.json'),
      'first_setup_failure':'exit137 before completion; repeated admission with bounded reader',
      'completed_upstream_modules_pinned':completed,'remaining_upstream_modules_excluded':sorted(remaining),
      'admitted_modules':len(modules),'private_copied_modules':len(copied_modules),'private_copied_bytes':copied_bytes,
      'read_only_donor_symlinks':symlinks,'baseline_stream':stats,
      'scripts_sha256':{p.name:digest(p) for p in q.BUILD.glob('*.py')},
      'sources_unchanged':True,'common_gate_unchanged':True,'created_unix':time.time()}
    q.write(q.BUILD/'resume-qualification.json',report)
    print(json.dumps({k:v for k,v in report.items() if k not in ['scripts_sha256','remaining_upstream_modules_excluded']},indent=2),flush=True)

if __name__=='__main__':main()
