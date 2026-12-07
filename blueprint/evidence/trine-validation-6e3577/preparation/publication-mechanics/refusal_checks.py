#!/usr/bin/env python3
"""Only refusal and inventory checks; never executes an accepted promotion."""
import copy, hashlib, importlib.util, json, subprocess, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
BASELINE=Path('/tmp/trine_blueprint_e097fe1_6e3577')
ACTION='ordinary-low-dimensional-compactification--trine-equation-passage'
spec=importlib.util.spec_from_file_location('promotion_mechanics',ROOT/'promote_one.py')
tool=importlib.util.module_from_spec(spec);spec.loader.exec_module(tool)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
protected=['blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json','blueprint/index.html','blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/frozen.lock.json']
before={n:digest(BASELINE/n) for n in protected}
pending=json.loads((ROOT/'templates/trine-equation-passage/acceptance.json').read_text())
results=[]
with tempfile.TemporaryDirectory(prefix='trine-promotion-refusals-',dir='/tmp') as td:
    temp=Path(td)
    cases=[('missing',None,'Independent acceptance report is required'),
           ('pending',pending,'Independent acceptance is absent or not ACCEPTED'),
           ('header-only',dict(pending,decision='ACCEPTED'),'Required acceptance evidence reference is missing'),
           ('wrong-executed-pin',dict(pending,decision='ACCEPTED',sourceCommit='0'*40),'Acceptance execution-source/action mismatch')]
    for name,payload,message in cases:
        report=temp/(name+'.json');out=temp/(name+'-output')
        if payload is not None:report.write_text(json.dumps(payload)+'\n')
        cmd=['python3',str(ROOT/'promote_one.py'),'prepare','--action',ACTION,'--baseline',str(BASELINE),'--expected-main',pending['baselineCommit'],'--source-dir','/nonexistent/unread-source','--evidence-dir','/nonexistent/unread-evidence','--acceptance',str(report),'--acceptance-sha256',digest(report) if report.exists() else '0'*64,'--output',str(out)]
        run=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        assert run.returncode!=0 and message in run.stdout,(name,run.returncode,run.stdout)
        assert not out.exists() and not list(temp.glob(out.name+'.pending-*'))
        results.append({'case':name,'result':'PASS','exitCode':run.returncode,'message':run.stdout.strip()})
    report=temp/'hash-mismatch.json';report.write_text(json.dumps(pending)+'\n');out=temp/'hash-mismatch-output'
    cmd=['python3',str(ROOT/'promote_one.py'),'prepare','--action',ACTION,'--baseline',str(BASELINE),'--expected-main',pending['baselineCommit'],'--source-dir','/nonexistent','--evidence-dir','/nonexistent','--acceptance',str(report),'--acceptance-sha256','0'*64,'--output',str(out)]
    run=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    assert run.returncode!=0 and 'externally supplied review hash' in run.stdout and not out.exists()
    results.append({'case':'external-acceptance-hash-mismatch','result':'PASS','message':run.stdout.strip()})
    inventory=temp/'inventory';inventory.mkdir();(inventory/'known.txt').write_text('known')
    assert tool.checked_inventory(inventory,{'known.txt'})=={'known.txt'}
    results.append({'case':'exact-staged-file-census','result':'PASS'})
    (inventory/'extra.txt').write_text('extra')
    try:tool.checked_inventory(inventory,{'known.txt'});raise AssertionError('Unexpected file accepted')
    except ValueError as e:assert 'inventory drift' in str(e)
    (inventory/'extra.txt').unlink()
    (inventory/'__pycache__').mkdir();(inventory/'__pycache__/extra.pyc').write_bytes(b'cache')
    try:tool.checked_inventory(inventory,{'known.txt'});raise AssertionError('Unexpected bytecode accepted')
    except ValueError as e:assert 'inventory drift' in str(e)
    (inventory/'__pycache__/extra.pyc').unlink();(inventory/'__pycache__').rmdir()
    results.append({'case':'reject-extra-file-and-python-bytecode','result':'PASS'})
    (inventory/'alias.txt').symlink_to(inventory/'known.txt')
    try:tool.checked_inventory(inventory,{'known.txt','alias.txt'});raise AssertionError('Symlink accepted')
    except ValueError as e:assert 'symlink' in str(e)
    results.append({'case':'reject-staged-symlink','result':'PASS'})
assert before=={n:digest(BASELINE/n) for n in protected}
receipt={'scope':'Refusal and pure staged-inventory checks only; no accepted promotion path executed.','scriptSha256':digest(ROOT/'promote_one.py'),'registrySha256':digest(ROOT/'actions.json'),'baseline':str(BASELINE),'protectedBaselineFilesUnchanged':before,'tests':results,'passed':len(results)}
(ROOT/'refusal-verification.json').write_text(json.dumps(receipt,indent=2,sort_keys=True)+'\n')
print(json.dumps({'passed':len(results),'acceptedPromotionExecuted':False,'baselineStatusFilesUnchanged':True,'tests':results},indent=2))

