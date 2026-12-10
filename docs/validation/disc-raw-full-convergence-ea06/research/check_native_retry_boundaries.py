from pathlib import Path
import ast
import copy
import hashlib
import importlib.util
import json
import re
import tempfile

root=Path('/home/agent/jain-rawdisc-ea06/native-retry-draft')
old=Path('/home/agent/jain-rawdisc-ea06/evidence-review/packet-draft')
base_path=root/'tools/lean/disc_raw_full_convergence_ea06_hosted.py'
staged_path=root/'tools/lean/disc_raw_full_convergence_ea06_staged.py'
workflow_path=root/'.github/workflows/disc-raw-full-convergence-ea06.yml'
scope_path=root/'tools/lean/disc_raw_full_convergence_ea06_native_retry.json'
expected={base_path:'8def5609d054254ab3343083ad561b9e2c622bf70a220ffcce40236abb5ea8bd',staged_path:'e5a2546fb91120c04d5eb6569785602a88a74bd3f1ecad9b56ddca99a1bd2052',workflow_path:'9f0c4f752f954afd928ca2efe36362df3ff826c9cde717e78db7a58e12f485c8',scope_path:'abf426b6f81015d500ec1903ed4a3569984c41916638eef23f3b993f46d2b9b5'}
for p,h in expected.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h
spec=importlib.util.spec_from_file_location('ea06_native_retry_boundary_test',base_path)
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
raw=Path('/home/agent/jain-rawdisc-ea06/diagnostic-48530802724/attempt-1/raw/control/source-graph.json').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='ca6b00c63110680c2d1fe811ccfda854d015b142c66cd12af343c4a51b79c1c8'
graph=json.loads(raw);scope=json.loads(scope_path.read_text());required=graph['modules']
unaffected=set(graph['baseline_modules'])-set(scope['affected_inherited_modules'])
baseline={m:required[m] for m in unaffected}
checks=[]
with tempfile.TemporaryDirectory(prefix='actual-source-partition-',dir=root) as temp:
    out=Path(temp)
    module.validate_native_retry_scope(Path('/unused-source-reader-only'),out,required,baseline)
    before=(out/'native-retry-scope.json').read_bytes()
    assert before==scope_path.read_bytes();checks.append('actual admitted source graph derives exact pinned retry scope')
    try:module.validate_native_retry_scope(Path('/unused-source-reader-only'),out,required,baseline)
    except FileExistsError:checks.append('existing immutable scope receipt cannot be overwritten')
    else:raise AssertionError('scope overwrite accepted')
    assert (out/'native-retry-scope.json').read_bytes()==before

def rejects(name,modified_graph,modified_baseline):
    with tempfile.TemporaryDirectory(prefix='rejected-source-partition-',dir=root) as temp:
        try:module.validate_native_retry_scope(Path('/unused-source-reader-only'),Path(temp),modified_graph,modified_baseline)
        except (ValueError,KeyError):pass
        else:raise AssertionError('accepted '+name)
        assert not (Path(temp)/'native-retry-scope.json').exists()
    checks.append(name)

affected=scope['affected_inherited_modules'][0]
bad=dict(required);bad[affected]={**required[affected],'source_sha256':'0'*64}
rejects('reject changed affected source hash',bad,baseline)
missing=dict(baseline);missing.pop(next(iter(missing)))
rejects('reject incomplete unaffected namespace',required,missing)
extra={**baseline,affected:required[affected]}
rejects('reject affected member in borrowed native namespace',required,extra)
bad=dict(required);chosen=scope['baseline_roots'][0]
bad[chosen]={**required[chosen],'project_imports':sorted(set(required[chosen]['project_imports'])|{affected})}
rejects('reject changed dependency relation expanding the affected cone',bad,baseline)

def definitions(text):
    return {n.name:n for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
old_base=definitions((old/'producer_base.py').read_text());new_base=definitions(base_path.read_text())
assert all(ast.dump(old_base[k],include_attributes=False)==ast.dump(new_base[k],include_attributes=False) for k in old_base)
checks.append('every preexisting base function and class is AST identical')
old_staged=definitions((old/'producer_staged.py').read_text());new_staged=definitions(staged_path.read_text())
for name in ['hydrate','check_hydration','prerequisite_order','prerequisite_records','captured','StrictObserver','BoundedArchiveWriter','pack_large']:
    assert ast.dump(old_staged[name],include_attributes=False)==ast.dump(new_staged[name],include_attributes=False),name
checks.append('native no-build qualification, receipts, capture, complete pack and observer are AST identical')
for name in ['prerequisite','strict']:
    before=ast.get_source_segment((old/'producer_staged.py').read_text(),old_staged[name])
    after=ast.get_source_segment(staged_path.read_text(),new_staged[name])
    normalized=before.replace('range(1, 6)','range(1, 85)').replace('len(rows) != 5','len(rows) != 84').replace('All exact five prerequisites','All exact 84 prerequisites').replace('/5 starting:','/84 starting:').replace('"/5"','"/84"').replace('/5 recorded ','/84 recorded ')
    assert after==normalized,name
checks.append('individual compile and final strict change only prerequisite count and messages')
w=workflow_path.read_text()
chunks=[(int(a),int(b)) for a,b in re.findall(r'for prerequisiteIndex in \{(\d+)\.\.(\d+)\}; do',w)]
assert chunks==[(i,i+11) for i in range(1,85,12)]
assert [i for a,b in chunks for i in range(a,b+1)]==list(range(1,85))
assert [int(x) for x in re.findall(r'checkpoint --label prerequisite-(\d+)',w)]==[b for a,b in chunks]
assert w.count('--repo proof --output export strict\n')==1
checks.append('seven chunks cover1 through84 exactly once with checkpoint after each12 and one final common gate')
for p,h in expected.items():assert hashlib.sha256(p.read_bytes()).hexdigest()==h
report={'schema':'ea06-disc-raw-native-retry-boundary-checks/v1','source_files_sha256':{p.relative_to(root).as_posix():h for p,h in expected.items()},'actual_input_graph_sha256':hashlib.sha256(raw).hexdigest(),'checks':checks,'checks_passed':len(checks),'compile_or_network_invocation':False,'acceptance':'none; source-boundary checks only, no native cache or proof result'}
out=root/'native-retry-boundary-checks.json';out.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'checks_passed':len(checks),'report':str(out),'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'acceptance':'none'}))
