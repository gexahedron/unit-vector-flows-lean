#!/usr/bin/env python3
"""Build an inactive identity-only compact retry after root source promotion."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import re
import subprocess
import sys
import yaml

ROOT = Path(__file__).resolve().parent
BASE = '5cdc32f0f225d0a49e8c075f48a25482bbd55143'
PARENT = 'ee0022a222a5f25048acbe174eaf6150b6433605'
OLD_PARENT = '13a796f54bb3cc4a5eb61b3a704219020ef6acbc'
OLD_OWNER = '0f86968a8ec811e2234b5c1935c43dbc6e48c586222ff63a546390daf26158cb'
NEW_OWNER = '444b0045a51b1c360618bc43be6d218d149f71cb24f043f31da3be45c1636826'
BRANCH = 'validation/continuation-compact-original-state-directional-repair2-6e96'
WORKFLOW = '.github/workflows/compact-original-state-directional-reviewed-cache-6e96.yml'
BASELINE_SHA = '111a6de0078ac0662db3d76ed6c635f3a4dac3c9cf6d75739e6e41f7bed5444b'

def sha(data):
    return hashlib.sha256(data).hexdigest()

def pin(data):
    return {'bytes': len(data), 'sha256': sha(data),
            'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}

if len(sys.argv) != 2 or not re.fullmatch('[0-9a-f]{40}', sys.argv[1]):
    raise SystemExit('Usage: build_candidate.py EXACT_ROOT_PROMOTED_SOURCE_SHA')
source = sys.argv[1]
binding = json.loads((ROOT / 'SOURCE-BINDING.json').read_text())
assert binding['source'] == source and binding['parent'] == PARENT
assert binding['repaired_owner_sha256'] == NEW_OWNER
assert binding['all_five_root_manifest_parser_and_controls_readback_passed'] is True

baseline = (ROOT / 'baseline-3dc.yml').read_text()
assert sha(baseline.encode()) == BASELINE_SHA
candidate = baseline
ops = []
def replace(before, after, occurrences=1):
    global candidate
    assert candidate.count(before) == occurrences, (before, candidate.count(before))
    candidate = candidate.replace(before, after)
    ops.append({'before':before,'after':after,'occurrences':occurrences})

replace('immutable ee0022a source', 'immutable '+source[:7]+' source')
replace('validation/continuation-compact-original-state-directional-repair1-6e96', BRANCH)
replace(PARENT, source, 4)
replace(OLD_PARENT, PARENT)
replace('fetch-depth: 3', 'fetch-depth: 4')
replace(OLD_OWNER, NEW_OWNER)
reverse = candidate
for op in reversed(ops):
    assert reverse.count(op['after']) == op['occurrences'], op
    reverse = reverse.replace(op['after'], op['before'])
assert reverse == baseline

old = yaml.load(baseline, Loader=yaml.BaseLoader)
new = yaml.load(candidate, Loader=yaml.BaseLoader)
assert new['on']['push']['branches'] == [BRANCH]
assert old['permissions'] == new['permissions']
oj,nj = old['jobs']['lean'],new['jobs']['lean']
assert oj['env'] == nj['env'] and nj['env']['BASE_SHA'] == BASE
assert oj['runs-on'] == nj['runs-on'] and oj['timeout-minutes'] == nj['timeout-minutes']
assert len(oj['steps']) == len(nj['steps']) == 18
assert nj['steps'][0]['with'] == {'ref':source,'fetch-depth':'4','persist-credentials':'false'}
changed = []
for i,(os,ns) in enumerate(zip(oj['steps'],nj['steps'])):
    if os != ns:
        changed.append(i)
        assert i in {0,1,10,13}, (i,ns.get('name'))
    for field in ['if','timeout-minutes','env','shell','id']:
        assert os.get(field) == ns.get(field), (i,field)
assert changed == [0,1,10,13]
for i in range(18):
    if i not in changed:
        assert oj['steps'][i] == nj['steps'][i]

bash_checks=[]
python_checks=[]
for i,step in enumerate(nj['steps']):
    if 'run' not in step:
        continue
    script=step['run']
    result=subprocess.run(['bash','-n'],input=script,text=True,capture_output=True)
    assert result.returncode == 0,(i,result.stderr)
    bash_checks.append({'step':i,'name':step.get('name'),'status':'PASS'})
    for match in re.finditer(r"(?m)^python3 - <<'([A-Z]+)'\n",script):
        marker=match.group(1)
        stop=script.index('\n'+marker,match.end())
        code=script[match.end():stop]
        ast.parse(code)
        python_checks.append({'step':i,'marker':marker,'sha256':sha(code.encode()),'status':'PASS'})
assert len(bash_checks)==13 and len(python_checks)==5
assert '16469090517' in candidate
assert 'assert producers and set(producers) == {"'+BASE+'"}' in candidate
assert '--jobs 1 --memory-mib 10000' in candidate
assert 'assert plan["roots"] == sorted(expected)' in candidate
assert 'assert plan["source_sha256"] == expected and plan["whole_project"] is False' in candidate

(ROOT/'workflow.yml').write_text(candidate)
(ROOT/'EXACT-REPLACEMENTS.json').write_text(json.dumps(ops,indent=2)+'\n')
(ROOT/'from-3dc.diff').write_text(''.join(difflib.unified_diff(baseline.splitlines(True),candidate.splitlines(True),fromfile='reviewed-3dc.yml',tofile='inactive-compact-repair2.yml')))
report={'status':'native static PASS; inactive, independent root controller review required',
        'baseline_commit':'3dc46a38b8d039cfdc5d1854a45b7e94fee7a2cd',
        'baseline':pin(baseline.encode()),'candidate':pin(candidate.encode()),'workflow':WORKFLOW,
        'intended_branch':BRANCH,'source':source,'parent':PARENT,'comparison_base':BASE,
        'source_chain':[source,PARENT,OLD_PARENT,BASE],'checkout_depth':4,
        'changed_yaml_steps':changed,'exact_full_inverse':True,
        'replacement_groups':len(ops),'replacement_occurrences':sum(o['occurrences'] for o in ops),
        'unchanged_donor':{'source':BASE,'run':48670097150,'attempt':1,'artifact':16469090517},
        'source_binding':binding,'bash_syntax':bash_checks,'embedded_python_ast':python_checks,
        'all_other_steps_byte_identical':True,'activated':False,'compiler_invoked':False}
(ROOT/'STATIC-REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'workflow':report['candidate'],'groups':len(ops),'positions':report['replacement_occurrences'],'bash_blocks':len(bash_checks),'python_blocks':len(python_checks)},indent=2))
