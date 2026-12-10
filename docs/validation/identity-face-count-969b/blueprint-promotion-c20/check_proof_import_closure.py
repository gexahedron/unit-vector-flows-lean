#!/usr/bin/env python3
"""Reproduce the exact accepted import-closure qualification; never run Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--repo', required=True, type=Path)
p.add_argument('--qualification', required=True, type=Path)
p.add_argument('--output', required=True, type=Path)
a=p.parse_args()
q=json.loads(a.qualification.read_bytes())
baseline,current=q['previous_qualification']['main'],q['current_main']
def git(*args):
    return subprocess.check_output(['git',*args],cwd=a.repo)
def tree(ref):
    result={}
    for row in git('ls-tree','-r','-z',ref).split(b'\0'):
        if not row:
            continue
        meta,path=row.split(b'\t',1)
        mode,kind,oid=meta.decode().split()
        result[path.decode()]={'mode':mode,'type':kind,'git_blob':oid}
    return result
before,after=tree(baseline),tree(current)
assert git('rev-parse',current+'^{tree}').decode().strip()==q['current_tree']
batch=subprocess.Popen(['git','cat-file','--batch'],cwd=a.repo,
    stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def read_blob(oid):
    batch.stdin.write((oid+'\n').encode());batch.stdin.flush()
    got,kind,size=batch.stdout.readline().decode().strip().split()
    assert got==oid and kind=='blob'
    data=batch.stdout.read(int(size));assert batch.stdout.read(1)==b'\n'
    assert hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()==oid
    return data

def without_comments_strings(text):
    """Preserve lines, remove nested Lean comments and quoted literals."""
    out, i, depth, quoted = [], 0, 0, False
    while i < len(text):
        pair = text[i:i+2]
        if depth:
            if pair == '/-':
                depth += 1
                out.extend('  ')
                i += 2
            elif pair == '-/':
                depth -= 1
                out.extend('  ')
                i += 2
            else:
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif quoted:
            if text[i] == '\\':
                out.extend('  ')
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                out.append('\n' if text[i] == '\n' else ' ')
                i += 1
        elif pair == '/-':
            depth = 1
            out.extend('  ')
            i += 2
        elif pair == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            quoted = True
            out.append(' ')
            i += 1
        else:
            out.append(text[i])
            i += 1
    assert depth == 0 and not quoted, 'Unclosed Lean comment or string'
    return ''.join(out)

module_pattern = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
import_pattern = re.compile(r'^\s*(?:(?:public|private|meta)\s+)?import\s+([^\n]+)', re.M)

def imports(content):
    result = set()
    for line in import_pattern.findall(without_comments_strings(content.decode())):
        names = line.split()
        assert names and all(module_pattern.fullmatch(name) for name in names), line
        result.update(names)
    return sorted(result)

expected=q['proof_import_closure']
pending=expected['roots'][:]
closure,external={},set()
while pending:
    module=pending.pop()
    path=module.replace('.','/')+'.lean'
    if path in closure:
        continue
    assert before[path]==after[path],path
    data=read_blob(before[path]['git_blob'])
    assert (a.repo/path).read_bytes()==data,path
    dependencies=[name for name in imports(data) if name!='all']
    closure[path]={**before[path],'sha256':hashlib.sha256(data).hexdigest(),
                   'imports':dependencies}
    for dep in dependencies:
        if dep=='JainFirst' or dep.startswith('JainFirst.'):
            pending.append(dep)
        else:
            external.add(dep)
batch.stdin.close();assert batch.wait()==0
canonical=(json.dumps(closure,indent=2,sort_keys=True)+'\n').encode()
assert q['proof_import_closure_identical'] is True
assert len(closure)==expected['project_sources']==2984
assert len(expected['roots'])==expected['owned_sources']==13
assert len(closure)-len(expected['roots'])==expected['nonowned_sources']==2971
assert len(canonical)==expected['canonical_map_bytes']
assert hashlib.sha256(canonical).hexdigest()==expected['canonical_map_sha256']
assert len(external)==expected['external_import_count']
for path,pin in q['configuration'].items():
    assert before[path]==after[path]==pin,path
pin=q['contribution'];path=pin['path']
assert before[path]==after[path]=={k:v for k,v in pin.items() if k!='path'}
for path,pin in q['owned_sources'].items():
    assert before[path]==after[path] and after[path]['git_blob']==pin['git_blob'],path
changed=sorted(path for path,item in before.items()
    if path.startswith('JainFirst/') and path.endswith('.lean') and after.get(path)!=item)
added=sorted(path for path in set(after)-set(before)
    if path.startswith('JainFirst/') and path.endswith('.lean'))
assert not(set(changed)|set(added))&set(closure)
assert changed==[entry['path'] for entry in expected['changed_existing_sources_outside_closure']]
assert added==expected['added_project_sources']
for entry in expected['changed_existing_sources_outside_closure']:
    assert before[entry['path']]==entry['before'] and after[entry['path']]==entry['after']
assert before['JainFirst.lean']==after['JainFirst.lean']
for path,key in [('JainFirst','jainfirst'),('JainFirst/Unconditional','unconditional'),('tools','tools'),('ci','ci')]:
    assert git('rev-parse',current+':'+path).decode().strip()==q['tree_equality'][key]['after_tree']
result={'decision':'accepted-import-closure-identical','baseline':baseline,'current':current,
    'current_tree':q['current_tree'],'accepted_compiled_source':q['accepted_compiled_source'],
    'project_sources':len(closure),'owned_roots':len(expected['roots']),
    'nonowned_sources':len(closure)-len(expected['roots']),
    'canonical_map_sha256':hashlib.sha256(canonical).hexdigest(),
    'external_imports_pinned_by_unchanged_packages':len(external),
    'changed_existing_project_sources_outside_closure':changed,
    'new_project_sources_outside_closure':len(added),'source_changes_inside_closure':[],
    'common_configuration_and_contribution_pins_identical':True,
    'all_current_working_source_bytes_equal_immutable_baseline':True,
    'whole_project_tree_equality_claimed':False,'lean_rebuilt':False,
    'qualification_sha256':hashlib.sha256(a.qualification.read_bytes()).hexdigest()}
a.output.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(result,indent=2))
