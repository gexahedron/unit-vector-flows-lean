#!/usr/bin/env python3
"""Read-only Git source-closure comparison; never invokes Lean or mutates a checkout."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

REPO = Path('/Users/n.ulyanov/.codex/worktrees/finish-cylindrical-energy-20261210/unit-vector-flows-lean')
OUT = Path('/private/tmp/jain-energy229-finish/contract-review')
REFS = {'accepted': 'a28a9a0d9208e82a3b438a48ca3500458aa3a452',
        'pr': '318526ae6cd438cc9159c3bbe76db3f422e27290',
        'main': '188fe6093c418124f56034e20da6e59f71b024e6'}
PREFIX = 'JainFirst/Unconditional/CylindricalContinuationEnergy/'
OWNED = [PREFIX + x + '.lean' for x in ('Core', 'Endpoints', 'PhysicalArea',
          'PhysicalAreaRelative', 'PhysicalAreaSelected', 'Bounds', 'Paper', 'Audit')]

class GitReader:
    def __init__(self, ref):
        self.ref = ref
        self.p = subprocess.Popen(['git', 'cat-file', '--batch'], cwd=REPO,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.cache = {}
    def get(self, path):
        if path not in self.cache:
            self.p.stdin.write(f'{self.ref}:{path}\n'.encode()); self.p.stdin.flush()
            header = self.p.stdout.readline().decode().strip()
            if header.endswith(' missing'):
                self.cache[path] = None
            else:
                size = int(header.rsplit(' ', 1)[1])
                self.cache[path] = self.p.stdout.read(size)
                assert self.p.stdout.read(1) == b'\n'
        return self.cache[path]
    def close(self):
        self.p.stdin.close(); self.p.wait()

def sha(b):
    return None if b is None else hashlib.sha256(b).hexdigest()

def imports(blob):
    # Strip nested block and line comments before interpreting import declarations.
    s = blob.decode(); clean=[]; i=0; depth=0
    while i < len(s):
        if s[i:i+2] == '/-': depth+=1; i+=2
        elif depth and s[i:i+2] == '-/': depth-=1; i+=2
        elif depth: clean.append('\n' if s[i] == '\n' else ' '); i+=1
        elif s[i:i+2] == '--':
            j=s.find('\n', i); i=len(s) if j<0 else j
        else: clean.append(s[i]); i+=1
    return [mod for line in ''.join(clean).splitlines()
            if (m := re.match(r'^\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+?)\s*$', line))
            for mod in m.group(1).split()]

def closure(reader):
    seen={}; external=set(); todo=list(OWNED)
    while todo:
        path=todo.pop()
        if path in seen: continue
        blob=reader.get(path)
        if blob is None:
            external.add(path[:-5].replace('/', '.')); continue
        mods=imports(blob)
        seen[path]={'bytes':len(blob),'sha256':sha(blob),'imports':mods}
        todo.extend(mod.replace('.', '/')+'.lean' for mod in mods)
    return seen, sorted(external)

readers={k:GitReader(v) for k,v in REFS.items()}
try:
    accepted, external_a=closure(readers['accepted'])
    pr, external_p=closure(readers['pr'])
    changes_pr=[]; changes_main=[]
    for path in sorted(set(accepted)|set(pr)):
        row={k:sha(r.get(path)) for k,r in readers.items()}
        if row['accepted']!=row['pr']: changes_pr.append({'path':path,**row})
        if row['accepted']!=row['main']: changes_main.append({'path':path,**row})
    acc=json.loads((REPO/'docs/validation/cylindrical-continuation-energy-f3f9/actual-full-contract-acceptance-a28.json').read_text())
    recorded=acc['fresh_compiler_evidence']['actual_implementation_source_hashes']
    owned_rows={p:{'recorded':recorded[p], 'accepted_sha256':sha(readers['accepted'].get(p)),
                   'pr_sha256':sha(readers['pr'].get(p)),
                   'worktree_sha256':sha((REPO/p).read_bytes())} for p in OWNED}
    configs={p:{k:sha(r.get(p)) for k,r in readers.items()}
             for p in ('lean-toolchain','lakefile.toml','lake-manifest.json')}
    result={'schema':'independent-source-closure-comparison/v1','refs':REFS,
            'method':'Recursive literal import traversal from seven implementation roots plus Audit, comment-aware; local tracked Git sources read by git cat-file; absent imports classified external and pinned by unchanged configuration. No Lean compilation.',
            'owned_recorded_hashes_match':all(row['recorded']['sha256']==row['accepted_sha256']==row['pr_sha256']==row['worktree_sha256'] for row in owned_rows.values()),
            'owned':owned_rows,'configuration':configs,
            'accepted_local_closure_count':len(accepted),'pr_local_closure_count':len(pr),
            'accepted_external_modules':external_a,'pr_external_modules':external_p,
            'accepted_to_pr_changes':changes_pr,'accepted_to_main_changes':changes_main,
            'accepted_closure':accepted,'pr_closure':pr}
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT/'source-closure-comparison.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('accepted_closure','pr_closure','owned','accepted_external_modules','pr_external_modules')},indent=2))
finally:
    for reader in readers.values(): reader.close()
