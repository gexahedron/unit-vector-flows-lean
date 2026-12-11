#!/usr/bin/env python3
"""Authenticate a private current-source dependency namespace after restart.

No cache hit is acceptance. Owned roots are never inherited. The common fresh
driver and exhaustive independent audit remain the final compiler gates.
"""
import importlib.util, json, os, subprocess, time
from pathlib import Path
import diagnostic as d

ROOT=d.BASE/'qualified-complete'
NS=ROOT/'namespace'
AUTH=Path('/workspace/scratch/c70ead4e90cf/lean-build/runtime-authentication.json')
MANIFEST=d.REPO/'ci/lean/contributions/continuation-limit-uniqueness-20261209-268b.json'

def main():
    ROOT.mkdir(exist_ok=False); NS.mkdir()
    (ROOT/'qualifier.py').write_bytes(Path(__file__).read_bytes())
    (ROOT/'diagnostic-helper.py').write_bytes(Path(d.__file__).read_bytes())
    spec=json.loads(MANIFEST.read_text()); owned=set(spec['roots'])|set(spec['audits'])
    assert len(owned)==8 and all(m.startswith(d.PREFIX) for m in owned)
    expected={}; measured={}; errors=[]
    def offer(p,h):
        p=Path(p); key=str(p)
        assert key not in expected or expected[key]==h, ('conflicting expected digest',key)
        expected[key]=h
        if key not in measured: measured[key]=d.sha(p)
        assert measured[key]==h,('input bytes changed',key,h,measured[key])
    for p,h in d.PINNED.items(): offer(d.PRODUCER/p,h)
    offer(d.EXTERNAL,'de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a')
    offer(d.PRODUCER/'control/native-hydration.json','e4df460dd687c1f2fe33211af5e665c6f5938c899d0c46239a4aa96d23b8b2e4')
    provenance=json.loads((d.PRODUCER/'control/provenance.json').read_text())
    assert provenance['proof_commit']=='0ac9ed514b9c7d2f98629ae96fb9babfed430372'
    assert provenance['workflow']['GITHUB_RUN_ID']=='48236704589'
    assert provenance['workflow']['GITHUB_RUN_ATTEMPT']=='1'
    assert provenance['workflow']['GITHUB_WORKFLOW_SHA']=='3ff45b9f05951aacf3dc135c699414582e655c1d'
    hydration=json.loads((d.PRODUCER/'control/native-hydration.json').read_text())
    assert hydration['exit_code']==0 and hydration['project_compilation_permitted'] is False
    assert '--no-build' in hydration['command'] and '--rehash' in hydration['command']
    for p,h in provenance['identity']['configuration'].items(): offer(d.REPO/p,h)
    auth=json.loads(AUTH.read_text())
    assert auth['status']=='passed' and not auth['errors']
    assert auth['archive_sha256']=='2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb'
    assert auth['compiler_sha256']==provenance['identity']['compiler_sha256']
    offer(AUTH,d.sha(AUTH)); offer(auth['provider_metadata'],auth['provider_sha256'])
    runtime={}; omitted=[]
    for relative,row in auth['files'].items():
        p=d.RUNTIME/relative
        if not p.exists():
            allowed=p.suffix in ('.a','.o') or (relative.startswith('bin/') and relative not in ('bin/lean','bin/lake')) or relative=='share/lean/lean.mk'
            assert allowed,('required runtime member missing',relative)
            omitted.append(relative); continue
        if row['kind']=='symlink': assert p.is_symlink() and os.readlink(p)==row['target'],relative
        else: assert p.is_file() and p.stat().st_size==row['bytes'],relative
        offer(p,row['sha256']); runtime[relative]=row
    extra={str(p.relative_to(d.RUNTIME)) for p in d.RUNTIME.rglob('*') if p.is_file() or p.is_symlink()}-set(auth['files'])
    assert extra <= {'official-release-extraction.json'},extra
    d.write(ROOT/'runtime.json',{'status':'verified','archive_sha256':auth['archive_sha256'],'compiler_sha256':auth['compiler_sha256'],'verified':runtime,'omitted_nonruntime_members':omitted,'authentication_source_sha256':d.sha(AUTH)})
    print('Runtime authenticated: '+str(len(runtime))+' members',flush=True)
    packages=json.loads((d.REPO/'lake-manifest.json').read_text())['packages']; package_heads={}
    for p in packages:
        head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=d.PACKAGES/p['name'],text=True).strip()
        assert head==p['rev'],p['name']; package_heads[p['name']]=head
    graph=json.loads((d.PRODUCER/'control/source-graph.json').read_text())['modules']
    old=json.loads((d.PRODUCER/'run/strict-inherited.json').read_text()); assert old['inputs_stable'] is True
    facets={p.split('/strict/',1)[1]:v['sha256'] for p,v in old['borrowed'].items()}
    ext=json.loads(d.EXTERNAL.read_text()); closure={}; ordered=[]
    def visit(m):
        if m in closure or m.split('.')[0] in ('Init','Lean','Std','Lake'): return
        p=d.source(m); deps=d.imports(p); closure[m]={'source':str(p),'source_sha256':d.sha(p),'imports':deps}
        for n in deps: visit(n)
        ordered.append(m)
    for m in sorted(owned): visit(m)
    modules={}; missing=[]
    for m in ordered:
        row=closure[m]
        if m in owned: missing.append(m); continue
        offer(row['source'],row['source_sha256'])
        prefix=m.replace('.','/')
        if m.startswith('JainFirst.'):
            g=graph.get(m)
            okay=g is not None and g['source_sha256']==row['source_sha256'] and set(g['project_imports'])=={n for n in row['imports'] if n.startswith('JainFirst.')}
            if okay:
                for p,h in g['source_inputs'].items():
                    current=d.remap(p)
                    if d.sha(current)!=h: okay=False
                    else: offer(current,h)
            files={s:(d.BODIES/(prefix+s),facets.get(prefix+s)) for s in d.PARTS}
            okay=okay and all(p.is_file() and h is not None for p,h in files.values())
            okay=okay and all(n in modules for n in row['imports'] if n.startswith('JainFirst.'))
            if not okay: missing.append(m); continue
            kind='source-compatible-39a2-project-dependency'
        else:
            e=ext[m]; assert e['source_sha256']==row['source_sha256'],m
            files={s:(d.remap(e['artifacts'][s]['path']),e['artifacts'][s]['sha256']) for s in d.PARTS}
            kind='authenticated-external-dependency'
        for p,h in files.values(): offer(p,h)
        modules[m]={'kind':kind,**row,'outputs':{s:{'path':str(p),'sha256':h} for s,(p,h) in files.items()}}
        for s,(p,h) in files.items():
            target=NS/(prefix+s); target.parent.mkdir(parents=True,exist_ok=True); target.symlink_to(p)
    d.write(ROOT/'source-graph.json',{'owned':sorted(owned),'modules':closure,'order':ordered})
    d.write(ROOT/'qualification.json',{'status':'qualified-dependency-progress-only','acceptance':'none','source_commit':subprocess.check_output(['git','rev-parse','HEAD'],cwd=d.REPO,text=True).strip(),'producer':provenance,'packages':package_heads,'modules':modules,'missing':missing,'input_hashes':expected,'qualifier_sha256':d.sha(__file__),'helper_sha256':d.sha(d.__file__)})
    d.write(ROOT/'summary.json',{'status':'qualified-dependency-progress-only','acceptance':'none','closure_modules':len(closure),'qualified_modules':len(modules),'qualified_project_modules':sum(m.startswith('JainFirst.') for m in modules),'missing':missing,'runtime_verified':len(runtime),'expected_files':len(expected),'qualification_sha256':d.sha(ROOT/'qualification.json')})
    print((ROOT/'summary.json').read_text(),flush=True)

if __name__=='__main__': main()
