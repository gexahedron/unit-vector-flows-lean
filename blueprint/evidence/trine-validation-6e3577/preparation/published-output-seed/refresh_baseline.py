#!/usr/bin/env python3
"""Refresh an isolated blueprint baseline from authenticated text/binary bytes."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, shutil, subprocess, time, re
from payload_bytes import decode_verified_payload
from published_outputs import seed_unchanged_output
OUTPUTS=('blueprint/index.html','blueprint/dependency_graph.svg','blueprint/archived.html','blueprint/bundled.html')
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def dump(p,x):
    p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')
def path(root,name):
    q=PurePosixPath(name)
    if q.is_absolute() or '..' in q.parts:raise ValueError(name)
    p=root/name
    if not p.resolve().is_relative_to(root.resolve()) or p.is_symlink():raise ValueError(name)
    return p
def tree_oid(files,modes):
    root={}
    for name,oid in files.items():
        parts=name.split('/');node=root
        for part in parts[:-1]:node=node.setdefault(part,{})
        node[parts[-1]]=(modes.get(name,'100644'),oid)
    def calc(node):
        rows=[]
        for name,value in node.items():
            is_tree=isinstance(value,dict)
            oid=calc(value) if is_tree else value[1]
            mode='40000' if is_tree else value[0]
            rows.append((name.encode()+(b'/' if is_tree else b''),mode.encode()+b' '+name.encode()+b'\0'+bytes.fromhex(oid)))
        data=b''.join(x[1] for x in sorted(rows))
        return hashlib.sha1(b'tree '+str(len(data)).encode()+b'\0'+data).hexdigest()
    return calc(root)
def main():
    a=argparse.ArgumentParser();a.add_argument('--delta',required=True);a.add_argument('--payload',required=True);a.add_argument('--protected-inventory',required=True)
    opt=a.parse_args();delta=json.loads(Path(opt.delta).read_text());old=Path(delta['baseSnapshot']).resolve();new=Path(delta['targetSnapshot']).resolve();meta=new/'snapshot-provenance'
    assert old!=new and not new.is_relative_to(old) and not old.is_relative_to(new)
    assert delta['status']=='ahead' and len(delta['files'])<300
    oldmeta=old/'snapshot-provenance';oldmat=json.loads((oldmeta/'materialization.json').read_text())
    assert oldmat['baseCommit']==delta['baseCommit'] and not oldmat['missing']
    expected=json.loads((oldmeta/'expected-git-blobs.json').read_text())
    prior_expected=dict(expected)
    modes={}
    if (oldmeta/'expected-git-modes.json').exists():modes=json.loads((oldmeta/'expected-git-modes.json').read_text())
    else:
        t=json.loads((oldmeta/'prior-blueprint-tree.json').read_text())
        modes={'blueprint/'+e['path']:e['mode'] for e in t['tree'] if e['type']=='blob'}
    guarded={p.relative_to(old).as_posix():sha(p.read_bytes()) for p in old.rglob('*') if p.is_file()}
    assert not any(p.is_symlink() for p in old.rglob('*'))
    protected=Path(opt.protected_inventory).resolve();protected_hash=sha(protected.read_bytes())
    for name,r in oldmat['files'].items():assert sha(path(old,name).read_bytes())==r['sha256'],name
    groups={}
    target={e['path']:e for e in delta['targetTree']['tree']}
    for group in ('JainFirst','blueprint'):
        fs={n[len(group)+1:]:h for n,h in expected.items() if n.startswith(group+'/')}
        ms={n[len(group)+1:]:h for n,h in modes.items() if n.startswith(group+'/')}
        assert tree_oid(fs,ms)==oldmat[group+'TreeSha'],group
        groups[group]=(fs,ms)
    for row in delta['files']:
        name=row['path'];assert row['status'] in ('added','modified'),row
        expected[name]=row['gitBlobSha']
        for group,(fs,ms) in groups.items():
            if name.startswith(group+'/'):fs[name[len(group)+1:]]=row['gitBlobSha']
    for e in delta['targetTree']['tree']:
        if e['type']=='blob':expected[e['path']]=e['sha'];modes[e['path']]=e['mode']
    trees={}
    for group,(fs,ms) in groups.items():
        got=tree_oid(fs,ms);assert got==target[group]['sha'],group
        trees[group]={'gitTreeSha':got,'trackedBlobs':len(fs)}
    assert oldmat['paperTreeSha']==target['paper']['sha']
    # Preserve the old snapshot. Only independent copies enter the new baseline.
    for name in guarded:
        if name.startswith('snapshot-provenance/'):continue
        dst=path(new,name);dst.parent.mkdir(parents=True,exist_ok=True)
        seeded=name in OUTPUTS and seed_unchanged_output(old,dst,name,prior_expected[name],expected[name],delta['baseCommit'])
        if not seeded:shutil.copyfile(old/name,dst)
    records={n:dict(r,copiedFrom=str(old/n)) for n,r in oldmat['files'].items()}
    payload=json.loads(Path(opt.payload).read_text());wanted={r['path']:r for r in delta['files']+delta.get('extraInputs',[])}
    assert {r['path'] for r in payload}==set(wanted) and len(payload)==len(wanted)
    changed=[]
    for row in payload:
        name=row['path'];assert expected[name]==wanted[name]['gitBlobSha'],name
        data=decode_verified_payload(row,expected[name])
        dst=path(new,name);dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
        record={'bytes':len(data),'sha256':sha(data),'gitBlobSha':blob(data),'copiedFrom':'GitHub immutable '+delta['targetCommit']+':'+name}
        if name not in OUTPUTS:records[name]=record
        changed.append(dict(wanted[name],sha256=sha(data),bytes=len(data),priorSha256=oldmat['files'].get(name,{}).get('sha256')))
    pub={}
    for name in OUTPUTS+('blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json'):
        data=path(new,name).read_bytes();assert blob(data)==expected[name],name
        dst=meta/'published'/name;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
        pub[name]={'bytes':len(data),'sha256':sha(data),'gitBlobSha':blob(data),'savedPath':str(dst)}
    dump(meta/'published/manifest.json',{'baseCommit':delta['targetCommit'],'files':pub})
    mat={'baseCommit':delta['targetCommit'],'previousBaselineCommit':delta['baseCommit'],'fileCount':len(records),'totalInputBytes':sum(r['bytes'] for r in records.values()),'files':records,'missing':{},'method':'Independent copies; immutable Git delta; both changed subtree IDs reconstructed.','JainFirstTreeSha':target['JainFirst']['sha'],'blueprintTreeSha':target['blueprint']['sha'],'paperTreeSha':target['paper']['sha']}
    dump(meta/'materialization.json',mat);dump(meta/'expected-git-blobs.json',expected);dump(meta/'expected-git-modes.json',modes)
    dump(meta/'changed-source-manifest.json',{'baseCommit':delta['baseCommit'],'targetCommit':delta['targetCommit'],'treeVerification':trees,'changes':changed})
    dump(meta/'protected-artifacts-before.json',{'baseSnapshot':str(old),'files':guarded,'proofSourceInventory':{'path':str(protected),'sha256':protected_hash}})
    started=time.monotonic();run=subprocess.run(['python3','blueprint/build.py'],cwd=new,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True);(meta/'baseline-build.log').write_text(run.stdout);print(run.stdout,end='');assert run.returncode==0
    aliases=[]
    for name,r in records.items():
        p=path(new,name);assert sha(p.read_bytes())==r['sha256'],name
        src=Path(r['copiedFrom'])
        if src.is_absolute() and src.exists() and (src.stat().st_dev,src.stat().st_ino)==(p.stat().st_dev,p.stat().st_ino):aliases.append(name)
    assert not aliases
    assert {p.relative_to(old).as_posix() for p in old.rglob('*') if p.is_file()}==set(guarded)
    for name,h in guarded.items():assert sha((old/name).read_bytes())==h,name
    assert sha(protected.read_bytes())==protected_hash
    nodes={n['id']:n for n in json.loads((new/'blueprint/milestones.json').read_text())['nodes']};prior={n['id']:n for n in json.loads((old/'blueprint/milestones.json').read_text())['nodes']}
    cat={n['id']:n for n in json.loads((new/'blueprint/atomic/catalogue.json').read_text())['nodes']}
    assert nodes.keys()==prior.keys() and all(n['needs']==prior[i]['needs'] and cat[i]==n for i,n in nodes.items())
    ours=['ordinary-low-dimensional-compactification--trine-'+x for x in ('equation-passage','compactness-selection','index-two-breaking')]
    # Later independent publications may already have accepted a predecessor.
    # Preserve the exact pinned main statuses; never synthesize an acceptance here.
    assert all(i in nodes for i in ours)
    frozen={}
    for name in ('frozen.json','frozen_layout.json','frozen.lock.json','layout_areas.json','archived.json','atomic/before-milestones.json','pruning/manifest.json','pruning/catalogue.json','pruning/decisions.json','pruning/before-milestones.json'):
        p='blueprint/'+name;assert (new/p).read_bytes()==(old/p).read_bytes(),p;frozen[p]=sha((new/p).read_bytes())
    before=json.loads((old/'blueprint/atomic/manifest.json').read_text())['preserved'];after=json.loads((new/'blueprint/atomic/manifest.json').read_text())['preserved']
    assert all(after.get(n)==h for n,h in before.items())
    audit=json.loads((new/'blueprint/evidence/complete-source-audit.json').read_text())
    for n,h in audit['sourceSha256'].items():assert sha(path(new,n).read_bytes())==h,n
    outputs={}
    for name in OUTPUTS:
        data=(new/name).read_bytes();pinned=(meta/'published'/name).read_bytes();r={'sha256':sha(data),'gitBlobSha':blob(data),'publishedSha256':sha(pinned),'matchesPinnedPublishedBytes':data==pinned}
        if name.endswith('/index.html'):
            pat=rb'"generated": "[^"]+"';a,an=re.subn(pat,b'"generated": "<timestamp>"',data);b,bn=re.subn(pat,b'"generated": "<timestamp>"',pinned);assert an==bn==1 and a==b;r['matchesPinnedExceptGeneratedTimestamp']=True;r['normalizedSha256']=sha(a)
        else:assert data==pinned,name
        outputs[name]=r
    receipt={'baseCommit':delta['targetCommit'],'previousBaselineCommit':delta['baseCommit'],'command':'python3 blueprint/build.py','exitCode':0,'elapsedSeconds':round(time.monotonic()-started,3),'scope':'Baseline only; no proof acceptance or status editing.','materializationManifestSha256':sha((meta/'materialization.json').read_bytes()),'changedSourceManifestSha256':sha((meta/'changed-source-manifest.json').read_bytes()),'publishedManifestSha256':sha((meta/'published/manifest.json').read_bytes()),'materializedInputFiles':len(records),'materializedInputBytes':mat['totalInputBytes'],'activeSourceSha256Entries':len(audit['sourceSha256']),'inputChangesAfterBuild':[],'sharedInodeAliases':aliases,'protectedOldBaselineFiles':len(guarded),'protectedOldBaselineChanges':[],'protectedProofSourceInventory':{'path':str(protected),'sha256':protected_hash},'nodes':len(nodes),'arrows':sum(len(n['needs']) for n in nodes.values()),'statusCounts':{s:sum(n['status']==s for n in nodes.values()) for s in ('proved','open','conditional')},'statusDeltaAlreadyOnPinnedMain':{i:{'before':prior[i]['status'],'after':n['status']} for i,n in nodes.items() if prior[i]['status']!=n['status']},'claimedActionStatuses':{i:nodes[i]['status'] for i in ours},'frozenLayoutAndArchiveBytePreservation':frozen,'buildLogSha256':sha((meta/'baseline-build.log').read_bytes()),'outputs':outputs}
    dump(meta/'baseline-verification.json',receipt)
    print(json.dumps({k:v for k,v in receipt.items() if k not in ('outputs','frozenLayoutAndArchiveBytePreservation')},indent=2))
    print('Receipt SHA256',sha((meta/'baseline-verification.json').read_bytes()))
if __name__=='__main__':main()

