"""Independent bounded read-only verification of the 17+2 transport packets."""
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import resource
import sys
import tarfile
import zipfile

if not __debug__:
    raise SystemExit('Optimized Python is not permitted')
resource.setrlimit(resource.RLIMIT_AS, (512*1024*1024, 512*1024*1024))
BASE = Path('/tmp/jain-0d075')
R17 = BASE/'downloads/families17'
E17 = R17/'extracted/evidence'
R2 = BASE/'homeomorph-two-family-recovered'
E2 = R2/'extracted/evidence'
CURRENT = BASE/'frontier-source/repo'
OUT = BASE/'claims-review'
PARTS = {'.olean','.olean.private','.olean.server','.ilean','.ir','.ir.sig'}
COMPILER = 'db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
BASELINE = '95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c'
SPEC = '70a371099a335dbed9303c67e3c09abd15ff9ca484d70612c973d563bb954964'
INVENTORY = '5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216'

def unique(pairs):
    d={}
    for k,v in pairs:
        if k in d: raise ValueError('duplicate JSON key '+k)
        d[k]=v
    return d

def readj(p):
    return json.loads(Path(p).read_text(),object_pairs_hook=unique)

def sha_stream(f):
    h=hashlib.sha256(); n=0
    while True:
        b=f.read(1024*1024)
        if not b: break
        h.update(b);n+=len(b)
    return {'bytes':n,'sha256':h.hexdigest()}

def digest(p):
    p=Path(p);a=p.stat()
    with p.open('rb') as f: result=sha_stream(f)
    b=p.stat()
    assert (a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns)==(b.st_dev,b.st_ino,b.st_size,b.st_mtime_ns),p
    return result

def match(p, expected):
    actual=digest(p)
    assert all(actual[k]==expected[k] for k in ('bytes','sha256') if k in expected),(str(p),actual,expected)
    return actual

def git_sha(p):
    p=Path(p);h=hashlib.sha1(('blob '+str(p.stat().st_size)+'\0').encode())
    with p.open('rb') as f:
        while b:=f.read(1024*1024):h.update(b)
    return h.hexdigest()

def tar_members(p, extracted, expected_count):
    members={}; directories=[]
    with tarfile.open(p,'r|') as t:
        for x in t:
            path=PurePosixPath(x.name)
            assert not path.is_absolute() and '..' not in path.parts,x.name
            assert path.parts[0]=='evidence',x.name
            if x.isdir():directories.append(x.name);continue
            assert x.isfile() and not x.issym() and not x.islnk(),x.name
            rel='/'.join(path.parts[1:]);assert rel and rel not in members,rel
            with t.extractfile(x) as f:v=sha_stream(f)
            assert v['bytes']==x.size
            assert match(extracted/rel,v)==v
            members[rel]=v
    assert len(members)==expected_count,len(members)
    index=readj(extracted/'member-inventory.json')['files']
    assert set(index)==set(members)-{'member-inventory.json'},(set(index)^set(members))
    assert all(members[k]==v for k,v in index.items())
    return members

def normalize(p):
    name=PurePosixPath(p).name
    if name in ('lake-manifest.json','lakefile.toml','lean-toolchain'):
        return 'config:'+name
    if '/lib/lean/' in p:
        rel=p.rsplit('/lib/lean/',1)[1]
        for suffix in sorted(PARTS,key=len,reverse=True):
            if rel.endswith(suffix):return 'artifact:'+rel[:-len(suffix)].replace('/','.')+suffix
        raise ValueError('unknown artifact '+p)
    if p.endswith('.lean'):
        for prefix in ('JainFirst','Mathlib','TauCeti'):
            marker='/'+prefix+'/'
            if marker in p:return 'source:'+prefix+'.'+p.rsplit(marker,1)[1][:-5].replace('/','.')
    raise ValueError('unknown original input '+p)

def expected_inputs(baseline,spec,home):
    result={}
    def add(k,v):
        assert k not in result or result[k]==v,(k,v,result.get(k))
        result[k]=v
    for name,v in spec['configurations'].items():add('config:'+name,v)
    for name,v in baseline['selected_modules'].items():add('source:'+name,v['source_sha256'])
    for name,v in baseline['external_boundaries'].items():add('source:'+name,v['source_sha256'])
    for name,parts in baseline['expected_artifacts'].items():
        for suffix,v in parts.items():add('artifact:'+name+suffix,v)
    for group in (spec['modules'],home['project_modules'],home['additional_external_boundaries']):
        for name,v in group.items():
            add('source:'+name,v['source_sha256'])
            for suffix,h in v.get('expected_artifacts',v.get('artifacts',{})).items():add('artifact:'+name+suffix,h)
    return result

def verify_receipt(root,name,entry,expected,oldinventory):
    rel='build/receipts/'+name+'.json'
    rp=root/'original/checkpoint/subset'/rel
    r=readj(rp)
    assert r['module']==name and r['exit_code']==0 and r['stable'] is True and r['all_six_artifacts'] is True,name
    assert r['compilerDistribution']['lean_binary_sha256']==COMPILER
    assert r['source_and_imports_before']==r['source_and_imports_after']
    assert oldinventory['accepted_modules'][name]['receipt']==rel
    assert oldinventory['accepted_modules'][name]['source_and_imports']==r['source_and_imports_after']
    assert oldinventory['accepted_modules'][name]['warningAsError']==r['warningAsError']
    match(rp,oldinventory['files'][rel])
    log=root/'original/checkpoint/subset/build/logs'/(name+'.log')
    match(log,{'sha256':r['log_sha256']})
    match(log,oldinventory['files']['build/logs/'+name+'.log'])
    assert len(r['artifacts'])==6
    stems=set();parts={};nbytes=0
    for path,v in r['artifacts'].items():
        found=[x for x in PARTS if path.endswith('/'+name.replace('.','/')+x)]
        assert len(found)==1,(name,path)
        suffix=found[0];parts[suffix]=v;stems.add(path[:-len(name.replace('.','/'))-len(suffix)])
        relpart='unit-vector-flows-lean/.lake/build/lib/lean/'+name.replace('.','/')+suffix
        p=root/'original/checkpoint/subset'/relpart
        q=match(p,{'sha256':v});match(p,oldinventory['files'][relpart]);nbytes+=q['bytes']
    assert set(parts)==PARTS and len(stems)==1
    assert parts==entry['expected_artifacts']
    n={}
    for path,v in r['source_and_imports_after'].items():
        k=normalize(path);assert k not in n or n[k]==v
        assert expected.get(k)==v,(name,k,v,expected.get(k));n[k]=v
    command=r['command'];assert command[0].endswith('/bin/lean')
    assert command[-1].endswith('/'+name.replace('.','/')+'.lean')
    assert '-o' in command and '-i' in command and any(x.startswith('-j') for x in command)
    sourcepath=name.replace('.','/')+'.lean'
    match(root/'proof-source'/sourcepath,{'sha256':entry['source_sha256']})
    match(CURRENT/sourcepath,{'sha256':entry['source_sha256']})
    return n,{'receipt_sha256':digest(rp)['sha256'],'log_sha256':r['log_sha256'],'source_sha256':entry['source_sha256'],'parts':parts,'physical_part_bytes':nbytes,'warningAsError':r['warningAsError'],'original_ci':r['ciExecution']}

def main():
    match(E17/'transfer-spec.json',{'sha256':SPEC})
    match(E17/'exact-baseline-requirements.json',{'sha256':BASELINE})
    match(E17/'original/checkpoint/inventory.json',{'sha256':INVENTORY,'bytes':30078125})
    match(E17/'executed-helper/stream_json_tables.py',{'sha256':'4161c2ecba5b5a3cdae2d7c71c6bc5c8fc11c4c0ec4bb56d22c36efe8b0caeec'})
    spec=readj(E17/'transfer-spec.json');baseline=readj(E17/'exact-baseline-requirements.json');home=readj(E2/'transfer-requirements.json')
    assert len(spec['modules'])==17 and len(spec['selected_checkpoint_members'])==136
    match(R17/'provider.zip',{'bytes':13544193,'sha256':'2bcf08a55f9d9ce03fbce80057f2a836c89d73530fe929ae013c071d5c447e3e'})
    with zipfile.ZipFile(R17/'provider.zip') as z:
        assert set(z.namelist())=={'evidence.sha256','evidence.tar.gz'}
        with z.open('evidence.tar.gz') as f:tar_gz=sha_stream(f)
        assert tar_gz['sha256']=='e9f9e1ecbeb20959dbf7ace2804f0a55f90e7b37236f097a6f58309fb8371abd'
        assert z.read('evidence.sha256').decode().split()[0]==tar_gz['sha256']
        match(R17/'evidence.tar.gz',tar_gz)
    with gzip.open(R17/'evidence.tar.gz','rb') as f:rawtar=sha_stream(f)
    assert rawtar=={'bytes':56360960,'sha256':'a684aeaf9818ce32a4db8698ffa98fd13b60337ea0ff80bff7e65a8bf43b3b7c'}
    match(R17/'evidence.tar',rawtar)
    members17=tar_members(R17/'evidence.tar',E17,169)
    for rel,v in spec['selected_checkpoint_members'].items():match(E17/'original/checkpoint/subset'/rel,v)
    for rel,sha in {'extract.py':'14994c9c4fc929e203c2bfcaf40605e820adf74e9d63074233ee210482694f10','transport.py':'f41f0556113c2fa4f0d85437815dca410ebb0cea060c8f09bb81ec1e35ff3440'}.items():match(E17/'executed-helper'/rel,{'sha256':sha})
    status=readj(E17/'status.json')
    assert status['status']=='selected-original-families-physically-authenticated' and status['failure'] is None
    assert not status['compiler_invoked'] and not status['cache_installed'] and not status['git_writes']
    assert status['producer']['GITHUB_SHA']=='51f9aabb956f8222735d0522f4b21e9a7a82fb7e'
    assert status['producer']['GITHUB_RUN_ID']=='48464499389'
    # Authenticate the separate two-family packet and its exact seven Git chunks.
    pm=readj(R2/'parts-manifest.json');assert len(pm['parts'])==7
    joined=hashlib.sha256();nb=0
    for i,row in enumerate(pm['parts']):
        assert row['index']==i
        p=R2/row['file'];match(p,row);assert git_sha(p)==row['git_blob_sha1']
        with p.open('rb') as f:
            while b:=f.read(65536):joined.update(b);nb+=len(b)
    assert joined.hexdigest()==pm['archive_sha256']=='62738fe287b0a486196a2517be04a78adbcc7fa4257e1fefeaf75bd3b04324cd'
    assert nb==pm['archive_bytes']==420432
    match(R2/'homeomorph-two-families.tar.gz',{'bytes':nb,'sha256':joined.hexdigest()})
    with gzip.open(R2/'homeomorph-two-families.tar.gz','rb') as f:home_raw=sha_stream(f)
    assert home_raw=={'bytes':1361920,'sha256':'b731e223a51cf6da529552ff0734944ae1c28ef64a2ed5866c95edfb0ee59e0c'}
    match(R2/'evidence.tar',home_raw);members2=tar_members(R2/'evidence.tar',E2,32)
    assert digest(E2/'member-inventory.json')['sha256']==pm['member_index_sha256']
    for rel,origin in home['origins'].items():match(E2/rel,origin)
    assert len(home['project_modules'])==2 and len(home['additional_external_boundaries'])==2
    assert all(x['actual_compiled_external_bodies_in_this_package'] is False for x in home['additional_external_boundaries'].values())
    for name,row in home['additional_external_boundaries'].items():match(E2/'external-source'/(name.replace('.','/')+'.lean'),{'sha256':row['source_sha256']})
    # Select exact original inventory entries with a bounded complete-EOF parser.
    reader_spec=importlib.util.spec_from_file_location('bounded_reader',E17/'executed-helper/stream_json_tables.py')
    reader=importlib.util.module_from_spec(reader_spec);reader_spec.loader.exec_module(reader)
    all_modules=set(spec['modules'])|set(home['project_modules'])
    selected=set(spec['selected_checkpoint_members'])
    for name in home['project_modules']:
        selected|={'build/receipts/'+name+'.json','build/logs/'+name+'.log'}
        selected|={'unit-vector-flows-lean/.lake/build/lib/lean/'+name.replace('.','/')+s for s in PARTS}
    oldinventory,counts=reader.select_nested_tables(E17/'original/checkpoint/inventory.json',{'files':selected,'accepted_modules':all_modules})
    assert counts=={'accepted_modules':3202,'files':26629}
    assert set(oldinventory['files'])==selected and set(oldinventory['accepted_modules'])==all_modules
    expected=expected_inputs(baseline,spec,home);union17={};union2={};review={}
    for root,group,union in ((E17,spec['modules'],union17),(E2,home['project_modules'],union2)):
        for name,entry in group.items():
            n,result=verify_receipt(root,name,entry,expected,oldinventory);review[name]=result
            for k,v in n.items():assert k not in union or union[k]==v;union[k]=v
    assert len(union17)==489
    assert union17==readj(E17/'record-reconciliation.json')['original_input_union']
    for name,sha in spec['configurations'].items():
        match(E17/'proof-source'/name,{'sha256':sha});match(E2/'proof-source'/name,{'sha256':sha});match(CURRENT/name,{'sha256':sha})
    for k,v in union2.items():assert k not in union17 or union17[k]==v
    result={'schema':'jain-0d075-dependency-transports-independent-physical-review/v1','status':'PASS exact original17+2 transport bodies and receipt compatibility; not consumer namespace or proof acceptance','source_reference':'d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231','families17':{'provider_artifact':16363460868,'run':48464499389,'helper':'51f9aabb956f8222735d0522f4b21e9a7a82fb7e','zip':digest(R17/'provider.zip'),'tar_gz':tar_gz,'raw_tar':rawtar,'regular_members':len(members17),'selected_original_members':136,'compiler_parts':102,'original_input_union':len(union17)},'homeomorph2':{'archive':digest(R2/'homeomorph-two-families.tar.gz'),'raw_tar':home_raw,'regular_members':len(members2),'original_compiler_parts':12,'git_chunks':7,'original_input_union':len(union2),'external_compiled_families_not_included':sorted(home['additional_external_boundaries'])},'original_checkpoint_inventory':{'sha256':INVENTORY,'counts':counts,'selected_modules':19,'selected_files':len(selected)},'reviewed_modules':review,'compiler_record_identity':COMPILER,'baseline_requirements_sha256':BASELINE,'no_current_compiler_invocation':True,'no_cache_or_namespace_mutation':True,'limitations':['The entire historical1.04GB ZIP was authenticated by the independently reviewed hosted extractor; this independent local replay checks its resulting original selected bytes and pinned complete inventory, without redownloading that original ZIP.','All19 current project sources and3 configurations were physically rehashed. Recorded imports reconcile exactly against baseline plus these19 families and two named TauCeti boundaries; their full current external/project bodies remain the later consumer admission responsibility.','No cache hit, original receipt warning flag, transport, source identity or prior diagnostic grants mathematical acceptance. All13 owned roots plus exhaustive audit and independent original-contract review remain required.'],'max_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
    OUT.mkdir(exist_ok=True)
    (OUT/'dependency-transports-independent-physical-review.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    (OUT/'dependency-transports-independent-members.json').write_text(json.dumps({'families17':members17,'homeomorph2':members2},sort_keys=True,indent=2)+'\n')
    print(json.dumps({'status':result['status'],'families17':result['families17'],'homeomorph2':result['homeomorph2'],'original_checkpoint_inventory':result['original_checkpoint_inventory'],'max_rss_kib':result['max_rss_kib']}))

if __name__=='__main__':main()
