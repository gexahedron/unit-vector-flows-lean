#!/usr/bin/env python3
"""Fresh SOURCE-ONLY recovery witness; never compiles a project theorem."""
import argparse
import collections
import datetime
import gzip
import hashlib
import json
import os
import pathlib
import subprocess
import sys

HERE=pathlib.Path(__file__).resolve().parent
arguments=argparse.ArgumentParser(description=__doc__)
arguments.add_argument('--repo',type=pathlib.Path,required=True)
arguments.add_argument('--donor',type=pathlib.Path,required=True)
arguments.add_argument('--toolchain',type=pathlib.Path,required=True)
arguments.add_argument('--output',type=pathlib.Path,required=True)
args=arguments.parse_args()
BASE=args.output.resolve();BASE.mkdir(parents=True,exist_ok=True)
REPO=args.repo.resolve()
DONOR=args.donor.resolve()
TOOLCHAIN=args.toolchain.resolve()
LEAN=TOOLCHAIN/'bin/lean'
SOURCE_COMMIT='481df1b25d8aded0a1f9bfd00cad92abd284899d'
EXPECTED_COMPILER='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
SHORT=['Isolation','IsolationAudit','Concentration','Profiles','ProfilesLiteral','Necks','Convergence','Finiteness','FinitenessLiteral','Aligned','Audit']
PRIMARY=['JainFirst.Pairwise.NativeCylindricalRigid'+s for s in SHORT]
AUXILIARY=['JainFirst.Unconditional.CrossBlock.Mass.BubbleCostSphere','JainFirst.Unconditional.CrossBlock.Mass.Audit','JainFirst.Unconditional.CrossBlock.Compactness.AuditP9','JainFirst.Unconditional.CrossBlock.NodeSummaryAudit']
ROOTS=PRIMARY+AUXILIARY
SPHERE=AUXILIARY[0]
ENV=dict(os.environ,GIT_OPTIONAL_LOCKS='0')
CONFIG_NAMES=['lean-toolchain','lake-manifest.json','lakefile.toml']

def digest(b):return hashlib.sha256(b).hexdigest()
def compact(v):return json.dumps(v,separators=(',',':'),ensure_ascii=False).encode()
def git(root,*args):return subprocess.check_output(['git','-C',str(root),*args],env=ENV)
def git_blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def source_tree(root,ref):
    rows={}
    for entry in git(root,'ls-tree','-rz','--full-tree',ref).split(b'\0'):
        if not entry:continue
        header,path=entry.split(b'\t',1);mode,kind,sha=header.split()
        if kind==b'blob':rows[path.decode()]=sha.decode()
    return rows
def write(name,obj,pretty=False):
    data=(json.dumps(obj,indent=2,ensure_ascii=False)+'\n').encode() if pretty else compact(obj)+b'\n'
    (BASE/name).write_bytes(data);return digest(data)

collector_sha=digest(pathlib.Path(__file__).read_bytes())
manifest=json.loads((REPO/'lake-manifest.json').read_text())
head_before=git(REPO,'rev-parse','HEAD').decode().strip()
compiler=digest(LEAN.read_bytes());assert compiler==EXPECTED_COMPILER
version=subprocess.check_output([str(LEAN),'--version'],text=True).strip()
project_tree=source_tree(REPO,SOURCE_COMMIT)
configs={name:digest((REPO/name).read_bytes()) for name in CONFIG_NAMES}
assert all(git_blob((REPO/name).read_bytes())==project_tree[name] for name in CONFIG_NAMES)
origins={'project':{'kind':'project','sourceRoot':str(REPO),'referenceCommit':SOURCE_COMMIT}}
trees={'project':project_tree};search=[('project',REPO)];pins=[]
for spec in manifest['packages']:
    name=spec['name'];root=DONOR/'.lake/packages'/name
    rev=git(root,'rev-parse','HEAD').decode().strip()
    dirty=git(root,'status','--porcelain','--untracked-files=no').decode()
    assert rev==spec['rev'] and not dirty, 'Dependency pin or tracked source mismatch: '+name
    origins[name]={'kind':'package','sourceRoot':str(root),'referenceCommit':rev}
    trees[name]=source_tree(root,rev);search.append((name,root))
    pins.append({'name':name,'revision':rev,'trackedWorktreeClean':True})
origins['core']={'kind':'core','sourceRoot':str(TOOLCHAIN/'src/lean'),'release':'leanprover/lean4:v4.36.0','sourceBinding':'Fresh source-file hashes from the installed distribution; historical core output bytes are not revalidated.'}
origins['lake-core']={'kind':'core','sourceRoot':str(TOOLCHAIN/'src/lean/lake'),'release':'leanprover/lean4:v4.36.0','sourceBinding':'Fresh source-file hashes from the installed distribution; historical core output bytes are not revalidated.'}
search += [('core',TOOLCHAIN/'src/lean'),('lake-core',TOOLCHAIN/'src/lean/lake')]

helper=HERE/'ImportHeaders.lean';helper_sha=digest(helper.read_bytes())
parser_env=dict(ENV,LEAN_PATH=str(TOOLCHAIN/'lib/lean'))
stderr=(BASE/'parser-stderr.log').open('w')
proc=subprocess.Popen([str(LEAN),'--run',str(helper)],cwd=BASE,env=parser_env,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=stderr,text=True,bufsize=1)

def parsed(path):
    proc.stdin.write(str(path)+'\n');proc.stdin.flush()
    line=proc.stdout.readline()
    if not line:raise RuntimeError('Lean source-header parser exited; see parser-stderr.log')
    try:reply=json.loads(line)
    except ValueError:raise RuntimeError('Unexpected parser output: '+line)
    if not reply['ok']:raise RuntimeError('Pinned Lean header parser rejected '+str(path))
    return reply['imports']

nodes={};stack=list(reversed(ROOTS));started=datetime.datetime.now(datetime.timezone.utc).isoformat()
try:
    while stack:
        module=stack.pop()
        if module in nodes:continue
        rel=module.replace('.','/')+'.lean'
        found=next(((name,root,root/rel) for name,root in search if (root/rel).is_file()),None)
        if found is None:raise RuntimeError('Unresolved source import: '+module)
        origin,root,path=found;before=path.read_bytes();imports=parsed(path);after=path.read_bytes()
        assert before==after, 'Source changed during parsing: '+module
        if origin in trees:assert trees[origin].get(rel)==git_blob(before), 'Source does not match immutable reference Git blob: '+module
        nodes[module]={'origin':origin,'path':path,'sourceSha256':digest(before),'importRecords':imports,'directImportSha256':digest(compact(imports))}
        for item in reversed(imports):
            if item[0] not in nodes:stack.append(item[0])
        if len(nodes)%1000==0:print('PARSED_SOURCE_MODULES',len(nodes),flush=True)
    # Check every source again after closure enumeration. These are source checks,
    # not a reconstruction or acceptance of any compiled artifact.
    for module,node in nodes.items():
        assert digest(node['path'].read_bytes())==node['sourceSha256'], 'Source changed during collection: '+module
    assert {name:digest((REPO/name).read_bytes()) for name in CONFIG_NAMES}==configs
    assert digest(LEAN.read_bytes())==compiler and digest(helper.read_bytes())==helper_sha
    for pin in pins:
        root=DONOR/'.lake/packages'/pin['name']
        assert git(root,'rev-parse','HEAD').decode().strip()==pin['revision']
        assert not git(root,'status','--porcelain','--untracked-files=no')
    # Full repository reverse-source scan, also using the real Lean header parser.
    # This includes new unreferenced project files and does not infer a compiler pass.
    paths=subprocess.check_output(['rg','--files','-g','*.lean','-g','!.lake/**'],cwd=REPO,text=True).splitlines()
    reverse_graph={}
    for rel in paths:
        module=rel[:-5].replace('/','.')
        if module in nodes:imports=nodes[module]['importRecords']
        else:imports=parsed(REPO/rel)
        reverse_graph[module]=set(row[0] for row in imports)
    affected={SPHERE}
    while True:
        new={m for m,ds in reverse_graph.items() if affected.intersection(ds)}-affected
        if not new:break
        affected.update(new)
    # Final source/pin/helper stability check after the full reverse-source scan.
    for module,node in nodes.items():
        assert digest(node['path'].read_bytes())==node['sourceSha256'], 'Source changed before final witness: '+module
    assert {name:digest((REPO/name).read_bytes()) for name in CONFIG_NAMES}==configs
    assert digest(LEAN.read_bytes())==compiler and digest(helper.read_bytes())==helper_sha
    assert digest(pathlib.Path(__file__).read_bytes())==collector_sha
    for pin in pins:
        root=DONOR/'.lake/packages'/pin['name']
        assert git(root,'rev-parse','HEAD').decode().strip()==pin['revision']
        assert not git(root,'status','--porcelain','--untracked-files=no')
    proc.stdin.close();code=proc.wait(timeout=30);assert code==0
finally:
    if proc.poll() is None:proc.terminate();proc.wait(timeout=10)
    stderr.close()

counts=collections.Counter(node['origin'] for node in nodes.values())
project_count=counts['project'];core_count=sum(counts[name] for name,data in origins.items() if data['kind']=='core')
external_count=len(nodes)-project_count-core_count
scope='Fresh source/header/configuration/compiler/pin reconciliation only. No project theorem was compiled in this recovery, no missing historical compiler receipt was reconstructed, and no lost compiled output bytes or full historical transitive artifact manifest are claimed recovered or revalidated.'
rows=[[module,n['origin'],n['sourceSha256'],n['directImportSha256']] for module,n in sorted(nodes.items())]
record={'schema':'gexahedron.cylindrical-rigid-source-recovery/v1','scope':scope,'startedAtUtc':started,'completedAtUtc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'projectHeadBefore':head_before,'projectHeadAfter':git(REPO,'rev-parse','HEAD').decode().strip(),'originalPublishedSourceCommit':SOURCE_COMMIT,
    'roots':{'primary':PRIMARY,'auxiliary':AUXILIARY},'compiler':{'path':str(LEAN),'sha256':compiler,'version':version},'configurationSha256':configs,
    'packagePins':pins,'origins':origins,'parser':{'api':'Lean.Elab.parseImports','helper':'ImportHeaders.lean','helperSha256':helper_sha,'command':[str(LEAN),'--run','ImportHeaders.lean'],'importDigestEncoding':'SHA256 of UTF-8 compact JSON array of [module,isExported,isMeta,importAll], in parser order; implicit Init imports retained.'},
    'columns':['module','origin','sourceSha256','directImportSha256'],'rowsSha256':digest(compact(rows)),'rows':rows,
    'counts':{'allReachableSourceModules':len(nodes),'project':project_count,'externalPackages':external_count,'core':core_count,'nonCore':project_count+external_count,'byOrigin':dict(sorted(counts.items()))},
    'validation':{'completeSourceEnumeration':True,'allImportsResolvedToSources':True,'allHeadersParsedByPinnedLean':True,'allProjectSourcesEqualOriginalPublishedGitBlobs':True,'allExternalSourcesEqualPinnedGitBlobs':True,'allTenPinsMatchAndTrackedSourcesClean':len(pins)==10,'sourceHashesStableAcrossCollection':True,'configurationAndCompilerStable':True,'projectProofCompilationPerformed':False,'historicalTransitiveArtifactManifestRecovered':False,'historicalCompiledOutputsRevalidated':False},
    'sphereReverseConsumers':sorted(affected),'historicalComparison':{'reportedPriorNonCoreModules':10180,'actualNonCoreModules':project_count+external_count,'countMatchesPriorReport':project_count+external_count==10180,'reportedPriorProjectModules':1881,'projectCountMatchesPriorReport':project_count==1881,'comparisonIsNotArtifactReceiptValidation':True}}
manifest_sha=write('source-closure.json',record)
gzip_bytes=gzip.compress((BASE/'source-closure.json').read_bytes(),mtime=0);(BASE/'source-closure.json.gz').write_bytes(gzip_bytes)
summary={k:record[k] for k in ['schema','scope','projectHeadBefore','projectHeadAfter','originalPublishedSourceCommit','compiler','configurationSha256','packagePins','counts','validation','sphereReverseConsumers','historicalComparison']}
summary.update({'sourceManifest':'source-closure.json','sourceManifestSha256':manifest_sha,'sourceManifestBytes':(BASE/'source-closure.json').stat().st_size,'sourceRowsSha256':record['rowsSha256'],'compressedSourceManifest':'source-closure.json.gz','compressedSourceManifestSha256':digest(gzip_bytes),'compressedSourceManifestBytes':len(gzip_bytes),'collectorSha256':collector_sha,'parserHelperSha256':helper_sha,'reproduce':['python3','collect_source_closure.py','--repo','<source-checkout>','--donor','<checkout-with-clean-pinned-packages>','--toolchain','<Lean-4.36.0-distribution>','--output','<private-output-directory>']})
write('summary.json',summary,True)
print(json.dumps(summary,indent=2),flush=True)
