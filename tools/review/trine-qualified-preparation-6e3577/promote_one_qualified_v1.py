#!/usr/bin/env python3
"""Stage one independently accepted action with the qualified S2 registry.
This additive copy preserves all acceptance gates and fixes staging modes/counts.
No network or Git writes; the frozen original remains unchanged.
"""
from pathlib import Path, PurePosixPath
import argparse, copy, hashlib, json, os, re, shutil, stat, subprocess, tempfile
REGISTRY_SHA256='e743afe450b98202c0018eab191fc214dd7f725501bac579ad859d022429e9db'
GENERATED={'sources','mathReferences','mathContext','mathReferenceNote'}
MUTABLE={'status','files','evidence'}
CONFIGS=('lean-toolchain','lakefile.toml','lake-manifest.json')
OUTPUTS=('blueprint/index.html','blueprint/dependency_graph.svg','blueprint/archived.html','blueprint/bundled.html')
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def demand(ok,msg):
    if not ok:raise ValueError(msg)
def resolve(root,name):
    q=PurePosixPath(name);demand(not q.is_absolute() and '..' not in q.parts,'Unsafe relative path: '+name)
    p=root/name;demand(p.resolve().is_relative_to(root.resolve()) and not p.is_symlink(),'Escaping/symlink path: '+name)
    return p
def load(p):return json.loads(p.read_bytes())
def dump(p,value,sort=False):
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_text(json.dumps(value,ensure_ascii=False,indent=2,sort_keys=sort)+'\n')
def digest_record(n,exclude):
    return sha(json.dumps({k:v for k,v in n.items() if k not in exclude},ensure_ascii=False,sort_keys=True).encode())
def contract_sha(n):return digest_record(n,MUTABLE|GENERATED)
def node_sha(n):return digest_record(n,GENERATED)
def file_sha(p):return sha(p.read_bytes())
def checked_inventory(work,expected):
    inventory=set()
    for p in work.rglob('*'):
        demand(not p.is_symlink(),'Unexpected staged symlink: '+str(p.relative_to(work)))
        if p.is_file():inventory.add(p.relative_to(work).as_posix())
        else:demand(p.is_dir(),'Unexpected staged special file: '+str(p.relative_to(work)))
    demand(inventory==expected,'Staged file inventory drift: unexpected='+str(sorted(inventory-expected))+', missing='+str(sorted(expected-inventory)))
    return inventory
def same_plain(a,b):return {k:v for k,v in a.items() if k not in MUTABLE}=={k:v for k,v in b.items() if k not in MUTABLE}
def baseline_data(root,action,spec,expected_main=None):
    meta=root/'snapshot-provenance';receipt=load(meta/'baseline-verification.json')
    demand(receipt['exitCode']==0,'Baseline build did not pass')
    demand(not receipt['inputChangesAfterBuild'],'Baseline inputs drifted')
    if expected_main:demand(receipt['baseCommit']==expected_main,'Wrong immutable main baseline')
    demand(file_sha(meta/'materialization.json')==receipt['materializationManifestSha256'],'Materialization receipt changed')
    mat=load(meta/'materialization.json');demand(mat['baseCommit']==receipt['baseCommit'] and not mat['missing'],'Incomplete baseline')
    for name,row in mat['files'].items():demand(file_sha(resolve(root,name))==row['sha256'],'Baseline input changed: '+name)
    for name,row in receipt['outputs'].items():demand(file_sha(resolve(root,name))==row['sha256'],'Baseline output changed: '+name)
    data=load(root/'blueprint/milestones.json');nodes={n['id']:n for n in data['nodes']}
    demand(action in nodes and nodes[action]['status']=='open','Action must exist and remain Open')
    node=nodes[action]
    for key in ('id','title','statement','assumptions','needs'):
        demand(node.get(key)==spec['originalContract'].get(key),'Original contract drift: '+key)
    return receipt,mat,data,nodes,node
def accepted_ref(root,ref,label,attachments):
    demand(isinstance(ref,dict) and set(('path','sha256'))<=set(ref),'Missing '+label+' reference')
    p=resolve(root,ref['path']);demand(p.is_file(),'Missing '+label)
    b=p.read_bytes();demand(sha(b)==ref['sha256'],'Hash mismatch: '+label)
    demand(ref['path'].endswith(('.json','.md','.log')),'Unsupported evidence attachment')
    demand(len(b)<=20*1024*1024,'Evidence attachment is not a small durable report')
    attachments[ref['path']]=b
    return b
def accepted_review(root,ref,kind,action,spec,execution_pin,contract,author,attachments):
    report=json.loads(accepted_ref(root,ref,kind+' review',attachments))
    demand(report.get('schema')=='trine-independent-review/v1','Wrong independent-review schema')
    demand(report.get('decision')=='ACCEPTED' and report.get('kind')==kind,'Independent '+kind+' review not accepted')
    demand(report.get('reviewer') and report['reviewer']!=author,'Missing independent reviewer')
    demand(report.get('action')==action and report.get('sourceCommit')==execution_pin,'Review execution-source/action mismatch')
    demand(report.get('proofSourceCommit')==spec['sourceCommit'],'Review mathematical-source mismatch')
    demand(report.get('contractSha256')==contract,'Review is not bound to original contract')
    demand(report.get('reviewedFilesSha256')==spec['filesSha256'],'Review source map mismatch')
    return report
def preflight(args,registry,spec):
    baseline=Path(args.baseline).resolve();source=Path(args.source_dir).resolve();eroot=Path(args.evidence_dir).resolve()
    # Read and refuse PENDING/absent decisions before staging or copying any files.
    ap=Path(args.acceptance);demand(ap.is_file(),'Independent acceptance report is required')
    raw=ap.read_bytes();acc=json.loads(raw)
    demand(sha(raw)==args.acceptance_sha256,'Acceptance differs from externally supplied review hash')
    demand(acc.get('schema')=='trine-publication-acceptance/v1','Wrong acceptance schema')
    demand(acc.get('decision')=='ACCEPTED','Independent acceptance is absent or not ACCEPTED')
    action=args.action
    execution_pin=acc.get('sourceCommit')
    demand(acc.get('action')==action and execution_pin in spec['validationSourceCommits'],'Acceptance execution-source/action mismatch')
    demand(acc.get('proofSourceCommit')==spec['sourceCommit'],'Acceptance mathematical-source mismatch')
    demand(acc.get('evidenceRoot')=='accepted/','Publication evidence-root convention is required')
    required_refs={'compilerReceipt':acc.get('compilerReceipt')}
    required_refs.update({'reviews.'+k:acc.get('reviews',{}).get(k) for k in ('originalContract','artifact','compatibility')})
    for label,ref in required_refs.items():
        demand(isinstance(ref,dict) and isinstance(ref.get('path'),str) and bool(ref['path']) and
               isinstance(ref.get('sha256'),str) and re.fullmatch('[0-9a-f]{64}',ref['sha256']) is not None,
               'Required acceptance evidence reference is missing: '+label)
    receipt,mat,data,nodes,node=baseline_data(baseline,action,spec,args.expected_main)
    contract=contract_sha(node)
    demand(acc.get('baselineCommit')==receipt['baseCommit'],'Acceptance targets another main baseline')
    demand(acc.get('contractSha256')==contract,'Acceptance contract digest mismatch')
    demand(acc.get('ownedFilesSha256')==spec['filesSha256'],'Accepted owned file inventory mismatch')
    for dep in node['needs']:demand(nodes[dep]['status']=='proved','Unaccepted original prerequisite: '+dep)
    for name,h in spec.get('inheritedSelectionSha256',{}).items():
        demand(resolve(baseline,name).is_file() and file_sha(resolve(baseline,name))==h,'Merged selection hash mismatch: '+name)
    owned={}
    for name,h in spec['filesSha256'].items():
        demand(name.startswith(spec['packagePrefix']) or name==spec['manifestPath'],'Registry escaped action scope')
        b=resolve(source,name).read_bytes();demand(sha(b)==h,'Owned source differs from accepted pin: '+name)
        demand(not resolve(baseline,name).exists(),'Owned file already present; review publication scope: '+name)
        owned[name]=b
    demand(json.loads(owned[spec['manifestPath']])==spec['manifest'],'Manifest changed')
    for name,h in spec['pinnedReviewsGitBlobs'].items():
        b=resolve(source,name).read_bytes();demand(blob(b)==h,'Pinned review changed: '+name)
        demand(name.startswith(spec['evidencePrefix']),'Review outside action scope')
        demand(not resolve(baseline,name).exists(),'Pinned review already exists: '+name)
        owned[name]=b
    attachments={}
    compiler=json.loads(accepted_ref(eroot,acc.get('compilerReceipt'),'compiler receipt',attachments))
    roots=spec['manifest']['roots']+spec['manifest']['audits'];records=compiler.get('records',[])
    demand(len(records)==len(roots) and {r.get('module') for r in records}==set(roots),'Fresh receipt does not cover exactly owned roots')
    for r in records:
        module=r['module'];p=module.replace('.','/')+'.lean'
        demand(r.get('status')=='passed' and r.get('exit_code')==0 and r.get('inputs_stable') is True,'Unpassed/unstable root: '+module)
        demand(r.get('source_sha256')==spec['filesSha256'][p],'Compiler source hash mismatch: '+module)
        command=r.get('compiler_command',r.get('command',[]))
        demand(isinstance(command,list) and '-DwarningAsError=true' in command and '-o' in command and '-i' in command,'Fresh compiler recipe missing: '+module)
        demand(r.get('imports_sha256') and r.get('outputs_sha256'),'Missing import/output fingerprints: '+module)
        demand(any(k.endswith(p[:-5]+'.olean') for k in r['outputs_sha256']),'Missing owned olean: '+module)
        demand(any(k.endswith(p[:-5]+'.ilean') for k in r['outputs_sha256']),'Missing owned ilean: '+module)
    reviews=acc.get('reviews',{})
    demand(set(reviews)=={'originalContract','artifact','compatibility'},'Unexpected independent-review role')
    original=accepted_review(eroot,reviews.get('originalContract'),'original-contract',action,spec,execution_pin,contract,registry['implementationAuthor'],attachments)
    artifact=accepted_review(eroot,reviews.get('artifact'),'artifact',action,spec,execution_pin,contract,registry['implementationAuthor'],attachments)
    compatibility=accepted_review(eroot,reviews.get('compatibility'),'promotion-compatibility',action,spec,execution_pin,contract,registry['implementationAuthor'],attachments)
    demand(original.get('checks')=={'fullOriginalAction':True,'sameSelectedWitnesses':True,'expandedConsumerCompiled':True},'Original-contract acceptance incomplete')
    required={'exactSourcePin','freshOwnedRoots','stableImports','completeOutputParts','exhaustiveOriginAudit','requiredPublicHeads','standardThreeAxioms','artifactProvenance'}
    checks=artifact.get('checks',{});demand(all(checks.get(k) is True for k in required),'Artifact acceptance incomplete')
    demand(artifact.get('compilerReceiptSha256')==acc['compilerReceipt']['sha256'],'Artifact review receipt mismatch')
    audit=artifact.get('audit',{})
    demand(audit.get('implementationOrigins')==spec['implementationOrigins'],'Audit origin inventory mismatch')
    demand(audit.get('requiredPublicHeads')==spec['requiredPublicHeads'],'Audit public-head inventory mismatch')
    demand(isinstance(audit.get('recursiveAxioms'),list) and set(audit['recursiveAxioms'])<={'propext','Classical.choice','Quot.sound'},'Wrong recursive axiom inventory')
    demand(isinstance(audit.get('ownedDeclarationCount'),int) and audit['ownedDeclarationCount']>0,'Missing executed declaration census')
    logs=audit.get('logs',[]);demand(logs,'Missing audit transcript references')
    log_bytes=b'\n'.join(accepted_ref(eroot,r,'audit transcript',attachments) for r in logs)
    demand(spec['auditSummaryMarker'].encode() in log_bytes,'Owned audit summary absent')
    provenance=artifact.get('producer',{})
    demand(provenance.get('repository')=='gexahedron/unit-vector-flows-lean' and provenance.get('sourceCommit')==execution_pin,'Producer identity mismatch')
    for k in ('runId','attempt','workflowPath','workflowCommit','workflowSha256','artifactId','artifactUrl','artifactSha256','checkpointUrl','checkpointSha256'):
        demand(provenance.get(k),'Missing producer field: '+k)
    demand(str(provenance['runId']).isdigit() and isinstance(provenance['attempt'],int) and provenance['attempt']>0,'Invalid run/attempt')
    demand(compatibility.get('baselineCommit')==receipt['baseCommit'],'Compatibility review targets another main')
    demand(compatibility.get('publicationCIRequired') is True,'Current-main CI gate must remain required')
    demand(compatibility.get('closureKind') in ('static-import-closure-plus-fresh-publication-ci','actual-compiler-import-closure'),'Unspecified closure evidence')
    closure=compatibility.get('inheritedSourcesSha256',{})
    demand(closure and compatibility.get('checks',{}).get('completeClosureReviewed') is True,'Missing reviewed inherited closure')
    for name,h in closure.items():demand(file_sha(resolve(baseline,name))==h,'Inherited source mismatch: '+name)
    cfg=compatibility.get('configurationSha256',{})
    demand(set(cfg)==set(CONFIGS),'Missing compiler/Lake/dependency configuration map')
    for name,h in cfg.items():demand(file_sha(resolve(baseline,name))==h,'Configuration changed: '+name)
    supporting=[]
    for review in (original,artifact,compatibility):
        for ref in review.get('supportingReports',[]):
            accepted_ref(eroot,ref,'review support',attachments);supporting.append(ref)
    evidence_refs=[acc['compilerReceipt'],*reviews.values(),*logs,*supporting]
    pub=acc.get('publication',{});summary=pub.get('evidenceSummary')
    demand(isinstance(summary,str) and summary.strip() and 'PENDING' not in summary,'Missing accepted publication summary')
    checks=pub.get('sourceChecks',[]);demand(checks,'Missing actual theorem source checks')
    for check in checks:
        p=check.get('path','');demand(p in owned and p.endswith('.lean'),'Source check outside owned proof')
        demand(check.get('declaration') and check.get('materialHypotheses'),'Incomplete source-check contract')
        lines=owned[p].decode().splitlines();line=check.get('line')
        demand(isinstance(line,int) and 1<=line<=len(lines),'Invalid theorem line')
        head=check['declaration'].split('.')[-1]
        demand(re.search(r'\b(?:theorem|lemma|def|structure|class)\s+(?:[A-Za-z0-9_]+\.)*'+re.escape(head)+r'\b','\n'.join(lines[max(0,line-3):line+3])) is not None,'Checked declaration missing at supplied line')
    return dict(baseline=baseline,source=source,receipt=receipt,mat=mat,data=data,nodes=nodes,node=node,contract=contract,
                acc=acc,acceptanceBytes=raw,owned=owned,attachments=attachments,evidenceRefs=evidence_refs,producer=provenance,compatibility=compatibility)
def prepare(args,registry,spec):
    x=preflight(args,registry,spec)
    out=Path(args.output).resolve();demand(not out.exists(),'Output already exists')
    demand(not out.is_relative_to(x['baseline']) and not x['baseline'].is_relative_to(out),'Output overlaps immutable baseline')
    if args.check_only:
        print(json.dumps({'preflight':'PASS','action':args.action,'sourceCommit':spec['sourceCommit'],'baselineCommit':x['receipt']['baseCommit'],'staged':False},indent=2));return
    out.parent.mkdir(parents=True,exist_ok=True);work=Path(tempfile.mkdtemp(prefix=out.name+'.pending-',dir=out.parent))
    before={n:file_sha(x['baseline']/n) for n in x['mat']['files']}
    before.update({n:file_sha(x['baseline']/n) for n in OUTPUTS})
    for name in before:
        dst=resolve(work,name);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(x['baseline']/name,dst)
    new_files=dict(x['owned'])
    evidence_prefix=spec['evidencePrefix']
    new_files[evidence_prefix+'acceptance.json']=x['acceptanceBytes']
    for name,b in x['attachments'].items():new_files[evidence_prefix+'accepted/'+name]=b
    for name,b in new_files.items():
        p=resolve(work,name);demand(not p.exists(),'New evidence/source collision: '+name);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
    # Every reference uses the ONE shared evidence root, even in nested reports.
    for ref in x['evidenceRefs']:
        demand(file_sha(resolve(work,evidence_prefix+'accepted/'+ref['path']))==ref['sha256'],
               'Copied evidence reference no longer resolves: '+ref['path'])
    data=x['data'];old_node=copy.deepcopy(x['node']);node=x['node'];node['status']='proved'
    node['files']=list(dict.fromkeys(node.get('files',[])+[n for n in x['owned'] if n.endswith('.lean')]))
    node['evidence']=x['acc']['publication']['evidenceSummary']+' Validated source '+x['acc']['sourceCommit']+' (reviewed mathematical package '+spec['sourceCommit']+'); producer run '+str(x['producer']['runId'])+', attempt '+str(x['producer']['attempt'])+'. See '+evidence_prefix+'acceptance.json.'
    demand(same_plain(node,old_node),'Original action fields changed')
    catalogue=load(work/'blueprint/atomic/catalogue.json');old_catalogue=copy.deepcopy(catalogue)
    matches=[i for i,n in enumerate(catalogue['nodes']) if n['id']==args.action];demand(len(matches)==1,'Catalogue action is not unique')
    catalogue['nodes'][matches[0]]=copy.deepcopy(node)
    audit=load(work/'blueprint/evidence/complete-source-audit.json');old_audit=copy.deepcopy(audit)
    review=copy.deepcopy(audit['activeContracts'][args.action])
    review['nodeSha256']=node_sha(node)
    review['reviewBasis']=list(dict.fromkeys(review['reviewBasis']+[evidence_prefix+'acceptance.json']))
    review['sourceChecks']=review['sourceChecks']+x['acc']['publication']['sourceChecks']
    audit['activeContracts'][args.action]=review
    for name,b in new_files.items():
        demand(name not in audit['sourceSha256'],'New source fingerprint collides with existing audit: '+name)
        audit['sourceSha256'][name]=sha(b)
    statuses={n['status'] for n in data['nodes']}
    supported={'proved','open','conditional','partial'}
    demand(statuses<=supported,'Unknown active milestone status')
    demand(isinstance(audit.get('statusCounts'),dict) and
           statuses<=set(audit['statusCounts'])<=supported,'Current audit status vocabulary differs')
    counts={status:sum(n['status']==status for n in data['nodes']) for status in audit['statusCounts']}
    demand(all(type(value) is int for value in counts.values()) and
           sum(counts.values())==len(data['nodes']),'Derived active status counts are incomplete')
    audit['statusCounts']=counts
    dump(work/'blueprint/milestones.json',data)
    dump(work/'blueprint/atomic/catalogue.json',catalogue)
    dump(work/'blueprint/evidence/complete-source-audit.json',audit,sort=True)
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1')
    result=subprocess.run(['python3','blueprint/build.py'],cwd=work,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    demand(result.returncode==0,'Normal blueprint builder failed:\n'+result.stdout)
    expected_inventory=set(before)|set(new_files)
    inventory=checked_inventory(work,expected_inventory)
    after_data=load(work/'blueprint/milestones.json');after_nodes={n['id']:n for n in after_data['nodes']}
    demand(after_data==data,'Milestones or top-level metadata drifted during builder')
    original_data=load(x['baseline']/'blueprint/milestones.json');original_nodes={n['id']:n for n in original_data['nodes']}
    demand(load(work/'blueprint/atomic/catalogue.json')==catalogue,'Catalogue drifted during builder')
    demand(load(work/'blueprint/evidence/complete-source-audit.json')==audit,'Source audit drifted during builder')
    demand(after_nodes.keys()==original_nodes.keys(),'Node inventory changed')
    demand(all(after_nodes[i]==n for i,n in original_nodes.items() if i!=args.action),'Peer action changed')
    demand(same_plain(after_nodes[args.action],original_nodes[args.action]),'Original contract changed')
    demand(all(a==b for a,b in zip(catalogue['nodes'],old_catalogue['nodes']) if a['id']!=args.action),'Peer catalogue record changed')
    demand(all(audit['activeContracts'][i]==r for i,r in old_audit['activeContracts'].items() if i!=args.action),'Peer source review changed')
    demand(all(audit['sourceSha256'][n]==h for n,h in old_audit['sourceSha256'].items()),'Historical fingerprint changed')
    demand(audit['activeContracts'].keys()==old_audit['activeContracts'].keys(),'Audit contract inventory changed')
    demand(set(audit['sourceSha256'])==set(old_audit['sourceSha256'])|set(new_files),'Audit source inventory changed')
    audit_mutable={'activeContracts','sourceSha256','statusCounts'}
    demand({k:v for k,v in audit.items() if k not in audit_mutable}==
           {k:v for k,v in old_audit.items() if k not in audit_mutable},'Unrelated audit metadata changed')
    row_mutable={'nodeSha256','reviewBasis','sourceChecks'}
    demand({k:v for k,v in review.items() if k not in row_mutable}==
           {k:v for k,v in old_audit['activeContracts'][args.action].items() if k not in row_mutable},
           'Original target audit fields changed')
    mutable={'blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json','blueprint/index.html','blueprint/dependency_graph.svg'}
    for name,h in before.items():
        demand(file_sha(x['baseline']/name)==h,'Immutable baseline mutated: '+name)
        a=(x['baseline']/name).stat();b=(work/name).stat()
        mode_row=x['mat']['files'].get(name,x['receipt']['outputs'].get(name,{}))
        expected_mode=mode_row.get('mode')
        demand(expected_mode in ('100644','100755') and
               ('100755' if a.st_mode & 0o111 else '100644')==expected_mode,
               'Immutable baseline Git mode changed: '+name)
        demand(stat.S_IMODE(a.st_mode)==stat.S_IMODE(b.st_mode),'Staged permission mode changed: '+name)
        demand((a.st_dev,a.st_ino)!=(b.st_dev,b.st_ino),'Staged file aliases immutable baseline: '+name)
        if name not in mutable:demand(file_sha(work/name)==h,'Unrelated file changed: '+name)
    for name,b in new_files.items():demand((work/name).read_bytes()==b,'Accepted copied file changed: '+name)
    changed=[{'path':n,'beforeSha256':before.get(n),'afterSha256':file_sha(work/n)} for n in sorted(inventory) if n not in before or file_sha(work/n)!=before[n]]
    new_manifests=[r['path'] for r in changed if r['path'].startswith('ci/lean/contributions/')]
    demand(new_manifests==[spec['manifestPath']],'Publication changes more than one contribution manifest')
    receipt={'schema':'trine-one-action-publication/v1','state':'PREPARED_FOR_REVIEW_NOT_PUBLISHED','action':args.action,'validationSourceCommit':x['acc']['sourceCommit'],'reviewedProofSourceCommit':spec['sourceCommit'],'baselineCommit':x['receipt']['baseCommit'],'acceptanceSha256':sha(x['acceptanceBytes']),'originalContractSha256':x['contract'],'reviewedNodeSha256':node_sha(node),'sourcePromotionSha256':{n:sha(b) for n,b in x['owned'].items()},'inheritedSelectionSha256':spec.get('inheritedSelectionSha256',{}),'producer':x['producer'],'compatibilityEvidence':{'closureKind':x['compatibility']['closureKind'],'publicationCIRequired':True},'command':'python3 blueprint/build.py','exitCode':0,'buildLog':result.stdout,'changedFiles':changed,'protectedPeerAndFrozenFilesUnchanged':True,'immutableBaselineUnchanged':True,'statusChanges':{args.action:{'before':'open','after':'proved'}}}
    rp=out.parent/(out.name+'.publication-receipt.json');demand(not rp.exists(),'Publication receipt already exists');demand(not out.exists(),'Output appeared concurrently')
    os.rename(work,out);dump(rp,receipt)
    print(json.dumps({'prepared':str(out),'receipt':str(rp),'receiptSha256':file_sha(rp),'changedFiles':len(changed),'published':False},indent=2))
def template(args,registry,spec):
    baseline=Path(args.baseline).resolve()
    receipt,mat,data,nodes,node=baseline_data(baseline,args.action,spec)
    ref={'path':None,'sha256':None}
    value={'schema':'trine-publication-acceptance/v1','decision':'PENDING','action':args.action,'sourceCommit':spec['validationSourceCommits'][0],'proofSourceCommit':spec['sourceCommit'],'baselineCommit':receipt['baseCommit'],'contractSha256':contract_sha(node),'ownedFilesSha256':spec['filesSha256'],'evidenceRoot':'accepted/','compilerReceipt':ref.copy(),'reviews':{'originalContract':ref.copy(),'artifact':ref.copy(),'compatibility':ref.copy()},'publication':{'evidenceSummary':None,'sourceChecks':[]}}
    out=Path(args.output);demand(not out.exists(),'Template output exists');dump(out,value)
    print(json.dumps({'template':str(out),'decision':'PENDING','noStatusEdits':True},indent=2))
def main():
    parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--registry',default=str(Path(__file__).with_name('actions-qualified-s2.json')))
    sub=parser.add_subparsers(dest='mode',required=True)
    for mode in ('template','prepare'):
        s=sub.add_parser(mode);s.add_argument('--action',required=True);s.add_argument('--baseline',required=True);s.add_argument('--output',required=True)
        if mode=='prepare':
            s.add_argument('--expected-main',required=True);s.add_argument('--source-dir',required=True);s.add_argument('--evidence-dir',required=True);s.add_argument('--acceptance',required=True);s.add_argument('--acceptance-sha256',required=True);s.add_argument('--check-only',action='store_true')
    args=parser.parse_args();rp=Path(args.registry)
    demand(file_sha(rp)==REGISTRY_SHA256,'Reviewed action registry changed')
    registry=load(rp);demand(args.action in registry['actions'],'Unknown action')
    spec=registry['actions'][args.action]
    if args.mode=='template':template(args,registry,spec)
    else:prepare(args,registry,spec)
if __name__=='__main__':
    try:main()
    except (ValueError,KeyError,TypeError,FileNotFoundError,json.JSONDecodeError) as e:
        raise SystemExit('REFUSED: '+str(e))

