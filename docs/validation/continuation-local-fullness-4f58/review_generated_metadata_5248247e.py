#!/usr/bin/env python3
"""Read-only semantic review packet for the scoped continuation metadata update.

This independently compares the actual generated files with immutable Git bytes.
It neither runs the updater/builder/Lean nor grants mathematical acceptance.
Writes are limited to a new packet directory outside the repository.
"""
from __future__ import annotations
import argparse
import collections
import copy
import datetime
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import xml.etree.ElementTree as ET

TARGET = 'continuation-maps--breaking-local-fullness'
KEY = 'continuationLocalFullness4f58'
PROOF = '8aae6fe5829cafb925b5882268572ce5dbfa2054'
PENDING = '8acf4222971b3f2f27221689861f1473e54ed137'
CANDIDATE_SHA = 'ecc5aeece30938aebd2dc17e10e3f69314a53d1480397367303956de5f1698cb'
INPUT_SNAPSHOT_SHA = '04d768a6d9f50418de6e7609107ff58f44a872266467d12f3d7ccfa76f318121'
UPDATER_SHA = '7d844c86f7a9d3b23d89be983d797d38d28f98fae56de2f38c0bff69cd6ef537'
HISTORY = 'blueprint/atomic/history/continuation-local-fullness-4f58-before.json'
PATHS = ['blueprint/milestones.json', 'blueprint/atomic/catalogue.json',
         'blueprint/atomic/manifest.json', 'blueprint/evidence/complete-source-audit.json',
         'blueprint/README.md', HISTORY, 'blueprint/index.html', 'blueprint/dependency_graph.svg']
ROLES = {'verification','strictGate','audit','contractReview','evidenceReview','integrationReview'}
NODE_GENERATED = {'sources','mathReferences','mathContext','mathReferenceNote'}
GEOMETRY = {'id','x','y','x1','x2','y1','y2','cx','cy','r','rx','ry','width','height',
            'viewBox','transform','d','points'}
COUNT_SENTENCE = r'The active graph contains \*\*\d+ actions and \d+ arrows: \d+ Formalized, \d+ Open and \d+ Conditional\*\*\.'


def sha(data): return hashlib.sha256(data).hexdigest()
def encoded(value): return (json.dumps(value,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def require(condition,message):
    if not condition: raise ValueError(message)
def unique_pairs(pairs):
    result={}
    for key,value in pairs:
        require(key not in result,'Duplicate JSON key: '+key)
        result[key]=value
    return result
def loads(data): return json.loads(data,object_pairs_hook=unique_pairs)
def load(path): return loads(path.read_bytes())
def git(repo,*args):
    env=os.environ.copy();env['GIT_NO_LAZY_FETCH']='1';env['GIT_NO_REPLACE_OBJECTS']='1'
    return subprocess.check_output(['git','-C',str(repo),'-c','protocol.allow=never',*args],env=env)
def git_bytes(repo,commit,path): return git(repo,'cat-file','blob',commit+':'+path)
def tree_map(repo,commit):
    result={}
    for row in git(repo,'ls-tree','-r','-z',commit).split(b'\0'):
        if not row: continue
        header,path=row.split(b'\t',1);mode,kind,oid=header.decode().split()
        if kind=='blob': result[path.decode()]=oid
    return result
def blob_id(data): return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def counts(doc): return {k:sum(n['status']==k for n in doc['nodes']) for k in ['proved','open','conditional']}
def node_map(doc):
    result={n['id']:n for n in doc['nodes']}
    require(len(result)==len(doc['nodes']),'Duplicate node IDs')
    return result
def node_digest(node):
    return sha(json.dumps({k:v for k,v in node.items() if k not in NODE_GENERATED},ensure_ascii=False,sort_keys=True).encode())
def safe_path(repo,name):
    require(isinstance(name,str) and name and not Path(name).is_absolute(),'Expected relative path')
    path=(repo/name).resolve()
    require(path.is_relative_to(repo),'Path escapes repository: '+name)
    return path
def without(value,keys): return {k:v for k,v in value.items() if k not in keys}
def svg_geometry(raw):
    root=ET.fromstring(raw)
    seq=[(e.tag,sorted((k,v) for k,v in e.attrib.items() if k in GEOMETRY)) for e in root.iter()]
    return root,seq

def compare_svg(before,after):
    old,old_geometry=svg_geometry(before);new,new_geometry=svg_geometry(after)
    require(old_geometry==new_geometry,'SVG element sequence/geometry changed')
    old_elements=list(old.iter());new_elements=list(new.iter())
    targets=[e for e in old_elements if e.attrib.get('id')=='node-'+TARGET]
    require(len(targets)==1,'Expected one target SVG node')
    target_elements={id(e) for e in targets[0].iter()}
    changes=[]
    for i,(a,b) in enumerate(zip(old_elements,new_elements)):
        require(a.tag==b.tag and a.text==b.text and a.tail==b.tail,'SVG text/structure changed')
        if a.attrib==b.attrib: continue
        require(id(a) in target_elements,'A peer SVG element changed')
        require(set(a.attrib)==set(b.attrib),'SVG attribute keys changed')
        fields={k for k in a.attrib if a.attrib[k]!=b.attrib[k]}
        permitted={'fill','stroke','{http://www.w3.org/1999/xlink}title'}
        require(fields<=permitted,'Unexpected target SVG attribute change')
        for field in fields:
            if field=='fill': require((a.attrib[field],b.attrib[field])==('#ffffff','#e5d9f2'),'Wrong target fill')
            elif field=='stroke': require((a.attrib[field],b.attrib[field])==('#777777','#8a6ba6'),'Wrong target stroke')
            else: require(b.attrib[field]==a.attrib[field].replace(' — Open · ',' — Conditional · '),'Wrong target title')
        changes.append({'elementIndex':i,'changedAttributes':sorted(fields)})
    require(bool(changes),'Expected target status rendering change')
    return {'elementCount':len(old_elements),'geometrySha256':sha(encoded(old_geometry)),
            'onlyTargetStatusAttributesChanged':True,'changedElements':changes}

def html_payload(raw):
    text=raw.decode('utf-8');marker='const data = '
    require(text.count(marker)==1,'Unexpected HTML payload marker')
    begin=text.index(marker)+len(marker)
    obj,end=json.JSONDecoder(object_pairs_hook=unique_pairs).raw_decode(text[begin:])
    return obj,text[:begin]+'<REVIEWED_PAYLOAD>'+text[begin+end:]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['repo','pending','readiness','apply-dir','accepted-bindings','out']:
        parser.add_argument('--'+name,type=Path,required=True)
    args=parser.parse_args()
    repo=args.repo.resolve();out=args.out.resolve()
    require(not out.is_relative_to(repo) and not out.exists(),'Output must be a new directory outside repo')
    candidate_raw=(args.pending/'candidate.json').read_bytes();updater_raw=(args.pending/'continuation_local_fullness_metadata.py').read_bytes()
    require(sha(candidate_raw)==CANDIDATE_SHA,'Reviewed candidate changed')
    require(sha(updater_raw)==UPDATER_SHA,'Reviewed updater changed')
    candidate=loads(candidate_raw);data=load(args.pending/'metadata-reconstruction.json')
    pending_files={}
    pending_prefix='docs/validation/continuation-local-fullness-4f58/pending-metadata-5248247e/'
    for path,oid in tree_map(repo,PENDING).items():
        if path.startswith(pending_prefix):
            name=path.removeprefix(pending_prefix);raw=(args.pending/name).read_bytes()
            require(raw==git_bytes(repo,PENDING,path),'Pending package differs from immutable checkpoint: '+name)
            pending_files[name]={'sha256':sha(raw),'gitBlob':oid,'bytes':len(raw)}
    require(set(pending_files)=={'candidate.json','target.pending.json','accepted-bindings.template.json',
            'continuation_local_fullness_metadata.py','metadata-reconstruction.json',
            'local-fullness-source-commit.json','preparation-receipt.json'},'Expected all seven exact pending files')
    require((args.apply_dir/'candidate.json').read_bytes()==candidate_raw,'Apply candidate differs from reviewed candidate')
    readiness=load(args.readiness);accepted_raw=args.accepted_bindings.read_bytes();accepted=loads(accepted_raw)
    applied_raw=(args.apply_dir/'applied-metadata-receipt.json').read_bytes();applied=loads(applied_raw)
    require(accepted.get('schema')=='continuation-local-fullness-accepted-bindings/v1','Wrong accepted schema')
    require(accepted.get('acceptanceStatus')=='accepted' and accepted.get('action')==TARGET,'Missing actual acceptance')
    require(accepted.get('proofSourceCommit')==PROOF==candidate['proofSourceCommit'],'Wrong proof source')
    require(accepted.get('sourceSha256')==candidate['sourceSha256'],'Wrong accepted proof hashes')
    base=accepted['publicationBaseCommit'];evidence=accepted.get('evidenceCommit','')
    require(re.fullmatch('[0-9a-f]{40}',base) and re.fullmatch('[0-9a-f]{40}',evidence),'Missing immutable base/evidence commits')
    require(base==readiness['metadataBaseCommit']==git(repo,'rev-parse','HEAD').decode().strip(),'Readiness/base/HEAD disagree')
    require(git(repo,'rev-parse',base+'^{tree}').decode().strip()==readiness['metadataBaseTree'],'Wrong immutable baseline tree')
    require(readiness['metadataApplied'] is False and readiness['targetStatus']=='open','Readiness is not the untouched baseline')
    require(sha(args.readiness.read_bytes())==INPUT_SNAPSHOT_SHA,'Reviewed immutable input snapshot changed')
    require(readiness.get('buildExecuted') is False and readiness.get('freshBuilder',{}).get('executed') is False,
            'The input snapshot must not claim an unperformed baseline build')
    require(applied['builderExitCode']==0 and applied['acceptedBindingsSha256']==sha(accepted_raw),'Actual updater receipt is unbound')
    require(set(applied['changedPaths'])==set(PATHS) and len(applied['changedPaths'])==8,'Unexpected updater output scope')
    records=accepted['records'];require(set(records)==ROLES,'Exactly six accepted roles required')
    record_bytes={}
    for role,record in records.items():
        require(record.get('result')=='accepted','Pending role: '+role)
        raw=safe_path(repo,record['path']).read_bytes()
        require(sha(raw)==record['sha256'],'Changed accepted role: '+role)
        require(raw==git_bytes(repo,evidence,record['path']),'Accepted role differs from immutable evidence commit: '+role)
        record_bytes[record['path']]=raw
    before={};after={p:(repo/p).read_bytes() for p in PATHS};base_tree=tree_map(repo,base)
    require(HISTORY not in base_tree,'History record already exists in baseline')
    for path in PATHS:
        if path==HISTORY: before[path]=b'';continue
        before[path]=git_bytes(repo,base,path)
        require((args.apply_dir/'before-apply'/path).read_bytes()==before[path],'Updater backup differs from immutable baseline: '+path)
    for path in PATHS:
        require(before[path]!=after[path],'Expected output did not change: '+path)
        require(applied['afterSha256'][path]==sha(after[path]),'Output changed after updater receipt: '+path)
        if path!=HISTORY: require(applied['beforeSha256'][path]==sha(before[path]),'Wrong before hash: '+path)
    old_m=loads(before[PATHS[0]]);new_m=loads(after[PATHS[0]]);old_nodes=node_map(old_m);new_nodes=node_map(new_m)
    require(old_nodes[TARGET]==candidate['originalNode'],'Original target changed')
    expected=copy.deepcopy(candidate['candidateNode'])
    expected['evidence']=data['explanation']+' Accepted evidence: '+records['verification']['path']+'.'
    require(new_nodes[TARGET]==expected,'Target differs from exact reviewed candidate/application')
    require(without(old_nodes[TARGET],{'status','files','evidence','conditionalOn'})==without(expected,{'status','files','evidence','conditionalOn'}),'Original mathematical contract changed')
    require(expected['needs']==candidate['originalNode']['needs'] and len(expected['needs'])==5,'Original five needs changed')
    require(expected['conditionalOn']==data['conditions']==candidate['candidateNode']['conditionalOn'] and len(expected['conditionalOn'])==3,'Conditional obligations changed')
    require(all(old_nodes[x['node']]['status']=='open' for x in expected['conditionalOn']),'A residual prerequisite is not originally Open')
    require([n for n in old_m['nodes'] if n['id']!=TARGET]==[n for n in new_m['nodes'] if n['id']!=TARGET],'Peer active nodes changed')
    require(without(old_m,{'nodes'})==without(new_m,{'nodes'}),'Active graph envelope changed')
    before_counts=counts(old_m);after_counts=counts(new_m)
    require(before_counts==readiness['statusCounts'],'Actual immutable baseline counts differ from fresh readiness')
    expected_counts=dict(before_counts);expected_counts['open']-=1;expected_counts['conditional']+=1
    require(after_counts==expected_counts,'Expected exactly the target Open-to-Conditional status transition')
    require(len(new_nodes)==762 and sum(len(n['needs']) for n in new_nodes.values())==2040,'Graph size changed')
    old_cat=loads(before[PATHS[1]]);new_cat=loads(after[PATHS[1]])
    require(node_map(old_cat)[TARGET]==old_nodes[TARGET] and node_map(new_cat)[TARGET]==expected,'Catalogue target mismatch')
    require([n for n in old_cat['nodes'] if n['id']!=TARGET]==[n for n in new_cat['nodes'] if n['id']!=TARGET],'Peer catalogue nodes changed')
    require(KEY not in old_cat['sourceEvidence'] and without(new_cat['sourceEvidence'],{KEY})==old_cat['sourceEvidence'],'Peer source evidence changed')
    require(without(new_cat,{'nodes','sourceEvidence'})==without(old_cat,{'nodes','sourceEvidence'}),'Catalogue envelope changed')
    old_manifest=loads(before[PATHS[2]]);new_manifest=loads(after[PATHS[2]])
    require(KEY not in old_manifest and without(new_manifest,{KEY,'preserved'})==without(old_manifest,{'preserved'}),'Peer manifest/history summaries changed')
    expected_preserved=copy.deepcopy(old_manifest['preserved']);expected_preserved[HISTORY.removeprefix('blueprint/')]=sha(after[HISTORY])
    require(new_manifest['preserved']==expected_preserved,'Existing preserved history changed')
    old_audit=loads(before[PATHS[3]]);new_audit=loads(after[PATHS[3]])
    old_review=old_audit['activeContracts'][TARGET]
    require(old_review==candidate['originalSourceAudit'],'Original source audit changed')
    require(without(old_audit['activeContracts'],{TARGET})==without(new_audit['activeContracts'],{TARGET}),'Peer source audits changed')
    expected_review={'nodeSha256':node_digest(expected),'reviewBasis':list(dict.fromkeys(old_review['reviewBasis']+[KEY])),'sourceChecks':candidate['sourceChecks']}
    require(new_audit['activeContracts'][TARGET]==expected_review,'Target source-check audit mismatch')
    require(new_audit['sourceSha256']=={**old_audit['sourceSha256'],**candidate['sourceSha256']},'Source hash inventory changed beyond eight owned files')
    expected_reviews=copy.deepcopy(old_audit['reviewFiles'])
    for record in records.values():
        path=record['path'];name=path.removeprefix('blueprint/') if path.startswith('blueprint/') else '../'+path
        expected_reviews[name]=record['sha256']
    require(new_audit['reviewFiles']==expected_reviews,'Review-file additions exceed six actual roles')
    require(new_audit['statusCounts']==counts(new_m),'Audit status counts wrong')
    require(KEY not in old_audit and without(new_audit,{'activeContracts','sourceSha256','reviewFiles','statusCounts',KEY})==without(old_audit,{'activeContracts','sourceSha256','reviewFiles','statusCounts'}),'Peer audit metadata changed')
    history=loads(after[HISTORY]);require(history=={'action':TARGET,'originalReadCommit':base,'originalAction':old_nodes[TARGET],'originalSourceAudit':old_review,'preservedStatementAssumptionsAndPrerequisites':True},'Original action/history mismatch')
    summary={'action':TARGET,'status':'conditional','acceptance':records['verification']['path'],
        'proofSourceCommit':PROOF,'publicationBaseCommit':base,'originalActionHistory':HISTORY,
        'originalPrerequisites':old_nodes[TARGET]['needs'],'conditionalOn':data['conditions'],
        'nodeSha256':node_digest(expected),'statusCountsBefore':counts(old_m),'statusCountsAfter':counts(new_m),
        'remainingBoundary':data['boundary'],'originalStatementAssumptionsAndNeedsPreserved':True,
        'allOtherActionsPreserved':True,'frozenStructureAndGeometryPreserved':True,
        'sourceSha256':candidate['sourceSha256'],'acceptedEvidence':records}
    require(new_manifest[KEY]==summary==new_audit[KEY],'Published accepted summary mismatch')
    source_order=[p for p in expected['files'] if p not in old_nodes[TARGET]['files']]
    expected_source_summary={**summary,'current':True,'scope':data['explanation'],
        'records':[{'path':p,'sourceSha256':candidate['sourceSha256'][p],'activeSupport':[TARGET]} for p in source_order]}
    require(new_cat['sourceEvidence'][KEY]==expected_source_summary,'Owned source evidence mismatch')
    old_readme=before['blueprint/README.md'].decode();new_readme=after['blueprint/README.md'].decode()
    begin='<!-- BEGIN continuation-local-fullness-4f58 -->';end='<!-- END continuation-local-fullness-4f58 -->'
    require(begin not in old_readme and new_readme.count(begin)==new_readme.count(end)==1,'README contribution block mismatch')
    prefix,block=new_readme.split(begin);require(block.endswith(end+'\n'),'Unexpected trailing README changes')
    old_sentence=re.findall(COUNT_SENTENCE,old_readme);require(len(old_sentence)==1,'Original README count sentence missing')
    new_sentence=(f'The active graph contains **{len(new_nodes)} actions and '
                  f'{sum(len(n["needs"]) for n in new_nodes.values())} arrows: '
                  f'{after_counts["proved"]} Formalized, {after_counts["open"]} Open '
                  f'and {after_counts["conditional"]} Conditional**.')
    require(prefix==re.sub(COUNT_SENTENCE,new_sentence,old_readme,count=1)+'\n\n','Peer README prose changed')
    require('../'+records['verification']['path'] in block and data['boundary'] in block,'README evidence or remaining boundary missing')
    svg_review=compare_svg(before['blueprint/dependency_graph.svg'],after['blueprint/dependency_graph.svg'])
    old_html,old_shell=html_payload(before['blueprint/index.html']);new_html,new_shell=html_payload(after['blueprint/index.html'])
    old_hnodes=node_map(old_html);new_hnodes=node_map(new_html)
    require(without(old_hnodes,{TARGET})==without(new_hnodes,{TARGET}),'Peer rendered nodes changed')
    rendered_expected={**expected,**{k:v for k,v in old_hnodes[TARGET].items() if k in NODE_GENERATED}}
    rendered_expected['sources']=[{'path':p,'sha256':sha((repo/p).read_bytes())} for p in expected['files']]
    require(new_hnodes[TARGET]==rendered_expected,'Rendered target/readout differs from source metadata')
    require(without(old_html,{'meta','nodes'})==without(new_html,{'meta','nodes'}),'Rendered document envelope changed')
    require(without(old_html['meta'],{'generated','source_digest'})==without(new_html['meta'],{'generated','source_digest'}),'Rendered metadata changed beyond timestamp/source digest')
    require(new_html['meta']['source_digest']==sha(after['blueprint/milestones.json']),'Rendered source digest wrong')
    require(datetime.datetime.fromisoformat(new_html['meta']['generated']).tzinfo is not None,'Rendered timestamp must include timezone')
    old_svg=before['blueprint/dependency_graph.svg'].decode();new_svg=after['blueprint/dependency_graph.svg'].decode()
    require(old_shell.count(old_svg)==new_shell.count(new_svg)==1,'Standalone and embedded SVG disagree')
    old_shell=old_shell.replace(old_svg,'<REVIEWED_SVG>');new_shell=new_shell.replace(new_svg,'<REVIEWED_SVG>')
    expected_shell=old_shell
    for status,label in [('open','Open'),('conditional','Conditional')]:
        expected_shell=expected_shell.replace(f'{label} ({before_counts[status]})',f'{label} ({after_counts[status]})')
    require(new_shell==expected_shell,'HTML outside reviewed payload/SVG/status legend changed')
    proof_tree=tree_map(repo,PROOF);protected={}
    for path,record in readiness['files'].items():
        if path in PATHS: continue
        raw=safe_path(repo,path).read_bytes();source=record['sourceCommit']
        require(source in {base,PROOF},'Unexpected readiness source')
        require(record['gitBlob']==(base_tree if source==base else proof_tree)[path],'Readiness Git origin mismatch: '+path)
        require(blob_id(raw)==record['gitBlob'] and sha(raw)==record['sha256'] and len(raw)==record['bytes'],'Protected baseline/source changed: '+path)
        protected[path]=record
    for path,digest in candidate['frozenAndBuilderSha256'].items():
        require(sha((repo/path).read_bytes())==digest,'Frozen layout/builder changed: '+path)
    tracked=set(git(repo,'diff','--name-only','--','blueprint/').decode().splitlines())
    require(tracked==set(PATHS)-{HISTORY},'Tracked blueprint diff exceeds exact seven existing outputs')
    untracked=set(git(repo,'ls-files','--others','--exclude-standard','--','blueprint/').decode().splitlines())
    require(untracked=={HISTORY},'Unexpected new blueprint path')
    outputs=[]
    for path in PATHS:
        outputs.append({'path':path,'beforeSha256':sha(before[path]) if before[path] else None,
            'beforeBytes':len(before[path]),'afterSha256':sha(after[path]),'afterBytes':len(after[path]),
            'afterGitBlob':blob_id(after[path]),'change':'added' if path==HISTORY else 'modified'})
    receipt={'schema':'continuation-local-fullness-generated-metadata-review-packet/v2',
        'result':'ready-for-independent-review','action':TARGET,'publicationBaseCommit':base,
        'publicationBaseTree':readiness['metadataBaseTree'],'proofSourceCommit':PROOF,
        'evidenceCommit':evidence,'acceptedBindingsSha256':sha(accepted_raw),'acceptedRecords':records,
        'candidateSha256':CANDIDATE_SHA,'updaterSha256':UPDATER_SHA,'pendingPackageCommit':PENDING,
        'pendingPackageFiles':pending_files,'readinessSha256':sha(args.readiness.read_bytes()),
        'baselineBuilderRunPerformed':False,
        'fullBeforeAfterCopiesWritten':False,
        'snapshotSources':'Immutable Git and verified apply/before-apply backups for original bytes; actual repository files for generated bytes.',
        'builderAcceptanceSource':'Actual applied-metadata receipt and normal builder log, after application on the immutable current baseline',
        'readOnlyHelperSha256':sha(Path(__file__).read_bytes()),'appliedReceiptSha256':sha(applied_raw),
        'builderLogSha256':sha((args.apply_dir/'blueprint-build.log').read_bytes()),
        'statusCountsBefore':counts(old_m),'statusCountsAfter':counts(new_m),
        'activeActions':762,'dependencyArrows':2040,'originalFiveNeedsUnchanged':True,
        'exactThreeOriginalOpenConditions':True,'allPeerNodesAuditsAndHistoryPreserved':True,
        'frozenAndBuilderSha256':candidate['frozenAndBuilderSha256'],'svgReview':svg_review,
        'protectedInputCount':len(protected),'outputs':outputs,
        'boundary':'Read-only generated-output comparison, not mathematical acceptance or authorization to publish. Independent final review of this actual packet remains required.'}
    out.mkdir()
    for path in PATHS:
        diff=''.join(difflib.unified_diff(before[path].decode().splitlines(keepends=True),after[path].decode().splitlines(keepends=True),fromfile='a/'+path,tofile='b/'+path))
        dest=out/'diff'/(path+'.diff');dest.parent.mkdir(parents=True,exist_ok=True);dest.write_text(diff)
    (out/'accepted-bindings.json').write_bytes(accepted_raw)
    (out/'protected-inputs.json').write_bytes(encoded(protected))
    (out/'receipt.json').write_bytes(encoded(receipt))
    print(json.dumps({'result':receipt['result'],'outputs':len(outputs),'protectedInputs':len(protected),
        'receiptSha256':sha((out/'receipt.json').read_bytes()),'packet':str(out)},indent=2))

if __name__=='__main__': main()
