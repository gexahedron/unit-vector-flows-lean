#!/usr/bin/env python3
"""Pending target-only blueprint updater, reconstructed after executor replacement.

This utility does not accept proof evidence. Root supplies the actual independently
accepted, hash-bound records before applying. It performs no git or external write.
"""
from __future__ import annotations
import argparse, collections, copy, hashlib, json, pathlib, re, subprocess

HERE = pathlib.Path(__file__).resolve().parent
DATA = json.loads((HERE / 'metadata-reconstruction.json').read_bytes())
TARGET = DATA['originalNode']['id']
KEY = 'continuationLocalFullness4f58'
SOURCE_COMMIT = DATA['proofSourceCommit']
BASE_COMMIT = DATA['metadataBaseCommit']
SOURCE_PREFIX = 'JainFirst/Unconditional/ContinuationLocalFullness/'
SOURCES = [SOURCE_PREFIX + n + '.lean' for n in [
    'FixedParameter','RealCoordinate','NativeTopology','Curve',
    'Recovery','NativeRecovery','Paper','Audit']]
CONDITIONS = DATA['conditions']
EXPLANATION = DATA['explanation']
BOUNDARY = DATA['boundary']
HISTORY = 'blueprint/atomic/history/continuation-local-fullness-4f58-before.json'
JSON_PATHS = ['blueprint/milestones.json','blueprint/atomic/catalogue.json',
              'blueprint/atomic/manifest.json','blueprint/evidence/complete-source-audit.json']
FROZEN = list(DATA['frozen'])
GENERATED = ['blueprint/index.html','blueprint/dependency_graph.svg',
             'blueprint/archived.html','blueprint/bundled.html']
REQUIRED_RECORDS = ['verification','strictGate','audit','contractReview',
                    'evidenceReview','integrationReview']
GENERATED_NODE_FIELDS = {'sources','mathReferences','mathContext','mathReferenceNote'}

def sha(b): return hashlib.sha256(b).hexdigest()
def encoded(v): return (json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode()
def read_json(p): return json.loads(p.read_bytes())
def node_digest(n):
    v={k:v for k,v in n.items() if k not in GENERATED_NODE_FIELDS}
    return sha(json.dumps(v,ensure_ascii=False,sort_keys=True).encode())
def unique_node(d):
    hits=[n for n in d['nodes'] if n['id']==TARGET]
    if len(hits)!=1: raise ValueError('Expected exactly one target action')
    return hits[0]
def counts(d):
    c=collections.Counter(n['status'] for n in d['nodes'])
    return {k:c[k] for k in ['proved','open','conditional']}

def source_checks(repo):
    result=[]
    for module,name,kind,hypotheses in DATA['checks']:
        path=SOURCE_PREFIX+module+'.lean'
        lines=(repo/path).read_text().splitlines()
        found=[i+1 for i,line in enumerate(lines)
               if re.match(r'^(?:theorem|def|abbrev)\s+'+re.escape(name)+r'\b',line)]
        if len(found)!=1: raise ValueError('Source declaration missing: '+name)
        result.append({'path':path,'declaration':
            'JainFirst.Unconditional.ContinuationLocalFullness.'+name,
            'line':found[0],'role':'statement','materialHypotheses':hypotheses,'kind':kind})
    path=SOURCE_PREFIX+'Audit.lean'
    line=next(i+1 for i,s in enumerate((repo/path).read_text().splitlines()) if s=='run_cmd do')
    result.append({'path':path,
        'declaration':'run_cmd: exhaustive actual-origin/public-head/contract-body/recursive-axiom audit',
        'line':line,'role':'verification',
        'materialHypotheses':'Every actual-origin declaration of all seven implementation modules, including private/generated declarations; all 34 required exported heads with actual owner and kernel kind, all 16 definition bodies and complete public types. Acceptance depends on the completed strict run and independently reviewed recursive-axiom output.'})
    return result

def prepare(repo,out,snapshot):
    out.mkdir(parents=True,exist_ok=True)
    watched=JSON_PATHS+['blueprint/README.md']+FROZEN+GENERATED+SOURCES
    before={p:sha((repo/p).read_bytes()) for p in watched}
    docs={p:read_json(repo/p) for p in JSON_PATHS}
    original=copy.deepcopy(unique_node(docs[JSON_PATHS[0]]))
    original_audit=docs[JSON_PATHS[3]]['activeContracts'][TARGET]
    if original!=DATA['originalNode'] or original_audit!=DATA['originalSourceAudit']:
        raise ValueError('Concurrent original target or source-review change')
    if unique_node(docs[JSON_PATHS[1]])!=original:
        raise ValueError('Target catalogue and active action disagree')
    if original_audit['nodeSha256']!=node_digest(original):
        raise ValueError('Original target source-review digest does not match')
    remote=read_json(snapshot)
    if remote['sourceCommit']!=SOURCE_COMMIT: raise ValueError('Wrong source checkpoint')
    matched={}
    for item in remote['files']:
        patch=item['patch'].splitlines()
        if not re.fullmatch(r'@@ -0,0 \+1,\d+ @@',patch[0]) or not all(
                line.startswith('+') for line in patch[1:]):
            raise ValueError('Incomplete added-file source patch')
        raw=('\n'.join(line[1:] for line in patch[1:])+'\n').encode()
        if raw!=(repo/item['filename']).read_bytes():
            raise ValueError('Working source differs from published source commit')
        matched[item['filename']]=sha(raw)
    if matched!=DATA['hashes']: raise ValueError('Published eight-source hashes changed')
    if {p:before[p] for p in FROZEN}!=DATA['frozen']:
        raise ValueError('Reviewed frozen-layout or builder hash changed')
    candidate=copy.deepcopy(original)
    candidate.update(status='conditional',files=original['files']+SOURCES,
        conditionalOn=copy.deepcopy(CONDITIONS),
        evidence='PENDING EVIDENCE ACCEPTANCE; this candidate is not for publication. '+EXPLANATION)
    before_counts=counts(docs[JSON_PATHS[0]])
    after_counts=dict(before_counts)
    after_counts['open']-=1
    after_counts['conditional']+=1
    package={'schema':'continuation-local-fullness-pending-metadata/v1',
        'acceptanceStatus':'pending','publishable':False,'action':TARGET,
        'proofSourceCommit':SOURCE_COMMIT,'metadataBaseCommit':BASE_COMMIT,
        'sourceSha256':matched,'originalNode':original,'originalSourceAudit':original_audit,
        'candidateNode':candidate,'sourceChecks':source_checks(repo),
        'frozenAndBuilderSha256':{p:before[p] for p in FROZEN},
        'statusCountsBefore':before_counts,'statusCountsAfter':after_counts,
        'activeActions':len(docs[JSON_PATHS[0]]['nodes']),
        'dependencyArrows':sum(len(n['needs']) for n in docs[JSON_PATHS[0]]['nodes']),
        'remainingBoundary':BOUNDARY,'sourceCommitSnapshotSha256':sha(snapshot.read_bytes())}
    (out/'candidate.json').write_bytes(encoded(package))
    (out/'target.pending.json').write_bytes(encoded(candidate))
    template={'schema':'continuation-local-fullness-accepted-bindings/v1',
        'acceptanceStatus':'pending','action':TARGET,'proofSourceCommit':SOURCE_COMMIT,
        'publicationBaseCommit':BASE_COMMIT,'sourceSha256':matched,
        'records':{k:{'path':'','sha256':'','result':'pending'} for k in REQUIRED_RECORDS},
        'note':'Pending configuration only. Supply the actual independently accepted durable records after acceptance; this file is not proof evidence.'}
    (out/'accepted-bindings.template.json').write_bytes(encoded(template))
    after={p:sha((repo/p).read_bytes()) for p in watched}
    if after!=before: raise ValueError('Watched repository file changed during preparation')
    receipt={'acceptanceStatus':'pending','repositoryFilesUnchanged':True,
        'before':before,'after':after,'candidateSha256':sha(encoded(package)),
        'matchesPreEvictionCandidate':sha(encoded(package))==DATA['priorCandidateSha256']}
    (out/'preparation-receipt.json').write_bytes(encoded(receipt))
    print(json.dumps({k:v for k,v in receipt.items() if k not in ['before','after']},indent=2))

def checked_records(repo,accepted):
    records=accepted.get('records',{})
    if set(records)!=set(REQUIRED_RECORDS):
        raise ValueError('Supply exactly six actual accepted evidence bindings')
    for name,r in records.items():
        p=r.get('path','')
        actual=(repo/p).resolve()
        if (r.get('result')!='accepted' or not p or pathlib.Path(p).is_absolute()
            or not actual.is_relative_to(repo.resolve()) or not actual.is_file()
            or not re.fullmatch('[0-9a-f]{64}',r.get('sha256',''))
            or sha(actual.read_bytes())!=r['sha256']):
            raise ValueError('Missing, pending or mismatched evidence: '+name)
    return copy.deepcopy(records)

def apply(repo,out,accepted_path):
    package=read_json(out/'candidate.json')
    accepted=read_json(accepted_path)
    if (accepted.get('schema')!='continuation-local-fullness-accepted-bindings/v1'
        or accepted.get('acceptanceStatus')!='accepted' or accepted.get('action')!=TARGET
        or accepted.get('proofSourceCommit')!=SOURCE_COMMIT
        or accepted.get('sourceSha256')!=package['sourceSha256']
        or not re.fullmatch('[0-9a-f]{40}',accepted.get('publicationBaseCommit',''))):
        raise ValueError('Pending or incompatible accepted-inputs record; nothing applied')
    for p,h in {**package['sourceSha256'],**package['frozenAndBuilderSha256']}.items():
        if sha((repo/p).read_bytes())!=h:
            raise ValueError('Reviewed source, frozen geometry or builder changed: '+p)
    records=checked_records(repo,accepted)
    before_raw={p:(repo/p).read_bytes() for p in JSON_PATHS+['blueprint/README.md']+GENERATED}
    docs={p:json.loads(before_raw[p]) for p in JSON_PATHS}
    original=copy.deepcopy(unique_node(docs[JSON_PATHS[0]]))
    old_review=docs[JSON_PATHS[3]]['activeContracts'][TARGET]
    if (original!=package['originalNode'] or unique_node(docs[JSON_PATHS[1]])!=original
            or old_review!=package['originalSourceAudit']):
        raise ValueError('Concurrent target action or source-review change; nothing applied')
    if any(KEY in d for d in [docs[JSON_PATHS[1]]['sourceEvidence'],docs[JSON_PATHS[2]],
                              docs[JSON_PATHS[3]]]) or (repo/HISTORY).exists():
        raise ValueError('Publication/history already exists; inspect before retry')
    before_counts=counts(docs[JSON_PATHS[0]])
    new=copy.deepcopy(package['candidateNode'])
    new['evidence']=EXPLANATION+' Accepted evidence: '+records['verification']['path']+'.'
    changed_fields={k for k in original.keys()|new.keys() if original.get(k)!=new.get(k)}
    if changed_fields-{'status','files','evidence','conditionalOn'}:
        raise ValueError('Original mathematical contract changed')
    for d in [docs[JSON_PATHS[0]],docs[JSON_PATHS[1]]]:
        for i,n in enumerate(d['nodes']):
            if n['id']==TARGET: d['nodes'][i]=copy.deepcopy(new)
    after_counts=counts(docs[JSON_PATHS[0]])
    history={'action':TARGET,'originalReadCommit':accepted['publicationBaseCommit'],
        'originalAction':original,'originalSourceAudit':old_review,
        'preservedStatementAssumptionsAndPrerequisites':True}
    history_bytes=encoded(history)
    summary={'action':TARGET,'status':'conditional','acceptance':records['verification']['path'],
        'proofSourceCommit':SOURCE_COMMIT,'publicationBaseCommit':accepted['publicationBaseCommit'],
        'originalActionHistory':HISTORY,'originalPrerequisites':copy.deepcopy(original['needs']),
        'conditionalOn':copy.deepcopy(CONDITIONS),'nodeSha256':node_digest(new),
        'statusCountsBefore':before_counts,'statusCountsAfter':after_counts,
        'remainingBoundary':BOUNDARY,'originalStatementAssumptionsAndNeedsPreserved':True,
        'allOtherActionsPreserved':True,'frozenStructureAndGeometryPreserved':True,
        'sourceSha256':package['sourceSha256'],'acceptedEvidence':records}
    evidence=copy.deepcopy(summary)
    evidence.update(current=True,scope=EXPLANATION,records=[
        {'path':p,'sourceSha256':package['sourceSha256'][p],'activeSupport':[TARGET]} for p in SOURCES])
    docs[JSON_PATHS[1]]['sourceEvidence'][KEY]=evidence
    docs[JSON_PATHS[2]]['preserved'][HISTORY.removeprefix('blueprint/')]=sha(history_bytes)
    docs[JSON_PATHS[2]][KEY]=copy.deepcopy(summary)
    audit=docs[JSON_PATHS[3]]
    audit['activeContracts'][TARGET]={'nodeSha256':node_digest(new),
        'reviewBasis':list(dict.fromkeys(old_review['reviewBasis']+[KEY])),
        'sourceChecks':package['sourceChecks']}
    for p,h in package['sourceSha256'].items():
        if p in audit['sourceSha256'] and audit['sourceSha256'][p]!=h:
            raise ValueError('Existing reviewed source hash conflict')
        audit['sourceSha256'][p]=h
    audit['statusCounts']=after_counts
    audit[KEY]=copy.deepcopy(summary)
    for r in records.values():
        p=r['path']
        relative=p.removeprefix('blueprint/') if p.startswith('blueprint/') else '../'+p
        if relative in audit['reviewFiles'] and audit['reviewFiles'][relative]!=r['sha256']:
            raise ValueError('Existing review-file hash conflict')
        audit['reviewFiles'][relative]=r['sha256']
    readme=before_raw['blueprint/README.md'].decode()
    nodes=len(docs[JSON_PATHS[0]]['nodes'])
    edges=sum(len(n['needs']) for n in docs[JSON_PATHS[0]]['nodes'])
    sentence=(f'The active graph contains **{nodes} actions and {edges} arrows: '
              f'{after_counts["proved"]} Formalized, {after_counts["open"]} Open '
              f'and {after_counts["conditional"]} Conditional**.')
    readme,n=re.subn(r'The active graph contains \*\*\d+ actions and \d+ arrows: \d+ Formalized, \d+ Open and \d+ Conditional\*\*\.',
                    sentence,readme,count=1)
    if n!=1 or '<!-- BEGIN continuation-local-fullness-4f58 -->' in readme:
        raise ValueError('README summary or publication block conflict')
    readme+=('\n\n<!-- BEGIN continuation-local-fullness-4f58 -->\n'
        '## Local fullness in the original continuation fibre\n\n'
        'The [accepted continuation local-fullness proof](../'+records['verification']['path']+') '
        'makes the same literal recovery curve an open embedding in its original native index-one '
        'fibre, conditional on its unchanged injectivity, continuity and retained-index inputs. '
        'Every open neck interval around a sufficiently late neck therefore fills a neighbourhood '
        'of that recovery. The real native coordinate is constructed from the same retained '
        'chart and actual represented derivative; no native coordinate or replacement index '
        'is assumed. The proof keeps the selected member, parameter, positive weight, full '
        'endpoints, boundary tracks, frames, phase and corrections fixed, and the compiled '
        'paper eliminator covers all nine original continuation constructors. Only this action '
        'moves from Open to Conditional; its original statement, assumptions, five prerequisite '
        'arrows and frozen geometry are preserved. '+BOUNDARY+'\n'
        '<!-- END continuation-local-fullness-4f58 -->\n')
    planned={p:encoded(d) for p,d in docs.items()}
    planned.update({HISTORY:history_bytes,'blueprint/README.md':readme.encode()})
    for p in JSON_PATHS[:2]:
        if [n for n in json.loads(before_raw[p])['nodes'] if n['id']!=TARGET]!=[
                n for n in docs[p]['nodes'] if n['id']!=TARGET]:
            raise ValueError('Non-target action changed')
    previous=json.loads(before_raw[JSON_PATHS[3]])['activeContracts']
    if {k:v for k,v in previous.items() if k!=TARGET}!={k:v for k,v in
            audit['activeContracts'].items() if k!=TARGET}:
        raise ValueError('Non-target source review changed')
    backup=out/'before-apply'
    backup.mkdir(exist_ok=False)
    for p,raw in before_raw.items():
        dst=backup/p
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.write_bytes(raw)
    for p,raw in planned.items():
        dst=repo/p
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.write_bytes(raw)
    run=subprocess.run(['python','blueprint/build.py'],cwd=repo,capture_output=True,text=True)
    (out/'blueprint-build.log').write_text(run.stdout+run.stderr)
    if run.returncode:
        raise RuntimeError('Ordinary blueprint build failed; changes retained for review, do not publish')
    for p,h in package['frozenAndBuilderSha256'].items():
        if sha((repo/p).read_bytes())!=h: raise ValueError('Frozen geometry or builder changed')
    changed=[p for p,raw in before_raw.items() if raw!=(repo/p).read_bytes()]
    if any(p in changed for p in GENERATED[2:]):
        raise ValueError('Archived/bundled page changed unexpectedly; do not publish')
    receipt={'schema':'continuation-local-fullness-scoped-metadata-update/v1',
        'action':TARGET,'proofSourceCommit':SOURCE_COMMIT,
        'acceptedBindingsSha256':sha(accepted_path.read_bytes()),'changedPaths':changed+[HISTORY],
        'statusCountsBefore':before_counts,'statusCountsAfter':after_counts,
        'activeActions':nodes,'dependencyArrows':edges,
        'frozenAndBuilderSha256':package['frozenAndBuilderSha256'],
        'beforeSha256':{p:sha(raw) for p,raw in before_raw.items()},
        'afterSha256':{p:sha((repo/p).read_bytes()) for p in changed+[HISTORY]},
        'allOtherActionsAndSourceReviewsPreserved':True,'builderExitCode':0,
        'acceptanceBoundary':'Metadata update only; original proof/evidence acceptance is in supplied independent records. Independent final generated-diff review remains required.'}
    (out/'applied-metadata-receipt.json').write_bytes(encoded(receipt))
    print(json.dumps(receipt,ensure_ascii=False,indent=2))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['prepare','apply'])
    p.add_argument('--repo',type=pathlib.Path,default=pathlib.Path('/home/agent/jain-4f58/repo'))
    p.add_argument('--out',type=pathlib.Path,default=HERE/'local-fullness-metadata')
    p.add_argument('--source-snapshot',type=pathlib.Path,default=HERE/'local-fullness-source-commit.json')
    p.add_argument('--accepted-bindings',type=pathlib.Path)
    a=p.parse_args()
    if a.out.resolve().is_relative_to(a.repo.resolve()):
        raise ValueError('Pending artifacts must stay outside the active repository')
    if a.mode=='prepare': prepare(a.repo,a.out,a.source_snapshot)
    else:
        if a.accepted_bindings is None:
            raise ValueError('Apply requires the actual final accepted bindings')
        apply(a.repo,a.out,a.accepted_bindings)

if __name__=='__main__': main()
