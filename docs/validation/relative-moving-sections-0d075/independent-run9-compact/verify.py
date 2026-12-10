#!/usr/bin/env python3
"""Read-only independent original-archive and fresh-record review. Never runs Lean."""
import collections, gzip, hashlib, json, resource, tarfile, zipfile
from pathlib import Path, PurePosixPath
resource.setrlimit(resource.RLIMIT_AS, (384*1024*1024,384*1024*1024))
HERE=Path(__file__).resolve().parent
PINS=json.loads((HERE/'run9-compact-pins.json').read_text())
PARTS=('.olean.private','.olean.server','.ir.sig','.olean','.ilean','.ir')
def require(v, m):
    if not v: raise ValueError(m)
def digest(stream):
    h=hashlib.sha256();n=0
    while True:
        b=stream.read(1024*1024)
        if not b: break
        n+=len(b);h.update(b)
    return n,h.hexdigest()
def hashed(path):
    with path.open('rb') as f: return digest(f)
def unique(pairs):
    out={}
    for k,v in pairs:
        require(k not in out,'duplicate JSON key');out[k]=v
    return out
def load(path):return json.loads(path.read_bytes(),object_pairs_hook=unique)
def part(path):
    for marker in ('/common-strict-run/strict/','/lib/lean/'):
        if marker in path:
            rel=path.split(marker,1)[1];break
    else:
        require(path.startswith('strict/'),'unknown artifact path');rel=path[7:]
    require(not PurePosixPath(rel).is_absolute() and '..' not in PurePosixPath(rel).parts,'unsafe artifact')
    for s in PARTS:
        if rel.endswith(s):return rel[:-len(s)].replace('/','.'),s
    raise ValueError('unsupported suffix')
reports=[]
for pin in PINS['runs']:
    run=str(pin['run']);base=Path('/tmp/jain-0d075/build/recovered-run-'+run);e=base/'extracted/evidence'
    require(hashed(base/'provider.zip')==(pin['bytes'],pin['zip_sha256']),'provider ZIP identity')
    provider=load(base/'provider.json')
    require(provider['id']==pin['artifact'] and provider['digest']=='sha256:'+pin['zip_sha256'] and provider['size_in_bytes']==pin['bytes'],'provider metadata')
    require(provider['workflow_run']['id']==pin['run'] and provider['workflow_run']['head_sha']==pin['helper'],'provider producer')
    with zipfile.ZipFile(base/'provider.zip') as z:
        require(z.namelist()==['evidence.tar.gz','evidence.sha256'],'ZIP inventory')
        with z.open('evidence.tar.gz') as f:zip_inner=digest(f)
        require(zip_inner==hashed(base/'evidence.tar.gz') and zip_inner[1]==pin['tar_sha256'],'inner member identity')
        require(z.read('evidence.sha256').decode().split()[0]==pin['tar_sha256'],'original inner checksum')
    with gzip.open(base/'evidence.tar.gz','rb') as f:raw_tar=digest(f)
    members={}
    with tarfile.open(base/'evidence.tar.gz','r|gz') as tar:
        for m in tar:
            parts=PurePosixPath(m.name).parts
            require(parts and not m.name.startswith('/') and '..' not in parts and parts[0]=='evidence','unsafe TAR path')
            if m.isdir():continue
            require(m.isfile(),'nonregular TAR member')
            name='/'.join(parts[1:]);require(name and name not in members,'duplicate TAR member')
            with tar.extractfile(m) as f: size,sha=digest(f)
            require(size==m.size,'member size')
            members[name]={'bytes':size,'sha256':sha}
    recorded={x['path'].removeprefix('evidence/'): {'bytes':x['bytes'],'sha256':x['sha256']} for x in load(base/'member-inventory.json')}
    require(recorded==members,'recovered member inventory differs')
    # Each extracted file actually consumed by this review is checked against the original TAR.
    def original(name):
        require(name in members,'missing original '+name)
        require(hashed(e/name)==(members[name]['bytes'],members[name]['sha256']),'extracted byte change '+name)
        return load(e/name)
    require(members['exact-inherited-cohort-requirements.json']['sha256']==PINS['requirements'],'requirements identity')
    require(members['inherited-qualification.json']['sha256']==PINS['qualification'],'qualification identity')
    req=original('exact-inherited-cohort-requirements.json')
    qual=original('inherited-qualification.json')
    expected=req['expected_artifacts'];selected=req['selected_modules']
    require(len(selected)==2456 and sum(len(x) for x in expected.values())==21054,'qualified scope')
    for mod,choice in selected.items():
        rname='inherited/'+choice['origin']+'/receipts/'+mod+'.json'
        lname='inherited/'+choice['origin']+'/logs/'+mod+'.log'
        require(members[rname]['sha256']==choice['receipt_sha256'],'original receipt identity')
        r=original(rname)
        require(r['module']==mod and r['stable'] is True and r['exit_code']==0 and r['all_six_artifacts'] is True,'original acceptance record')
        require(r['source_and_imports_before']==r['source_and_imports_after'],'original input stability')
        require(r['compilerDistribution']['lean_binary_sha256']==PINS['compiler'],'original compiler')
        require(members[lname]['sha256']==r['log_sha256'],'original log identity')
        own=[v for p,v in r['source_and_imports_after'].items() if p.endswith('/'+mod.replace('.','/')+'.lean')]
        require(own==[choice['source_sha256']],'original source identity')
        require(len(r['artifacts'])==6,'original six part family')
        roots=set()
        for s in PARTS:
            tail=mod.replace('.','/')+s
            paths=[p for p in r['artifacts'] if p.endswith('/'+tail)]
            require(len(paths)==1 and r['artifacts'][paths[0]]==expected[mod][s],'original output hash')
            roots.add(paths[0][:-len(tail)])
        require(len(roots)==1,'original output namespace')
    source_pin=PINS['bindings'][run]
    require({n.removeprefix('proof-source/') for n in members if n.startswith('proof-source/')}==set(source_pin),'source key inventory')
    for rel,sha in source_pin.items():
        require(members['proof-source/'+rel]['sha256']==sha,'frozen source/config binding')
    require(members['executed-validator.py']['sha256']==PINS['validators'][run],'executed validator identity')
    context=original('context.json')
    require(context['proof_source_commit']==pin['proof'] and context['compiler_sha256']==PINS['compiler'] and context['requirements_sha256']==PINS['requirements'],'context identity')
    for key,v in {'GITHUB_SHA':pin['helper'],'GITHUB_RUN_ID':run,'GITHUB_RUN_ATTEMPT':'1','GITHUB_REPOSITORY':'gexahedron/unit-vector-flows-lean'}.items():
        require(context['producer'][key]==v,'producer '+key)
    source_map={k[:-5].replace('/','.'):v for k,v in source_pin.items() if k.startswith('JainFirst/') and k.endswith('.lean')}
    roots=set(source_map);audit='JainFirst.Pairwise.NativeRelativeContinuationSectionMovingConstructedAudit'
    audits=[audit] if run=='48448349669' else []
    plan=original('common-strict-run/plan.json')
    require(plan['source_commit']==pin['proof'] and plan['whole_project'] is False and set(plan['roots'])==roots and len(plan['roots'])==len(roots) and plan['source_sha256']==source_map and plan['audits']==audits,'plan source and scope')
    require(plan['action']==('continuation-analysis--parameter-sections' if audits else None),'plan action')
    result=original('common-strict-run/strict-results.json');rows=result['records']
    require(len(rows)==len(roots) and {r['module'] for r in rows}==roots and result['audits']==audits,'result inventory')
    borrow=original('common-strict-run/strict-inherited.json')
    require(borrow['inputs_stable'] is True and len(borrow['owned_roots'])==len(roots) and set(borrow['owned_roots'])==roots,'borrowed stability and exclusions')
    repo_paths=[p.removesuffix('lean-toolchain') for p in qual['original_inputs'] if p.endswith('/lean-toolchain')]
    require(len(repo_paths)==1,'repo path uniqueness');repo=repo_paths[0]
    lane='moving' if audits else 'compact'
    strict=repo+'.lean-ci/'+lane+'-0d075/evidence/common-strict-run/strict/'
    expected_borrow={strict+m.replace('.','/')+s:{'source':repo+'.lake/build/lib/lean/'+m.replace('.','/')+s,'sha256':expected[m][s]} for m in selected for s in PARTS}
    require(len(expected_borrow)==14736 and borrow['borrowed']==expected_borrow,'borrowed exact map')
    available={};outs={};logs=set();ic=collections.Counter();summaries=[]
    for row in rows:
        mod,status=row['module'],row['status']
        if status=='blocked-by-failed-owned-import':
            require(set(row)=={'module','status'},'blocked record invocation');summaries.append(row);continue
        require(status in ('passed','failed'),'unknown status')
        require(row['source_sha256']==source_map[mod] and row['compiler_sha256']==PINS['compiler'] and row['inputs_stable'] is True,'reached source/compiler/stability')
        cmd=row['compiler_command']
        require(row['command']==cmd and len(cmd)==9 and cmd[0].endswith('/bin/lean') and cmd[1:5]==['-DwarningAsError=true','-j1','-M6000','-o'] and cmd[5]==strict+mod.replace('.','/')+'.olean' and cmd[6:8]==['-i',strict+mod.replace('.','/')+'.ilean'] and cmd[8]==repo+mod.replace('.','/')+'.lean','compiler command')
        require((row['exit_code']==0)==(status=='passed'),'status/exit')
        for path,sha in row['imports_sha256'].items():
            m,s=part(path)
            if m in roots:
                require(path==strict+m.replace('.','/')+s and available.get((m,s))==sha,'fresh owned input')
                ic['fresh_owned']+=1
            elif path in expected_borrow:
                require(expected_borrow[path]['sha256']==sha,'inherited project input');ic['inherited_project']+=1
            elif path in qual['physical_artifacts']:
                require(qual['physical_artifacts'][path]==sha and expected.get(m,{}).get(s)==sha,'qualified external input');ic['qualified_external']+=1
            else:
                require(m=='Init' and PINS['init'].get('Init'+s)==sha and path==cmd[0].removesuffix('/bin/lean')+'/lib/lean/Init'+s,'core input');ic['pinned_Init']+=1
        lname='common-strict-run/logs/'+mod+'.log';logs.add(lname)
        require(members[lname]['sha256']==row['log_sha256'],'fresh log')
        family={'strict/'+mod.replace('.','/')+s for s in PARTS}
        require(set(row['outputs_sha256'])==(family if status=='passed' else set()),'fresh output family')
        for path,sha in row['outputs_sha256'].items():
            name='common-strict-run/'+path
            require(members[name]['sha256']==sha,'fresh physical output');outs[name]=sha
        if status=='passed':
            for s in PARTS:available[(mod,s)]=row['outputs_sha256']['strict/'+mod.replace('.','/')+s]
        summaries.append({'module':mod,'status':status,'exit_code':row['exit_code'],'source_sha256':row['source_sha256'],'log_sha256':row['log_sha256'],'output_parts':len(row['outputs_sha256']),'inputs_stable':True})
    require({n for n in members if n.startswith('common-strict-run/logs/')}==logs,'extra/missing log')
    require({n for n in members if n.startswith('common-strict-run/strict/')}==set(outs),'extra/missing output')
    summary=original('strict-summary.json')
    require(summary['source_commit']==pin['proof'] and summary['common_helper_sha256']==PINS['common'],'summary identity')
    require(summary['status']=='failed' and summary['exit_code']==1,'aggregate result')
    if not audits:
        diagnostic=original('diagnostic-roots.json')
        require(context['audit_executed'] is False and summary['audit_executed'] is False and context['owned_roots_sha256']==source_map and diagnostic['source_commit']==pin['proof'] and diagnostic['roots_sha256']==source_map and diagnostic['audits']==[],'compact diagnostic scope')
    reports.append({'run_id':pin['run'],'proof_commit':pin['proof'],'helper_commit':pin['helper'],'artifact_id':pin['artifact'],'provider_zip_bytes':pin['bytes'],'provider_zip_sha256':pin['zip_sha256'],'inner_tar_gz_sha256':pin['tar_sha256'],'raw_tar_bytes':raw_tar[0],'raw_tar_sha256':raw_tar[1],'regular_members':len(members),'frozen_source_bindings':source_pin,'original_receipts':2456,'original_logs':2456,'qualified_artifact_parts':21054,'borrowed_project_parts':14736,'imports':dict(ic),'fresh_output_parts':len(outs),'counts':dict(collections.Counter(r['status'] for r in rows)),'audit_status':next((r['status'] for r in rows if r['module']==audit),'not-requested-research-diagnostic'),'records':summaries,'mismatches':[]})
report={'schema':'jain-independent-physical-run9-compact-review/v1','reviewer':'claims_scout','status':'all checked identities and physical bytes match','runs':reports,'scope':'Original immutable runs only. No new compiler invocation, exhaustive audit acceptance, or action closure.','requirements_sha256':PINS['requirements'],'qualification_sha256':PINS['qualification'],'verifier_sha256':hashed(Path(__file__))[1],'pins_sha256':hashed(HERE/'run9-compact-pins.json')[1],'max_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss}
dest=HERE/'run9-compact-independent-physical-review.json'
with dest.open('x') as f:json.dump(report,f,indent=2);f.write('\n')
print(json.dumps({'report':str(dest),'sha256':hashed(dest)[1],'bytes':dest.stat().st_size,'runs':[{'run_id':r['run_id'],'members':r['regular_members'],'counts':r['counts'],'imports':r['imports'],'outputs':r['fresh_output_parts']} for r in reports],'max_rss_kib':report['max_rss_kib']}))
