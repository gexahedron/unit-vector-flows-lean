#!/usr/bin/env python3
"""Independent consumer, reconstructed after executor loss on 2026-12-07.

No compiler, Lake, producer scheduler, or proof-output mutation is performed.
Inputs are an authenticated ZIP, independently fetched live provider records,
and frozen expectations reconstructed from a previously reviewed artifact plus
immutable Git objects. This is a new implementation, not the lost reviewer's
byte identity. The only executed producer code is its byte-pinned PURE audit
log parser. All receipt, input, output, recipe and DAG checks below are consumer
calculations. Diagnostic success never implies contribution acceptance.
"""
import argparse, base64, collections, hashlib, importlib.util, json, math
from pathlib import Path, PurePosixPath
import re, stat, sys, traceback, zipfile

BASE='/workspace/scratch/33b22a72589c'
REPO=BASE+'/unit-vector-flows-lean'
LEAN='/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean'
COMPILER='db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00'
COMPILER_DIST={'release':'v4.36.0','lean_binary_sha256':COMPILER}
SUFFIXES=('.olean','.olean.private','.olean.server','.ir','.ilean','.ir.sig')
MEMORY_LOG=(b"libc++abi: terminating due to uncaught exception of type lean::memory_exception: "
 b"excessive memory consumption detected at 'interpreter' "
 b"(potential solution: increase memory consumption threshold)")

def check(ok, message):
    if not ok: raise ValueError(message)
def sha(b): return hashlib.sha256(b).hexdigest()
def canonical(x): return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=True).encode()
def unique_json(b):
    def pairs(xs):
        r={}
        for k,v in xs:
            check(k not in r,'Duplicate JSON key '+k); r[k]=v
        return r
    def invalid(x): raise ValueError('Non-finite JSON '+x)
    return json.loads(b,object_pairs_hook=pairs,parse_constant=invalid)
def load(p): return unique_json(Path(p).read_bytes())
def part_paths(node): return [node['output'][:-6]+s for s in SUFFIXES]
def times(q):
    c=q['ciExecution']; a,b=c['started_unix_time'],c['finished_unix_time']
    check(all(type(x) in (int,float) and math.isfinite(x) for x in (a,b)) and 0<a<=b,'Invalid invocation times')
    check(all(isinstance(c[k],str) and re.fullmatch(r'[1-9][0-9]*',c[k]) for k in ('GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT')),'Invalid run IDs')
    check(all(isinstance(c[k],str) and re.fullmatch(r'[0-9a-f]{40}',c[k]) for k in ('GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA')),'Invalid workflow IDs')
    check(c['GITHUB_SHA']==c['CONSERVATION_CI_WORKFLOW_SHA'],'Workflow IDs disagree')
    return a,b

class Review:
    def __init__(self,args):
        self.args=args; self.e=load(args.expectation); self.report={'schema':'relative-readout-independent-reconstruction/v1','acceptance':False,'reconstructed_verifier_sha256':sha(Path(__file__).read_bytes()),'checks':[],'owned':{}}
        self.frozen={}
        for label,row in self.e['frozen_inputs'].items():
            p=Path(args.expectation).parent/row['path']; b=p.read_bytes()
            check(sha(b)==row['sha256'],'Frozen recovery input differs: '+label)
            self.frozen[label]=unique_json(b)
        self.nodes=self.frozen['graph']; self.parser=self.frozen['parser']; self.sources=self.frozen['sources']
        self.package_configs=self.frozen['package_configuration']; self.artifacts={}
        self.owned=self.e['targets']; self.project={m for m,n in self.nodes.items() if n['root']==REPO}; self.prereqs=self.project-set(self.owned)
        self.config={REPO+'/'+p:h for p,h in self.e['configuration'].items()}
        self.cert_memo={}; self.reach_memo={}; self.visiting=set(); self.index={m:i for i,m in enumerate(sorted(self.nodes))}
    def note(self,s): self.report['checks'].append(s)
    def read(self,n): return self.z.read(n)
    def j(self,n): return unique_json(self.read(n))
    def archive(self):
        raw=Path(self.args.artifact).read_bytes()
        check(len(raw)==self.e['artifact']['bytes'] and sha(raw)==self.e['artifact']['sha256'],'Outer archive mismatch')
        self.z=zipfile.ZipFile(self.args.artifact); infos=self.z.infolist(); names=[i.filename for i in infos]
        check(len(names)==len(set(names)),'Duplicate ZIP names')
        self.man=self.j('manifest.json'); check(set(names)==set(self.man['files'])|{'manifest.json'},'ZIP/manifest membership differs')
        for i in infos:
            n=i.filename;p=PurePosixPath(n);mode=i.external_attr>>16
            check(str(p)==n and not p.is_absolute() and '..' not in p.parts and not i.is_dir(),'Unsafe archive path '+n)
            check(not stat.S_ISLNK(mode) and (stat.S_IFMT(mode) in (0,stat.S_IFREG)),'Nonregular archive member '+n)
            b=self.read(n)
            if n!='manifest.json': check(self.man['files'][n]=={'bytes':len(b),'sha256':sha(b)},'Manifest bytes differ '+n)
        check(self.man['schema']=='relative-readout-focused-evidence/v1','Wrong manifest schema')
        for k,v in {'source_commit':self.e['proof'],'run_id':str(self.e['run']),'run_attempt':str(self.e['attempt']),'compiler_sha256':COMPILER,'workflow_commit':self.e['executed'],'workflow_sha':self.e['executed']}.items(): check(self.man[k]==v,'Manifest '+k)
        self.report.update(artifact=self.e['artifact'],manifest_sha256=sha(self.read('manifest.json')),manifest_members=len(self.man['files']),proof=self.e['proof'],run=self.e['run'],executed=self.e['executed'])
        self.note('Every ZIP member and exact manifest membership authenticated')
    def provider(self):
        o=self.frozen['live_metadata']; run=o['run']; arts=o['artifacts']['artifacts']; x=o['executed']; main=o['main']['commit']['sha']
        check(run['id']==self.e['run'] and run['run_attempt']==self.e['attempt'] and run['head_sha']==self.e['helper'],'Live run identity')
        check(run['event']=='pull_request' and run['status']=='completed' and run['path']==self.e['workflow_path'],'Live run status/workflow')
        check(run['repository']['id']==1477884363 and run['repository']['full_name']=='gexahedron/unit-vector-flows-lean','Live repository identity')
        prs=[p for p in run['pull_requests'] if p['number']==self.e['pr']];check(len(prs)==1 and prs[0]['head']['sha']==self.e['helper'],'Live PR identity')
        providers=[a for a in arts if a['id']==self.e['artifact']['id']];check(len(providers)==1,'Artifact missing/duplicated')
        p=providers[0];wr=p['workflow_run']
        check(p['name']==self.e['artifact']['name'] and p['size_in_bytes']==self.e['artifact']['bytes'] and p['digest']=='sha256:'+self.e['artifact']['sha256'] and p['expired'] is False,'Provider artifact bytes')
        check(wr['id']==self.e['run'] and wr['head_sha']==self.e['helper'] and wr['repository_id']==1477884363 and wr['head_repository_id']==1477884363,'Artifact run binding')
        parents=[q['sha'] for q in x['parents']];check(x['sha']==self.e['executed'] and len(parents)==2 and self.e['helper'] in parents,'Executed helper ancestry')
        actual=[p for p in parents if p!=self.e['helper']][0];recorded=prs[0]['base']['sha']
        nodes={n['sha']:n['parents'] for n in self.frozen['main_ancestry']}
        def path(start,goal):
            todo=[(start,[start])];seen=set()
            while todo:
                n,p=todo.pop()
                if n==goal:return p
                if n in seen:continue
                seen.add(n);todo.extend((d,p+[d]) for d in nodes.get(n,[]))
            return None
        a,b=path(main,actual),path(main,recorded)
        check(a and b,'Executed/recorded bases lack authenticated main ancestry')
        self.report['provider']={'conclusion':run['conclusion'],'recorded_base':recorded,'executed_base':actual,'observed_main':main,'main_to_executed_base':a,'main_to_recorded_base':b,'actual_base_is_ancestor_of_recorded':path(recorded,actual) is not None,'recorded_base_is_ancestor_of_actual':path(actual,recorded) is not None}
        self.note('Live run/artifact, executed helper parent and both base ancestries authenticated; metadata discrepancy retained')
    def controls_and_sources(self):
        for name,h in self.e['controls'].items():check(sha(self.read('helpers/'+name))==h,'Executed control bytes '+name)
        check(self.e['controls']['audit_evidence.py']=='619f42206ea4aed36627deaebf4fcfafb1fa45038d1141f8c7be5704e0f99b60','Pure audit parser pin')
        self.spec=self.j('helpers/expected-sources.json');check(self.spec['targets']==self.owned and self.spec['source_commit']==self.e['proof'],'Owned spec identity')
        check(self.spec['files']==self.e['owned_sources'] and self.spec['configuration_files']==self.e['configuration'],'Owned/configuration spec pins')
        for p,h in {**self.e['owned_sources'],**self.e['configuration'],self.e['manifest']['path']:self.e['manifest']['sha256']}.items():check(sha(self.read('proof-source/'+p))==h,'Proof/configuration/manifest bytes '+p)
        check(self.j('proof-source/'+self.e['manifest']['path'])==self.e['manifest']['content'],'Contribution manifest')
        self.note('All fifteen executed controls and exact owned/configuration/manifest bytes match independent Git pins')
    def graph(self):
        check(self.j('current-closure.json')==self.nodes,'Current graph differs from reconstructed immutable-source graph')
        p=self.j('exact-import-closure.json');check(p==self.parser,'Actual Lean header parse differs from frozen reconstruction')
        check(p['schema']=='relative-homotopy-exact-import-closure/v1' and p['compiler_sha256']==COMPILER and p['parser_sha256']==self.e['controls']['ImportHeaders.lean'],'Actual parser identity')
        check(set(p['modules'])==set(self.nodes)==set(self.sources),'Complete graph/parser/source membership')
        check(len(self.nodes)==10521 and len(self.project)==2231 and len(self.prereqs)==2226,'Closure counts')
        packages=set(self.e['package_revisions'])
        for m,n in self.nodes.items():
            rel=m.replace('.','/');r=n['root']
            check(r==REPO or (r.startswith(REPO+'/.lake/packages/') and r.rsplit('/',1)[1] in packages),'Unknown source root '+m)
            check(n['source']==r+'/'+rel+'.lean' and n['output']==r+'/.lake/build/lib/lean/'+rel+'.olean','Noncanonical graph path '+m)
            check([row[0] for row in p['modules'][m]['imports'] if row[0] in self.nodes]==[d for d in n['imports'] if d in self.nodes],'Effective parser edges '+m)
            check(p['modules'][m]['source_sha256']==self.sources[m],'Parsed source identity '+m)
        self.note('Complete 10,521-module actual header graph matched independently reconstructed immutable source graph')
    def package_options(self,m):
        root=self.nodes[m]['root'].rsplit('/',1)[1]
        if root=='mathlib' and m.split('.')[0] in ('Mathlib','Archive','Counterexamples'):
            return ['-Dpp.unicode.fun=true','-DautoImplicit=false','-DmaxSynthPendingDepth=3','-Dweak.linter.unreachableTactic=false','-Dweak.linter.unnecessarySeqFocus=false','-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.style.header=true','-Dweak.linter.checkInitImports=true','-Dweak.linter.allScriptsDocumented=true','-Dweak.linter.style.longFile=1500']
        if root=='TauCeti' and m.split('.')[0]=='TauCeti':return ['-Dweak.linter.mathlibStandardSet=true','-Dweak.linter.unusedVariables.analyzeTactics=true','-Dweak.linter.style.longFile=1500','-Dweak.linter.style.longFileDefValue=1500','-Dweak.linter.style.header=true','-DwarningAsError=true']
        return []
    def certificate(self,m):
        def digest(d):
            if d in self.cert_memo:return self.cert_memo[d]
            check(d not in self.visiting,'Source cycle '+d);self.visiting.add(d)
            if d not in self.nodes:payload={'builtin':d,'compiler':COMPILER};reach=0
            else:
                n=self.nodes[d];deps=[[q,digest(q)] for q in n['imports']];reach=1<<self.index[d]
                for q in n['imports']:reach |= self.reach_memo[q]
                payload={'module':d,'source':n['source'],'source_sha256':self.sources[d],'configuration':self.config,'packageConfiguration':{} if n['root']==REPO else self.package_configs[n['root']],'packageOptions':self.package_options(d),'compiler':COMPILER,'imports':deps}
            self.visiting.remove(d);self.reach_memo[d]=reach;self.cert_memo[d]=sha(canonical(payload));return self.cert_memo[d]
        return {'schema':'recursive-source-dag-sha256-v1','module':m,'sha256':digest(m),'source_modules':self.reach_memo[m].bit_count()}
    def snapshot(self,m):
        n=self.nodes[m];r={n['source']:self.sources[m],**self.config}
        for d in n['imports']:
            if d in self.nodes:r[self.nodes[d]['source']]=self.sources[d];r.update(self.artifacts[d])
        return r
    def memory(self,m):
        if m in self.owned or m in self.e['historical_m10000'] or m in ['JainFirst.Floer.BoundaryScaleLowerPatchClassExcision','JainFirst.Floer.Cards.TorusAlgebraBaseChange','JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives','JainFirst.Floer.V4.PairExistence.StationaryStripTrace']:return 10000
        return 6144 if m=='JainFirst.DiscRotatingFredholm' else 4096
    def command(self,m,strict,memory):
        n=self.nodes[m]
        return [LEAN,'-j1','-M'+str(memory)]+self.package_options(m)+(['-DwarningAsError=true'] if strict else [])+['-o',n['output'],'-i',n['output'][:-6]+'.ilean',n['source']]
    def retry_memory(self,m,q):
        if 'memoryRetry' not in q:return self.memory(m)
        e=q['memoryRetry'];check(m not in self.owned and self.memory(m) in (4096,6144),'Ineligible memory retry')
        check(e['schema']=='gexahedron.lean-memory-retry/v1' and e['retry_number']==1 and type(e['retry_number']) is int and e['retry_memory_mib']==10000,'Retry envelope schema')
        check(len(e['failed_receipt_b64'])<=4*((4*1024*1024+2)//3) and len(e['failed_log_b64'])<=4*((4096+2)//3),'Embedded retry bounds')
        raw=base64.b64decode(e['failed_receipt_b64'],validate=True);log=base64.b64decode(e['failed_log_b64'],validate=True);first=unique_json(raw)
        check(len(raw)<=4*1024*1024 and len(log)<=4096 and sha(raw)==e['failed_receipt_sha256'] and sha(log)==e['failed_log_sha256'],'Embedded retry bytes')
        check(first['module']==m and 'memoryRetry' not in first and 'verificationKind' not in first and type(first['exit_code']) is int and first['exit_code']!=0 and first['stable'] is True,'Retry failed invocation type')
        check(log.strip()==MEMORY_LOG and first['log_sha256']==sha(log),'Retry exact memory diagnostic')
        check(first['command']==self.command(m,False,self.memory(m)) and first['warningAsError'] is False,'Retry baseline recipe')
        check(first['compilerDistribution']==COMPILER_DIST and first['cwd']==REPO and first['packageOptions']==[] and first['packageConfiguration']=={},'Retry baseline configuration')
        check(first['source_and_imports_before']==first['source_and_imports_after']==q['source_and_imports_before']==q['source_and_imports_after'],'Retry input identity')
        check(e['baseline_memory_mib']==self.memory(m) and e['failed_ci']==first['ciExecution'] and e['retry_ci']==q['ciExecution'],'Retry identities')
        stem=m+'.'+sha(raw);expected={'receipt':{'path':BASE+'/build/receipts/history/'+stem+'.json','sha256':sha(raw)},'log':{'path':BASE+'/build/receipts/history/'+stem+'.log','sha256':sha(log)}}
        check(e['history']==expected,'Retry history names')
        check(self.read('receipts/history/'+stem+'.json')==raw and self.read('receipts/history/'+stem+'.log')==log,'Retry raw preserved history')
        for k in ('cwd','warningAsError','packageOptions','packageConfiguration','compilerDistribution','environment_sha256'):check(q[k]==first[k],'Retry changed '+k)
        check(isinstance(q['environment_sha256'],str) and re.fullmatch(r'[0-9a-f]{64}',q['environment_sha256']),'Retry environment digest')
        a,b=times(first);c,d=times(q);ad=e['admission']
        check(type(ad['other_workers']) is int and ad['other_workers']==0 and type(ad['available_memory_mib']) is int and ad['available_memory_mib']>=12048 and b<=ad['unix_time']<=c,'Retry isolated admission')
        check(all(first['ciExecution'][k]==q['ciExecution'][k] for k in ('GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','CONSERVATION_CI_WORKFLOW_SHA')),'Retry producer changed')
        check(('sourceReplay'in first)==('sourceReplay'in q),'Retry replay lost/invented')
        if 'sourceReplay'in first:
            x,y=first['sourceReplay'],q['sourceReplay'];check(all(x[k]==y[k] for k in ('kind','strictInvocation','before','after')) and x['strictInvocation'] is False and x['started_unix_time']==a and b<=x['finished_unix_time']<=ad['unix_time'] and y['started_unix_time']==c and d<=y['finished_unix_time'],'Retry replay changed')
        return 10000
    def receipt(self,m,owned=False):
        q=self.j('receipts/'+m+'.json');n=self.nodes[m]
        check(q['module']==m and 'verificationKind' not in q,'Indirect/wrong receipt '+m)
        check(q['stable'] is True and q['source_and_imports_before']==q['source_and_imports_after']==self.snapshot(m),'Independent direct input snapshot '+m)
        check(q['compilerDistribution']==COMPILER_DIST and q['cwd']==REPO and q['packageOptions']==[] and q['packageConfiguration']=={},'Receipt compiler/configuration '+m)
        check(type(q['warningAsError']) is bool and (not owned or q['warningAsError'] is True),'Strictness '+m)
        check(q['command']==self.command(m,q['warningAsError'],self.retry_memory(m,q)),'Exact compiler recipe '+m)
        check(q['artifacts']==self.artifacts[m] and q['all_six_artifacts']==(len(self.artifacts[m])==6),'Six actual outputs '+m)
        check(q['log_sha256']==sha(self.read('logs/'+m+'.log')),'Raw compiler log '+m)
        if m in self.affected:
            replay=q['sourceReplay'];c=self.certificate(m)
            check(replay['kind']=='fresh-compiler' and type(replay['strictInvocation']) is bool and replay['strictInvocation']==q['warningAsError'],'Fresh source replay '+m)
            check(replay['before']==replay['after']==c,'Independent recursive source certificate '+m)
            check(type(replay['started_unix_time']) in (int,float) and type(replay['finished_unix_time']) in (int,float) and 0<replay['started_unix_time']<=replay['finished_unix_time'],'Replay times '+m)
        if owned:
            check('memoryRetry' not in q,'Owned retry forbidden')
            a,b=times(q);ci=q['ciExecution'];s=self.status['targets'][m]
            check(ci['GITHUB_RUN_ID']==str(self.e['run']) and ci['GITHUB_RUN_ATTEMPT']==str(self.e['attempt']) and ci['GITHUB_SHA']==self.e['executed'],'Owned current-run identity '+m)
            check(self.status['started_unix']<=s['started_unix']<=a<=b<=s['finished_unix']<=self.status['finished_unix'],'Owned freshness interval '+m)
            check(q['sourceReplay']['started_unix_time']==a and b<=q['sourceReplay']['finished_unix_time']<=s['finished_unix'],'Owned replay interval '+m)
            check(s['receipt_sha256']==sha(self.read('receipts/'+m+'.json')),'Status receipt hash '+m)
            good=q['exit_code']==0 and len(self.artifacts[m])==6
            check((s['status']=='passed')==good,'Status/compiler result '+m)
            self.report['owned'][m]={'strict_fresh_pass':good,'exit_code':q['exit_code'],'receipt_sha256':s['receipt_sha256'],'log_sha256':q['log_sha256'],'source_sha256':self.sources[m],'source_certificate':q['sourceReplay']['after'],'artifacts':self.artifacts[m],'ciExecution':ci}
        else:check(q['exit_code']==0 and len(self.artifacts[m])==6,'Prerequisite success '+m)
        return q
    def policy(self):
        p=self.j('transitive-source-replay-policy.json');check(p['schema']=='forced-transitive-source-replay-v1' and p['baseline_immutable_source']=='1cabafaff1e8a0c9833e419511dd08a774218a27','Replay policy')
        check(set(self.owned)<=set(p['seeds']),'Owned roots missing replay seeds')
        check(p==self.frozen['policy'],'Replay policy differs from source-bound baseline')
        seeds=set(p['seeds']);memo={};visiting=set()
        def affected(m):
            if m not in self.nodes:return False
            if m in memo:return memo[m]
            check(m not in visiting,'Affected closure cycle');visiting.add(m)
            v=m in seeds or any(affected(d) for d in self.nodes[m]['imports']);visiting.remove(m);memo[m]=v;return v
        self.affected={m for m in self.nodes if affected(m)}
        check(self.affected-set(self.owned)==set(self.frozen['inherited_replay']) and len(self.affected)==36,'Full forced replay closure')
    def prerequisites(self):
        invraw=self.read('original-checkpoint/inventory.json');check(sha(invraw)=='1d992e0aa61e767851dd9cdeb3d726d24532e57e84f7a9925f7d8f5594c69a8b','Original inventory pin')
        inv=unique_json(invraw);check(inv['producer_marker']==self.spec['restore_marker'] and inv['repository']=='gexahedron/unit-vector-flows-lean' and len(inv['files'])==25759 and len(inv['accepted_modules'])==3104,'Original producer identity/count')
        check(inv['export']['workflow_commit']=='c4702f7fc1b8ef227bb2c37e351911a81370afbf' and inv['export']['head_sha']=='097a8bb60d9a9bbac5539fe3250fb289a2119e9b','Original export identity')
        original=self.frozen['original_live']; original_run=original['run']; producer=self.j('original-checkpoint/provider-run.json')
        provider=self.j('original-checkpoint/provider.json'); checkpoint=self.spec['checkpoint']; op=self.spec['original_provider']
        for r in (original_run,producer):
            check(r['id']==47873926158 and r['run_attempt']==1 and r['head_sha']==op['provider_head_sha'] and r['head_branch']==op['head_branch'] and r['event']=='pull_request' and r['status']=='completed' and r['conclusion']=='success' and r['path']==op['workflow_path'],'Original successful producer binding')
            check(r['repository']['id']==1477884363 and r['repository']['full_name']==op['repository'],'Original producer repository')
        liveproviders=[a for a in original['artifacts']['artifacts'] if a['id']==16085657920];check(len(liveproviders)==1,'Original live checkpoint missing')
        for p in (provider,liveproviders[0]):
            check(p['id']==16085657920 and p['name']==op['artifact_name'] and p['size_in_bytes']==993499706 and p['digest']=='sha256:319a4851e984a3795410b8b7d4391a6246981cd44c8ab7486b3b190842a2b4c0' and p['expired'] is False,'Original provider archive pin')
            check(p['workflow_run']['id']==47873926158 and p['workflow_run']['head_sha']==op['provider_head_sha'] and p['workflow_run']['repository_id']==1477884363 and p['workflow_run']['head_repository_id']==1477884363,'Original checkpoint producer run')
        archive=self.j('original-checkpoint/archive.json');adoption=self.j('checkpoint-adoption.json')
        check(archive['archive_bytes']==964438241 and archive['archive_sha256']==checkpoint['tar_sha256'] and archive['inventory_sha256']==checkpoint['inventory_sha256'] and archive['files']==25759 and archive['modules']==3104 and archive['uncompressed_bytes']==2997336562 and archive['producer_marker']==self.spec['restore_marker'],'Original inner archive identity')
        check(adoption['archive_sha256']==checkpoint['archive_sha256'] and adoption['tar_sha256']==checkpoint['tar_sha256'] and adoption['inventory_sha256']==adoption['appended_inventory_sha256']==checkpoint['inventory_sha256'] and adoption['files_verified']==25759 and adoption['total_regular_members']==25760 and adoption['uncompressed_bytes']==2997336562,'Original checkpoint transport report binding')
        check(self.j('ci-cache-pin.json')==self.spec['restore_marker'],'Original cache marker')
        for label in ('before','after'):
            check(self.read('focused-prerequisites-'+label+'.json')==self.read('focused-prerequisites-before.json'),'Prerequisite report changed')
        b=self.j('focused-prerequisites-before.json');self.prereq_report=b
        check(b['schema']=='relative-readout-focused-prerequisites/v1' and b['compiler_sha256']==COMPILER and b['proof_source_commit']==self.e['proof'],'Prerequisite report identity')
        check(set(b['project_evidence'])==self.prereqs and b['project_count']==2226,'Project evidence membership')
        ext=self.j('ci-bootstrap/external-artifacts.json');external=set(self.nodes)-self.project
        check(set(ext)==set(b['external_evidence'])==external and len(external)==b['external_count']==8290,'External evidence membership')
        prov=self.j('ci-bootstrap/provenance.json')
        check(prov['status']=='ready' and prov['all_six_external_parts'] is True and prov['external_proof_build_fallback'] is False and prov['sources_and_configurations_unchanged'] is True,'External bootstrap scope')
        check(prov['external_artifact_inventory_sha256']==sha(self.read('ci-bootstrap/external-artifacts.json')) and prov['external_module_count']==8290 and prov['artifact_part_count']==8290*6,'External bootstrap artifact binding')
        check(prov['builder_sha256']==self.e['controls']['lean_build.py'] and prov['helper_sha256']==self.e['controls']['bootstrap_external.py'] and prov['compiler']['lean_sha256']==COMPILER and prov['root_configs']==self.e['configuration'] and prov['repository']['head']==self.e['proof'],'Bootstrap source/compiler/config binding')
        # Planner writes DFS insertion order; the focused driver later writes
        # the same graph with sorted keys. Reconstruct the original serialization
        # from independently frozen nodes/target order, not a producer hash claim.
        plan={}
        def plan_visit(m):
            if m not in self.nodes or m in plan:return
            n=self.nodes[m];plan[m]={k:n[k] for k in ('source','output','root','imports')}
            for d in n['imports']:plan_visit(d)
        for m in self.owned:plan_visit(m)
        plan_sha=sha((json.dumps(plan,indent=2)+'\n').encode())
        check(prov['closure_count']==len(self.nodes) and prov['closure_sha256']==plan_sha and prov['lake_config_sha256']==sha(self.read('ci-bootstrap/lake-config.toml')) and prov['target_inventory_sha256']==self.e['controls']['targets.txt'],'Bootstrap graph/tooling binding')
        for command in prov['commands']:
            check(command['exit_code']==0 and command['log_sha256']==sha(self.read('ci-bootstrap/'+command['log'])),'Bootstrap raw command evidence '+command['name'])
        check(prov['ci']['GITHUB_RUN_ID']==str(self.e['run']) and prov['ci']['GITHUB_RUN_ATTEMPT']==str(self.e['attempt']) and prov['ci']['GITHUB_SHA']==self.e['executed'] and prov['ci']['GITHUB_WORKFLOW_SHA']==self.e['executed'],'Bootstrap execution binding')
        check({p:q['revision'] for p,q in prov['packages'].items()}==self.e['package_revisions'] and all(q['head']==q['revision'] for q in prov['packages'].values()),'Pinned package revision identity')
        before=self.j('ci-bootstrap/source-config-before.json');after=self.j('ci-bootstrap/source-config-after.json');check(before==after,'Bootstrap source/config changed')
        for m,n in self.nodes.items():check(before[n['source']]==self.sources[m],'Bootstrap source inventory '+m)
        for path,h in self.config.items():check(before[path]==h,'Bootstrap root configuration '+path)
        for root,configs in self.package_configs.items():
            for path,h in configs.items():check(before[path]==h,'Pinned package configuration '+path)
        for m in external:
            n=self.nodes[m];row=ext[m];check(row['source_sha256']==self.sources[m] and set(row['artifacts'])==set(SUFFIXES),'External source/parts '+m)
            parts={}
            for s,path in zip(SUFFIXES,part_paths(n)):
                v=row['artifacts'][s];check(v['path']==path and type(v['bytes']) is int and v['bytes']>0 and re.fullmatch('[0-9a-f]{64}',v['sha256']),'External canonical output '+m);parts[path]=v['sha256']
            self.artifacts[m]=parts;check(b['external_evidence'][m]=={'source_sha256':self.sources[m],'artifacts':parts},'External report row '+m)
        projection={}
        for m in self.prereqs:
            n=self.nodes[m];paths=['build/receipts/'+m+'.json','build/logs/'+m+'.log']+[p[len(BASE)+1:] for p in part_paths(n)]
            wanted={p:inv['files'][p] for p in paths};check(b['project_evidence'][m]=={'source_sha256':self.sources[m],'files':wanted},'Original eight-file row '+m)
            for p in paths[:2]:
                raw=self.read(p[len('build/'):]);check(wanted[p]=={'bytes':len(raw),'sha256':sha(raw)},'Original raw receipt/log '+m)
            self.artifacts[m]={p:inv['files'][p[len(BASE)+1:]]['sha256'] for p in part_paths(n)}
            projection[m]={'source_sha256':self.sources[m],'receipt_sha256':wanted[paths[0]]['sha256']}
            check(not(set(n['imports'])&set(self.owned)),'Prerequisite depends on owned root '+m)
        check(projection==self.frozen['projection'] and sha(canonical(projection))=='9b4f8b8bea2e4584cd744185fe1ffd6d54afae681101aaa15a3ee44f416ad790'==b['project_source_receipt_sha256'],'Complete prerequisite source/raw-receipt projection')
        for m in self.owned:
            self.artifacts[m]={p:sha(self.read('target-artifacts/'+p.split('/lib/lean/',1)[1])) for p in part_paths(self.nodes[m]) if 'target-artifacts/'+p.split('/lib/lean/',1)[1] in self.man['files']}
        for m in sorted(self.prereqs):self.receipt(m)
        self.report['prerequisites']={'project':2226,'external':8290,'recomputed_inherited_certificates':len(self.affected)-5,'raw_before_sha256':sha(self.read('focused-prerequisites-before.json')),'raw_after_sha256':sha(self.read('focused-prerequisites-after.json')),'canonical_sha256':sha(canonical(b)),'source_receipt_projection_sha256':sha(canonical(projection))}
        self.note('All 2,226 raw prerequisite receipts, exact recipes, retry histories, direct snapshots, six-output inventories and 31 recursive certificates independently verified')
    def owned_checks(self):
        self.status=self.j('focused-status.json');s=self.status
        check(s['source_commit']==self.e['proof'] and s['run_id']==str(self.e['run']) and s['run_attempt']==str(self.e['attempt']) and s['workflow_commit']==s['workflow_sha']==self.e['executed'],'Focused status identity')
        check(s['prerequisites_verified_sha256']==sha(canonical(self.prereq_report)),'Prerequisite status digest')
        order=s['compile_order'];check(len(order)==5 and set(order)==set(self.owned) and set(s['targets'])==set(self.owned),'Owned queue inventory')
        done=set();last=0
        console=self.read('ci-console.log').decode()
        starts=re.findall(r'^FOCUSED_STRICT_START (\S+)$',console,re.M);passes=re.findall(r'^FOCUSED_STRICT_PASS (\S+)$',console,re.M)
        for m in order:
            check((set(self.nodes[m]['imports'])&set(self.owned))<=done,'Non-topological owned queue')
            state=s['targets'][m]['status']
            if state=='blocked':continue
            q=self.receipt(m,True);a,b=times(q);check(last<=a,'Overlapping owned compiler invocations');last=b
            if state=='passed':done.add(m)
        check(starts==[m for m in order if s['targets'][m]['status']!='blocked'] and passes==[m for m in order if s['targets'][m]['status']=='passed'],'Raw console compile order')
        for p in self.man['files']:
            if p.startswith('receipts/') and p.endswith('.json'):
                q=self.j(p);ci=q.get('ciExecution',{})
                if ci.get('GITHUB_RUN_ID')==str(self.e['run']) and q.get('module','').startswith('JainFirst'):check(q['module'] in self.owned,'Non-owned project compiler fallback')
        check(self.man['candidate_complete']==('focused-acceptance-candidate.json'in self.man['files'])==s['candidate_complete'],'Candidate existence flags')
        bounded=self.j('bounded-summary.json')
        check(bounded['schema']=='relative-readout-focused-summary/v1' and bounded['independent_review_required'] is True and bounded['candidate_complete']==self.man['candidate_complete'] and bounded['proof_source_commit']==self.e['proof'] and bounded['run_id']==str(self.e['run']) and bounded['run_attempt']==str(self.e['attempt']) and set(bounded['targets'])==set(self.owned),'Bounded collector identity')
        for m in self.report['owned']:
            row=bounded['targets'][m];q=self.j('receipts/'+m+'.json')
            check(row=={'current_attempt':True,'current_run':True,'exit_code':q['exit_code'],'parts_exported':[x for x,p in zip(SUFFIXES,part_paths(self.nodes[m])) if p in self.artifacts[m]],'receipt_present':True,'receipt_sha256':sha(self.read('receipts/'+m+'.json')),'stable':q['stable'],'strict':q['warningAsError']},'Bounded collector raw evidence '+m)
        self.report['verified_fresh_implementation_passes']=[m for m in self.owned[:-1] if self.report['owned'].get(m,{}).get('strict_fresh_pass')]
        self.note('Every reached owned invocation checked for exact strict recipe, current-run freshness, raw log, actual output bytes and independent recursive source certificate; no non-owned fallback')
        if not self.man['candidate_complete']:
            self.report['diagnostic_only']=True;self.report['reason']='No completed actual-origin audit/candidate; successful implementation progress is preserved with original provenance.';return
        check(done==set(self.owned) and self.report['provider']['conclusion']=='success','Incomplete/failed producer cannot be accepted')
        c=self.j('focused-acceptance-candidate.json')
        check(c['schema']=='relative-readout-focused-candidate/v1' and c['status']=='strict-checks-complete-independent-review-required','Candidate schema/status')
        for k,v in {'proof_source_commit':self.e['proof'],'run_id':str(self.e['run']),'run_attempt':str(self.e['attempt']),'workflow_commit':self.e['executed'],'workflow_sha':self.e['executed'],'compiler_sha256':COMPILER,'targets':self.owned,'owned_source_sha256':self.e['owned_sources'],'original_provider':self.spec['original_provider'],'original_checkpoint':self.spec['checkpoint'],'prerequisite_report_sha256':sha(self.read('focused-prerequisites-before.json'))}.items():check(c[k]==v,'Candidate '+k)
        check(c['target_receipts']=={m:sha(self.read('receipts/'+m+'.json')) for m in self.owned},'Candidate receipt map')
        replay=c['source_replay_validation'];check(replay['schema']=='recursive-source-dag-sha256-v1' and replay['policy_sha256']==sha(self.read('transitive-source-replay-policy.json')) and replay['affected_count']==36,'Collector replay policy')
        rows=replay['validated'];check(len(rows)==36 and {x['module'] for x in rows}==self.affected,'Collector replay inventory')
        for x in rows:
            m=x['module'];check(x=={'module':m,'receipt':BASE+'/build/receipts/'+m+'.json','receipt_sha256':sha(self.read('receipts/'+m+'.json')),'certificate':self.certificate(m)},'Collector independent certificate '+m)
        pure=Path(self.args.expectation).parent/self.e['pure_audit_parser'];check(sha(pure.read_bytes())==self.e['controls']['audit_evidence.py'],'Pure audit parser local pin')
        spec=importlib.util.spec_from_file_location('reviewed_pure_audit_parser',pure);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
        summaries=[]
        for spec in self.spec['audits']:
            m=spec['audit_module'];r=mod.validate_log(self.read('logs/'+m+'.log').decode(),spec);r['audit_module']=m;summaries.append(r)
        check(summaries==self.j('audit-summary.json')==c['actual_origin_audit'] and c['audit_summary_sha256']==sha(self.read('audit-summary.json')),'Independent exhaustive actual-origin audit')
        self.report.update(acceptance=True,diagnostic_only=False,audits=summaries,scope='Scoped five-root contribution evidence only; mathematical action remains Open.')
    def run(self):
        self.archive();self.provider();self.controls_and_sources();self.graph();self.policy();self.prerequisites();self.owned_checks();return self.report

def main():
    p=argparse.ArgumentParser();p.add_argument('--artifact',required=True);p.add_argument('--expectation',required=True);p.add_argument('--output',required=True);a=p.parse_args()
    r=None
    try:
        r=Review(a);report=r.run();code=0
    except Exception as e:
        report=r.report if r else {'acceptance':False};report.update(acceptance=False,verification_error=str(e),traceback=traceback.format_exc());code=1
    Path(a.output).write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps({k:v for k,v in report.items() if k in ('acceptance','verification_error','verified_fresh_implementation_passes','prerequisites','reason')},indent=2));return code
if __name__=='__main__':sys.exit(main())
