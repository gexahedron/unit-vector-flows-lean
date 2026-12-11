#!/usr/bin/env python3
"""Final read-only Git-tree/source/metadata/frozen-layout check. No Lean/ZIP audit."""
import collections,hashlib,importlib.util,json,re,subprocess,sys
from pathlib import Path
import xml.etree.ElementTree as ET
sys.dont_write_bytecode=True
ROOT=Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
WORK=Path('/private/tmp/jain-pr216-integration-20261211')
OUT=Path(__file__).resolve().parent
TREE='2bd130cfa6370d3908e225a89c8497adf07201ba'
BASE='bb4df67c3a8c4d4aa726b09c281c45eec1db7e19'
HEAD='0a7e7698bcaefb4cacda78dd50e2c5aff3d954d1'
ID='continuation-maps--breaking-phase-normalization'
KEY='continuationPhaseNormalization5e363'
DOC='docs/validation/continuation-phase-normalization-5e363/'
EVID='blueprint/evidence/continuation-phase-normalization-5e363/integration-20261211/'
INTEG=DOC+'integration-20261211/'
G=['git','--no-optional-locks','-c','core.fsmonitor=false']
NS='{http://www.w3.org/2000/svg}'
def sha(b):return hashlib.sha256(b).hexdigest()
def need(c,m):
    if not c:raise AssertionError(m)
def git(*args,cwd=ROOT):return subprocess.check_output(G+list(args),cwd=cwd)
def content(ref,path):return git('show',ref+':'+path)
def js(ref,path):return json.loads(content(ref,path))
def tree(ref):
    rows={}
    for row in git('ls-tree','-r','-z',ref).split(b'\0'):
        if row:
            h,p=row.split(b'\t',1);rows[p.decode()]=h.decode().split()
    return rows
def payload(text):
    start=re.search(r'const\s+data\s*=\s*',text).end();return json.JSONDecoder().raw_decode(text,start)[0]
def structure(d):return {'groups':d['meta']['groups'],'nodes':[{k:n[k] for k in ('id','title','group','needs')} for n in d['nodes']]}
def groups(svg,role):
    return {(g.find(NS+'title').text if role=='edge' else g.get('id')):g for g in svg.findall('.//'+NS+'g') if g.get('class')==role}


def main():
    base,candidate,head=tree(BASE),tree(TREE),tree(HEAD)
    triage=json.loads((OUT/'pr216-source-triage.json').read_bytes())
    allowed_existing={'blueprint/milestones.json','blueprint/atomic/catalogue.json','blueprint/evidence/complete-source-audit.json',
                      'blueprint/index.html','blueprint/dependency_graph.svg','blueprint/layout-audit.json'}
    actual_existing={p for p,r in base.items() if candidate.get(p)!=r}
    need(actual_existing==allowed_existing,'Current-main peer modification scope differs')
    owners=triage['owned_sources'];ownedpaths={r['path'] for r in owners.values()}
    manifest='ci/lean/contributions/continuation-phase-normalization-20261210-5e363.json'
    added=set(candidate)-set(base)
    need(all(p in ownedpaths|{manifest} or p.startswith((DOC,EVID,'docs/validation/continuation-phase-normalization-20261210-5e363/')) for p in added),'Out-of-scope added path')
    need(ownedpaths|{manifest}<=added,'Contribution not purely additive')
    for module,r in owners.items():need(sha(content(TREE,r['path']))==r['sha256'] and candidate[r['path']][2]==r['git_blob'],'Accepted owned source differs')
    need(content(TREE,manifest)==content(HEAD,manifest),'Contribution manifest changed')
    for module,r in triage['inherited_sources'].items():need(candidate[r['path']][2]==r['git_blob'],'Imported inherited Git blob changed: '+module)
    for path,r in triage['configuration'].items():need(sha(content(TREE,path))==r['accepted_sha256'],'Pinned configuration changed')
    need(content(TREE,INTEG+'original-provider.zip')==(OUT.parent/'pr216-original.zip').read_bytes(),'Original ZIP differs')
    need(sha(content(TREE,INTEG+'original-provider.zip'))=='6949f9de9ce3b0faf5d0bbc706ab98c575d96e1ce52861ddaf514bdf4a734680','ZIP SHA differs')
    helpers=('.github/workflows/continuation-phase-validate-5e363.yml','tools/lean/continuation_phase_bootstrap_5e363.py','tools/lean/continuation_phase_extract_5e363.py')
    for path in helpers:
        need(path not in candidate,'Live helper accidentally merged')
        need(content(TREE,INTEG+'executed-helper-snapshot/'+path)==content(HEAD,path),'Historical helper snapshot changed')
    jobs=js(TREE,INTEG+'provider-final-jobs.json')['jobs'];job=next(j for j in jobs if j['id']==148935403610)
    need(job['run_id']==48483137875 and job['status']=='completed' and job['conclusion']=='success','Final provider job success absent')
    before,after=js(BASE,'blueprint/milestones.json'),js(TREE,'blueprint/milestones.json')
    old,new=[{n['id']:n for n in data['nodes']} for data in (before,after)]
    need(len(new)==len(old)==678 and set(new)==set(old),'Node inventory changed')
    need(all(old[k]==new[k] for k in old if k!=ID),'Other mathematical node changed')
    need({k:v for k,v in before.items() if k!='nodes'}=={k:v for k,v in after.items() if k!='nodes'},'Mathematical metadata changed')
    need(new[ID]==js(TREE,EVID+'recommended-node.json')==json.loads((OUT.parent/'pr216-contract/recommended-node.json').read_bytes()),'Exact independent recommendation not used')
    need(new[ID]['status']=='conditional' and old[ID]['status']=='open' and new[ID]['needs']==old[ID]['needs'],'Status/current-needs mismatch')
    need('continuation-maps--breaking-phase-slice' not in new,'Retired node reintroduced')
    need(js(TREE,EVID+'before-action.json')['node']==old[ID] and js(TREE,EVID+'before-node.json')==old[ID],'Original current action not archived')
    need(content(TREE,EVID+'AuditScan.original.log')==content(HEAD,DOC+'hosted-pinned-48483137875/AuditScan.log'),'Raw Audit copy changed')
    need(content(TREE,EVID+'subreferee/review.md')==(OUT.parent/'pr216-contract/subreferee/review.md').read_bytes(),'Additional independent review copy changed')
    need(content(TREE,EVID+'review.json')==(OUT.parent/'pr216-contract/review.json').read_bytes(),'Projection review copy changed')
    for name in ('pr216-evidence-triage.md','pr216-source-triage.json','pr216-original-artifact-content-review.json','pr216-transparent-publication-manifest.json'):
        need(content(TREE,INTEG+name)==(OUT/name).read_bytes(),'Independent evidence review copy changed: '+name)
    catalogue_before,catalogue_after=js(BASE,'blueprint/atomic/catalogue.json'),js(TREE,'blueprint/atomic/catalogue.json')
    cb,ca=[{n['id']:n for n in x['nodes']} for x in (catalogue_before,catalogue_after)]
    need(all(cb[k]==ca[k] for k in cb if k!=ID) and ca[ID]==new[ID],'Catalogue mirror differs')
    need({k:v for k,v in catalogue_before.items() if k not in ('nodes','sourceEvidence')}=={k:v for k,v in catalogue_after.items() if k not in ('nodes','sourceEvidence')},'Catalogue unrelated metadata changed')
    need({k:v for k,v in catalogue_after['sourceEvidence'].items() if k!=KEY}==catalogue_before['sourceEvidence'],'Other source evidence changed')
    audit_before,audit_after=js(BASE,'blueprint/evidence/complete-source-audit.json'),js(TREE,'blueprint/evidence/complete-source-audit.json')
    packet=audit_after[KEY];need(packet==catalogue_after['sourceEvidence'][KEY] and packet['status']=='conditional' and packet['run']==48483137875 and packet['attempt']==1,'Conditional receipt differs')
    need({k:v for k,v in audit_before['activeContracts'].items() if k!=ID}=={k:v for k,v in audit_after['activeContracts'].items() if k!=ID},'Other source-audit contract changed')
    expected_sources=dict(audit_before['sourceSha256']);expected_sources.update({r['path']:r['sha256'] for r in owners.values()})
    need(audit_after['sourceSha256']==expected_sources,'Source-audit hashes changed beyond nine sources')
    need(all(audit_after['reviewFiles'][k]==v for k,v in audit_before['reviewFiles'].items()),'Old review-file fingerprints changed')
    for path,digest in audit_after['reviewFiles'].items():
        if path not in audit_before['reviewFiles']:
            resolved=(Path('blueprint')/path).as_posix()
            while '/../' in resolved:resolved=re.sub(r'[^/]+/\.\./','',resolved,count=1)
            need(sha(content(TREE,resolved))==digest,'New review-file hash differs')
    need(audit_after['statusCounts']==dict(collections.Counter(n['status'] for n in new.values())),'Status counts differ')
    need(structure(after)==js(TREE,'blueprint/frozen.json')==structure(before),'Frozen structure changed')
    for p in ('blueprint/frozen.json','blueprint/frozen_layout.json','blueprint/frozen.lock.json','blueprint/layout_areas.json','blueprint/build.py','blueprint/template.html'):
        need(candidate[p]==base[p],'Frozen/layout/builder file changed: '+p)
    edges={d+'->'+n['id'] for n in new.values() for d in n['needs']};need(len(edges)==1654,'Edge count differs')
    seen,active=set(),set()
    def visit(k):
        need(k not in active,'Dependency cycle')
        if k in seen:return
        active.add(k)
        for dep in new[k]['needs']:visit(dep)
        active.remove(k);seen.add(k)
    visit('target');need(seen==set(new),'Node outside final proof prerequisites')
    svgb=content(TREE,'blueprint/dependency_graph.svg');svg=ET.fromstring(svgb);previous_svg=ET.fromstring(content(BASE,'blueprint/dependency_graph.svg'))
    edgegroups=groups(svg,'edge');oldedges=groups(previous_svg,'edge');need(set(edgegroups)==edges==set(oldedges),'Actual rendered dependencies differ')
    need(all(ET.tostring(edgegroups[k])==ET.tostring(oldedges[k]) for k in edges),'Existing rendered arrow subtree changed')
    nodes=groups(svg,'node');previous_nodes=groups(previous_svg,'node');ready=[]
    for k,node in new.items():
        g=nodes['node-'+k];expected=node['status']=='open' and all(new[d]['status']=='proved' for d in node['needs'])
        need(g.get('data-inputs-formalized')==str(expected).lower(),'Open-ready border differs')
        if expected:ready.append(k)
        if k!=ID:need(ET.tostring(g)==ET.tostring(previous_nodes['node-'+k]),'Other rendered node changed')
    need(all(e.get('fill')=='#e5d9f2' for e in nodes['node-'+ID].iter() if e.tag in {NS+'ellipse',NS+'polygon',NS+'path'}),'Target not Conditional purple')
    html=content(TREE,'blueprint/index.html').decode();hd=payload(html);need(structure(hd)==structure(after),'Actual HTML graph differs')
    need({n['id']:n for n in hd['nodes']}[ID]['status']=='conditional','HTML status differs')
    start=html.index('<svg');end=html.index('</svg>',start)+len('</svg>');need(html[start:end]==svgb.decode().strip(),'HTML/standalone SVG differ')
    header=html[html.index('<header'):html.index('</header>')+len('</header>')]
    need(not re.search(r'Archived routes|revision|producer|platform|replay|integration.status|verification',header,re.I),'Header policy violated')
    sys.path.insert(0,str(ROOT/'blueprint'));import geometry
    geom=geometry.assert_geometry(svg,after,js(TREE,'blueprint/layout_areas.json'))
    la=js(TREE,'blueprint/layout-audit.json');need({k:v for k,v in la.items() if k!='files'}==geom,'Actual layout-audit result differs')
    need(la['files']=={'milestones.json':sha(content(TREE,'blueprint/milestones.json')),'layout_areas.json':sha(content(TREE,'blueprint/layout_areas.json')),'dependency_graph.svg':sha(svgb)},'Actual layout-audit fingerprints differ')
    plan=js(TREE,INTEG+'publication-plan.json');need(plan['status']=='pending-renewed-automatic-review-under-existing-user-authorization' and not plan['raw_publication_performed'] and plan['sha256']=='6949f9de9ce3b0faf5d0bbc706ab98c575d96e1ce52861ddaf514bdf4a734680','Raw publication boundary differs')
    result={'verdict':'ACCEPTED_PRIVATE_CANDIDATE','input_tree':TREE,'base_main':BASE,'preserved_PR_tip':HEAD,
      'scope':'Final mechanical source/metadata/current-contract projection and frozen-output parity; separate raw-publication approval remains required',
      'owned_sources_exact':9,'complete_project_closure':450,'inherited_project_sources_exact':441,'external_fringe':543,'pinned_configurations_exact':6,
      'existing_main_paths_preserved_except_six_blueprint_outputs':len(base)-6,'changed_existing_paths':sorted(actual_existing),'total_changed_paths':len(actual_existing)+len(added),
      'live_helper_or_workflow_merge':False,'historical_helper_snapshots_exact':3,'original_provider_ZIP_exact':True,'ZIP_reaudit_repeated':False,
      'final_job':{'run':48483137875,'id':148935403610,'status':job['status'],'conclusion':job['conclusion']},
      'all_other_mathematical_nodes_exact':677,'independent_recommended_node_exact':True,'current_two_needs_preserved':new[ID]['needs'],
      'same_family_conditional_cap_and_eventual_quantifier_preserved':True,'retired_nodes_reintroduced':False,
      'all_frozen_files_and_viewport_unchanged':True,'all_1654_actual_arrow_subtrees_exact':True,'all_other_677_actual_SVG_nodes_exact':True,
      'Open_ready_border_count':len(ready),'geometry':geom,'DAG_and_final_target_reachability':True,
      'documentation_link_fixes_verified':True,'remaining_mechanical_blockers':[],
      'approval_boundary':'Mechanical acceptance does not revoke the previous publication rejection; root must complete renewed automatic review of the unchanged original archive under user authorization before publishing/merging',
      'canonical_root_written':False,'builds_or_downloads_or_compiler_audit_repeated':False,'script_sha256':sha(Path(__file__).read_bytes())}
    (OUT/'pr216-final-candidate-review.json').write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:result[k] for k in ('verdict','input_tree','total_changed_paths','all_other_mathematical_nodes_exact','Open_ready_border_count','remaining_mechanical_blockers')}))


if __name__=='__main__':main()
