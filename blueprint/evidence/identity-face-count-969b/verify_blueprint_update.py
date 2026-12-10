#!/usr/bin/env python3
"""Independent read-only source, scope, archive and frozen-layout candidate review."""
import collections
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
import xml.etree.ElementTree as ET

sys.dont_write_bytecode = True
ROOT = Path('/Users/n.ulyanov/devel/backlog/graph-book/stuff/more_stuff/snarks/jain1')
WORK = Path('/private/tmp/jain-pr262-blueprint-20261210')
OUT = Path(__file__).resolve().parent
ID = 'continuation-homotopies--identity-face-count'
KEY = 'identityFaceCount969b'
PACKET = 'docs/validation/identity-face-count-969b/merge-validation-20261210/'
NEEDS = {'cylindrical-test-curves--all-strip-regularity', 'cylindrical-test-curves--selected-comparison-endpoints',
         'continuation-analysis--parameter-data', 'continuation-analysis--common-weight',
         'capped-weights--continuation-moving-track-labels', 'cylindrical-comparison--autonomous-continuation-weights'}
APPLIED = '--applied' in sys.argv


def sha(b): return hashlib.sha256(b).hexdigest()


def need(condition, message):
    if not condition: raise AssertionError(message)


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m); return m


def read(name, stage): return json.loads((WORK / stage / 'blueprint' / name).read_bytes())


def array_objects(path, key):
    text = path.read_text(); start = re.search(r'"' + key + r'"\s*:\s*\[', text).end()
    decoder, rows = json.JSONDecoder(), {}
    while True:
        while text[start].isspace() or text[start] == ',': start += 1
        if text[start] == ']': break
        obj, end = decoder.raw_decode(text, start)
        need(obj['id'] not in rows, 'Duplicate node id')
        rows[obj['id']] = text[start:end].encode(); start = end
    return rows


def main():
    plan = json.loads((WORK / 'plan.json').read_bytes())
    actual_files = {str(p.relative_to(WORK / 'candidate')) for p in (WORK / 'candidate').rglob('*') if p.is_file()}
    expected_files = {'blueprint/' + p for p in ('milestones.json', 'atomic/catalogue.json', 'atomic/decisions.json',
        'evidence/complete-source-audit.json', 'frozen.json', 'frozen_layout.json', 'frozen.lock.json',
        'evidence/identity-face-count-969b/before-action.json', 'evidence/identity-face-count-969b/migration.json')}
    need(actual_files == expected_files == set(plan['candidateFiles']), 'Candidate path scope differs')
    candidate_hashes = {}
    for path in actual_files:
        p = WORK / 'candidate' / path; need(not p.is_symlink() and p.is_file(), 'Nonregular candidate path')
        candidate_hashes[path] = sha(p.read_bytes())
    regenerated = {'blueprint/index.html', 'blueprint/dependency_graph.svg', 'blueprint/layout-audit.json'}
    changed_existing = (actual_files & set(plan['snapshot'])) | regenerated
    for path, digest in plan['snapshot'].items():
        p = ROOT / path; need(p.is_file() and not p.is_symlink(), 'Nonregular live path: ' + path)
        if not APPLIED or path not in changed_existing:
            need(sha(p.read_bytes()) == digest, 'Live protected snapshot changed: ' + path)
        before = WORK / 'before' / path
        if before.exists(): need(sha(before.read_bytes()) == digest, 'Before snapshot differs: ' + path)
    if APPLIED:
        need({p for p,d in plan['snapshot'].items() if sha((ROOT/p).read_bytes()) != d} == changed_existing, 'Actual changed-path set differs')
        for path,digest in candidate_hashes.items(): need(sha((ROOT/path).read_bytes()) == digest, 'Applied candidate bytes differ: ' + path)
    before, after = read('milestones.json', 'before'), read('milestones.json', 'candidate')
    old, new = [{n['id']: n for n in data['nodes']} for data in (before, after)]
    need(len(old) == len(before['nodes']) == len(new) == len(after['nodes']) == 722 and set(old) == set(new), 'Node inventory changed')
    need({k:v for k,v in before.items() if k != 'nodes'} == {k:v for k,v in after.items() if k != 'nodes'}, 'Milestone metadata changed')
    need(all(old[k] == new[k] for k in old if k != ID), 'Other action record changed')
    need({k:v for k,v in old[ID].items() if k not in ('status','needs','files','evidence')} ==
         {k:v for k,v in new[ID].items() if k not in ('status','needs','files','evidence')}, 'Original target contract changed')
    need(old[ID]['status'] == 'open' and new[ID]['status'] == 'proved' and set(new[ID]['needs']) == NEEDS and len(new[ID]['needs']) == 6, 'Action status/prerequisites differ')
    need(all(new[k]['status'] == 'proved' for k in NEEDS), 'New input not Formalized')
    for path in ('milestones.json','atomic/catalogue.json'):
        b, a = [array_objects(WORK / stage / 'blueprint' / path, 'nodes') for stage in ('before','candidate')]
        need(set(a) == set(b) and all(a[k] == b[k] for k in a if k != ID), 'Other literal JSON node bytes changed: ' + path)
    catalogue_before, catalogue_after = [read('atomic/catalogue.json', s) for s in ('before','candidate')]
    need(next(n for n in catalogue_after['nodes'] if n['id'] == ID) == new[ID], 'Catalogue action differs')
    need({k:v for k,v in catalogue_before.items() if k not in ('nodes','sourceEvidence')} ==
         {k:v for k,v in catalogue_after.items() if k not in ('nodes','sourceEvidence')}, 'Catalogue metadata changed')
    need({k:v for k,v in catalogue_after['sourceEvidence'].items() if k != KEY} == catalogue_before['sourceEvidence'], 'Other source evidence changed')
    packet = catalogue_after['sourceEvidence'][KEY]
    acceptance = json.loads((ROOT / PACKET / 'acceptance.json').read_bytes())
    own = json.loads((OUT.parent / 'batch-run48574458136-final-success-review.json').read_bytes())
    need(acceptance['status'] == 'accepted-source-and-original-contract' and acceptance['action'] == ID and
         acceptance['compiled_source'] == own['source_commit'] == 'd986ec3fb394e3b036dbe4626cebcf8cc6808ec0' and
         acceptance['run'] == 48574458136 and acceptance['successful_round'] == 3 and acceptance['fresh_roots'] == 13, 'Acceptance identity differs')
    success_sources = own['rounds'][-1]
    owned_source_rows = {}
    integration = json.loads((OUT.parent / 'final-integration/final-integration-acceptance.json').read_bytes())
    for module, rec in acceptance['owned_sources'].items():
        expected = integration['owned_sources'][module]; b = (ROOT / rec['path']).read_bytes()
        need(sha(b) == rec['sha256'] == expected['sha256'] and rec['git_blob'] == expected['git_blob'], 'Accepted source hash differs: ' + module)
        owned_source_rows[module] = rec
    need(len(owned_source_rows) == 13 and new[ID]['files'] == old[ID]['files'] + [r['path'] for r in owned_source_rows.values()], 'Action source inventory differs')
    need(packet['acceptanceSha256'] == sha((ROOT / PACKET / 'acceptance.json').read_bytes()) and packet['compilerSourceCommit'] == acceptance['compiled_source'], 'Proof packet acceptance binding differs')
    need({r['path']:r['sourceSha256'] for r in packet['records']} == {r['path']:r['sha256'] for r in owned_source_rows.values()}, 'Proof packet source map differs')
    need(packet['provider'] == {k:acceptance[k] for k in ('run','attempt','job','successful_round','run_url')}, 'Proof packet provider differs')
    # Compiler archives were independently accepted earlier; this bounded UI
    # review checks their published digest references, without repeating them.
    published_hashes = {rec['path']:rec['sha256'] for rec in acceptance['archives']}
    for rel, original in ((acceptance['mechanical_review'], OUT.parent/'final-mechanical-acceptance.md'),
                          ('evidence-referee/final-integration/final-integration-acceptance.md', OUT.parent/'final-integration/final-integration-acceptance.md'),
                          ('contract-referee/actual-original-contract-acceptance-map.json', OUT.parent.parent/'contract/actual-original-contract-acceptance-map.json')):
        need((ROOT / PACKET / rel).read_bytes() == original.read_bytes(), 'Published independent review/map changed: ' + rel)

    decisions_before, decisions_after = [read('atomic/decisions.json', s) for s in ('before','candidate')]
    need({k:v for k,v in decisions_before.items() if k != 'nodes'} == {k:v for k,v in decisions_after.items() if k != 'nodes'}, 'Decision metadata changed')
    need({k:v for k,v in decisions_before['nodes'].items() if k != ID} == {k:v for k,v in decisions_after['nodes'].items() if k != ID}, 'Other relevance decision changed')
    bd, ad = decisions_before['nodes'][ID], decisions_after['nodes'][ID]
    need({k:v for k,v in bd.items() if k != 'reason'} == {k:v for k,v in ad.items() if k != 'reason'} and ad['reason'].startswith(bd['reason']), 'Original target decision changed')
    audit_before, audit_after = [read('evidence/complete-source-audit.json', s) for s in ('before','candidate')]
    need({k:v for k,v in audit_before['activeContracts'].items() if k != ID} == {k:v for k,v in audit_after['activeContracts'].items() if k != ID}, 'Other audit contract changed')
    bc, ac = audit_before['activeContracts'][ID], audit_after['activeContracts'][ID]
    need({k:v for k,v in bc.items() if k not in ('nodeSha256','reviewBasis','sourceChecks')} ==
         {k:v for k,v in ac.items() if k not in ('nodeSha256','reviewBasis','sourceChecks')}, 'Target audit contract changed unexpectedly')
    need(ac['reviewBasis'][:len(bc['reviewBasis'])] == bc['reviewBasis'] and len(ac['reviewBasis']) == len(bc['reviewBasis'])+4, 'Old review basis changed')
    need(ac['sourceChecks'][:len(bc['sourceChecks'])] == bc['sourceChecks'] and len(ac['sourceChecks']) == len(bc['sourceChecks'])+13, 'Old source checks changed')
    need(audit_after[KEY] == packet, 'Audit proof packet differs')
    expected_sources = dict(audit_before['sourceSha256']); expected_sources.update({r['path']:r['sha256'] for r in owned_source_rows.values()})
    need(audit_after['sourceSha256'] == expected_sources, 'Source-audit fingerprint map changed outside accepted contribution')
    for path,digest in expected_sources.items(): need(sha((ROOT/path).read_bytes()) == digest, 'Current source fingerprint differs: ' + path)
    for path,digest in audit_after['reviewFiles'].items():
        if path not in audit_before['reviewFiles']:
            need(sha((ROOT/'blueprint'/path).read_bytes()) == digest, 'Added review file fingerprint differs')
    need(all(audit_after['reviewFiles'][k] == v for k,v in audit_before['reviewFiles'].items()), 'Old review file hash changed')
    need(audit_after['activeEdgeCount'] == sum(len(n['needs']) for n in after['nodes']) == 1816 and
         audit_after['statusCounts'] == dict(collections.Counter(n['status'] for n in after['nodes'])), 'Audit counts differ')
    allowed_audit = {'activeContracts','activeEdgeCount',KEY,'reviewFiles','sourceSha256','statusCounts'}
    need({k:v for k,v in audit_after.items() if k not in allowed_audit} == {k:v for k,v in audit_before.items() if k not in allowed_audit}, 'Unrelated audit metadata changed')
    archive = read('evidence/identity-face-count-969b/before-action.json','candidate')
    need(archive['action'] == old[ID] and archive['sourceAudit'] == bc and archive['relevanceDecision'] == bd, 'Original record/archive differs')

    utility = load('preserved_root_sync_utils', OUT.parent/'root-sync/verify_root_sync.py')
    raw_before = (WORK/'before/blueprint/frozen_layout.json').read_bytes()
    raw_after = (WORK/'candidate/blueprint/frozen_layout.json').read_bytes()
    rb, gb, ob, db = utility.raw_groups(raw_before); ra, ga, oa, da = utility.raw_groups(raw_after)
    need(rb['attributes'] == ra['attributes'] and gb['attributes'] == ga['attributes'] and db == da, 'Viewport/graph/decorations changed')
    common = set(ob)&set(oa)
    need(all(ob[k][1] == oa[k][1] for k in common), 'Literal surviving frozen object changed')
    old_edges = {k[1] for k in ob if k[0] == 'edge'}; new_edges = {k[1] for k in oa if k[0] == 'edge'}
    removed, added = old_edges-new_edges, new_edges-old_edges
    need(removed == {dep+'->'+ID for dep in old[ID]['needs']} and added == {dep+'->'+ID for dep in NEEDS}, 'Arrow scope changed')
    counts = collections.Counter(k[0] for k in common)
    need(counts['node'] == 722 and counts['edge'] == 1810 and counts['proof-panel'] == 34 and counts['proof-area'] == 7, 'Frozen object preservation counts differ')
    need(new_edges == {dep+'->'+n['id'] for n in after['nodes'] for dep in n['needs']}, 'Rendered arrow/statement dependency set differs')
    seen, active = set(), set()
    def visit(k):
        need(k not in active, 'Dependency cycle')
        if k in seen: return
        active.add(k)
        for dep in new[k]['needs']: need(dep in new, 'Missing dependency'); visit(dep)
        active.remove(k); seen.add(k)
    for k in new: visit(k)
    terminal = {k for k in new if not any(k in n['needs'] for n in new.values())}
    reachable = set()
    def reach(k):
        if k in reachable:return
        reachable.add(k)
        for dep in new[k]['needs']: reach(dep)
    reach('target')
    need(len(reachable) == 722 and terminal == {'target'}, 'Active node outside chosen final proof')
    sys.path.insert(0,str(ROOT/'blueprint'))
    import build, geometry
    need(read('frozen.json','candidate') == build.structure(after), 'Frozen mathematical structure differs')
    need(ac['nodeSha256'] == build.reviewed_action_digest(new[ID]), 'Reviewed target digest differs')
    build.validate_action_inputs(after)
    if APPLIED: build.validate_source_review(after)
    report_geometry = geometry.assert_geometry(utility.element(ra), after, json.loads((ROOT/'blueprint/layout_areas.json').read_bytes()))
    need(report_geometry == plan['report']['geometry'], 'Independent full geometry result differs')
    lockb, locka = [read('frozen.lock.json', s) for s in ('before','candidate')]
    need(locka['reason'].startswith(lockb['reason']) and locka['nodes'] == 722 and locka['edges'] == 1816, 'Frozen lock counts/reason differs')
    for path,digest in locka['files'].items():
        p = WORK/'candidate/blueprint'/path
        if not p.exists():p=ROOT/'blueprint'/path
        need(sha(p.read_bytes()) == digest, 'Frozen lock fingerprint differs: ' + path)
    rendered = None
    ready = []
    if APPLIED:
        svg_b=(ROOT/'blueprint/dependency_graph.svg').read_bytes(); svg=ET.fromstring(svg_b)
        rendered=geometry.assert_geometry(svg,after,json.loads((ROOT/'blueprint/layout_areas.json').read_bytes()))
        need(rendered == report_geometry,'Actual rendered geometry differs')
        html=(ROOT/'blueprint/index.html').read_text(); actual_data,_,_=utility.payload(html)
        need(build.structure(actual_data)==build.structure(after) and actual_data['meta']['source_digest']==sha((ROOT/'blueprint/milestones.json').read_bytes()),'Actual HTML source/structure binding differs')
        nmap={n['id']:n for n in actual_data['nodes']}
        for key,record in new.items():
            need(all(nmap[key][k]==v for k,v in record.items()),'Actual HTML node record differs: '+key)
            for source in nmap[key]['sources']: need(sha((ROOT/source['path']).read_bytes())==source['sha256'],'HTML source fingerprint differs')
        start=html.index('<svg');end=html.index('</svg>',start)+len('</svg>')
        need(html[start:end]==svg_b.decode().strip(),'HTML and standalone SVG differ')
        ns='{http://www.w3.org/2000/svg}'
        groups={g.get('id').removeprefix('node-'):g for g in svg.findall('.//'+ns+'g') if g.get('class')=='node'}
        need(set(groups)==set(new),'Rendered node inventory differs')
        for key,node in new.items():
            expected=node['status']=='open' and all(new[d]['status']=='proved' for d in node['needs'])
            need(groups[key].get('data-inputs-formalized')==str(expected).lower(),'Open-ready border differs: '+key)
            if expected:ready.append(key)
        shapes=[e for e in groups[ID].iter() if e.tag in {ns+'ellipse',ns+'polygon',ns+'path'}]
        need(shapes and all(e.get('fill')==build.COLORS['proved'][0] for e in shapes),'Target not rendered Formalized green')
        need(any('Formalized' in str(v) for e in groups[ID].iter() for v in e.attrib.values()),'Formalized target label missing')
        header=html[html.index('<header'):html.index('</header>')+len('</header>')]
        need(not re.search(r'Archived routes|revision|producer|platform|replay|integration.status|verification',header,re.I),'Header policy violated')
        need("new Path2D(tag === 'path' ? e.getAttribute('d')" in (ROOT/'blueprint/template.html').read_text(),'Canvas does not consume same SVG d')
        archive_data,_,_=utility.payload((ROOT/'blueprint/archived.html').read_text());need(len(archive_data['nodes'])==235,'Archive inventory changed')
        la=json.loads((ROOT/'blueprint/layout-audit.json').read_bytes())
        need({k:v for k,v in la.items() if k!='files'}==rendered,'Actual layout-audit result differs')
        need(la['files']=={'milestones.json':sha((ROOT/'blueprint/milestones.json').read_bytes()),'layout_areas.json':sha((ROOT/'blueprint/layout_areas.json').read_bytes()),'dependency_graph.svg':sha(svg_b)},'Actual layout-audit hashes differ')
    for path,digest in plan['snapshot'].items():
        if not APPLIED or path not in changed_existing:need(sha((ROOT/path).read_bytes())==digest,'Live protected snapshot changed during review: '+path)
    report = {'verdict':'ACCEPTED-APPLIED' if APPLIED else 'ACCEPTED-CANDIDATE','action':ID,'candidate_plan_sha256':sha((WORK/'plan.json').read_bytes()),
        'candidate_files_sha256':candidate_hashes,'protected_live_snapshot_paths':len(plan['snapshot']),
        'original_contract_fields_and_all_other_nodes_exact':True,'other_literal_milestone_and_catalogue_nodes_exact':721,
        'owned_sources':owned_source_rows,'compiled_source':acceptance['compiled_source'],'fresh_acceptance_run':48574458136,
        'accepted_archive_digest_references':published_hashes,'original_acceptance_map_and_independent_reviews_exact':True,
        'all_source_audit_fingerprints_verified':len(expected_sources),'old_source_audit_contracts_and_review_hashes_preserved':True,
        'old_target_node_decision_and_contract_archived_exact':True,'nodes':722,'before_edges':1814,'after_edges':1816,
        'removed_arrows':sorted(removed),'added_arrows':sorted(added),'literal_surviving_frozen_object_counts':dict(counts),
        'viewport_and_decorations_exact':True,'geometry':report_geometry,'terminal_nodes':sorted(terminal),'DAG':True,
        'applied_exact_candidate':APPLIED,'actual_changed_existing_paths':sorted(changed_existing) if APPLIED else [],
        'actual_rendered_geometry':rendered,'Open_ready_borders_checked':ready,'actual_index_and_svg_exact':APPLIED,
        'statuses':audit_after['statusCounts'],'mathematical_approval_basis':'Separate contract referee approval; this review verifies source/evidence and preservation mechanics',
        'apply_boundary':'Apply only exact candidate hashes after checking every live snapshot hash; rebuild actual blueprint/index.html with existing builder; independently verify rendered output and all protected paths afterward',
        'canonical_files_written':False,'Lean_or_Lake_executed':False,'remaining_candidate_blockers':[]}
    p=OUT/'candidate-review.json';p.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    print(json.dumps({k:report[k] for k in ('verdict','protected_live_snapshot_paths','all_source_audit_fingerprints_verified','literal_surviving_frozen_object_counts','remaining_candidate_blockers')}))
    print('report',p)


if __name__ == '__main__':main()
