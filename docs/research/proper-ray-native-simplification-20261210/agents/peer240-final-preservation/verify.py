#!/usr/bin/env python3
"""Independent source-only final-preservation audit. Never imports author/project code.
Run ONLY after ROOTCANONICALREADY, with the separately frozen reviewed configuration.
"""
import argparse, collections, hashlib, json, re, subprocess, sys
import xml.etree.ElementTree as ET
from pathlib import Path
BASE = '9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec'
META = ['blueprint/milestones.json','blueprint/atomic/catalogue.json',
        'blueprint/atomic/decisions.json','blueprint/math-references.json',
        'blueprint/evidence/complete-source-audit.json','blueprint/frozen.json',
        'blueprint/frozen_layout.json','blueprint/layout_areas.json','blueprint/frozen.lock.json',
        'blueprint/atomic/manifest.json']
PACKET = 'docs/research/proper-ray-native-simplification-20261210/agents/peer240-final-preservation'
NS = '{http://www.w3.org/2000/svg}'
def sha(x): return hashlib.sha256(x).hexdigest()
def canon(x): return json.dumps(x,ensure_ascii=False,sort_keys=True).encode()
def pointer(x,parts):
    for p in parts: x=x[p]
    return x

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--repo',type=Path,default=Path.cwd())
    ap.add_argument('--ready-token',required=True)
    ap.add_argument('--config',type=Path)
    args=ap.parse_args()
    if args.ready_token != 'ROOTCANONICALREADY':
        raise SystemExit('Refusing audit: exact ROOTCANONICALREADY token required.')
    repo=args.repo.resolve();out=repo/PACKET
    cfg=json.loads((args.config or out/'reviewed-config.json').read_text())
    if cfg.get('approved') is not True or cfg.get('baseline') != BASE:
        raise SystemExit('Refusing audit: separately frozen reviewed configuration is incomplete.')
    def git(*a): return subprocess.check_output(['git',*a],cwd=repo)
    def read(p): return (repo/p).read_bytes()
    def jread(p): return json.loads(read(p))
    # One immutable Git blob batch, never per-source subprocess loops.
    raw=subprocess.run(
        ['git','cat-file','--batch'],cwd=repo,
        input=('\n'.join(BASE+':'+p for p in META)+'\n').encode(),
        stdout=subprocess.PIPE,check=True).stdout
    pos=0;old={};old_bytes={}
    for p in META:
        end=raw.index(b'\n',pos);hdr=raw[pos:end].decode().split()
        assert len(hdr)==3 and hdr[1]=='blob',hdr
        start=end+1;data=raw[start:start+int(hdr[2])];pos=start+int(hdr[2])+1
        old_bytes[p]=data;old[p]=json.loads(data)
    cur={p:jread(p) for p in META};results=[];hashes={}
    def check(name,passed,details=None):
        results.append({'check':name,'pass':bool(passed),'details':details})
    def filehash(p):
        if p not in hashes: hashes[p]=sha(read(p)) if (repo/p).is_file() else None
        return hashes[p]
    a={n['id']:n for n in old[META[0]]['nodes']};b={n['id']:n for n in cur[META[0]]['nodes']}
    survivors=set(a)&set(b);ret=set(a)-set(b);new=set(b)-set(a)
    changed={k for k in survivors if a[k]!=b[k]}
    edges={(d,k) for k,n in b.items() for d in n['needs']}
    statuses=dict(collections.Counter(n['status'] for n in b.values()))
    check('exact six Open plus one Conditional retirement and four new Open actions',
          ret==set(cfg['retired']) and new==set(cfg['new_nodes']) and len(ret)==7 and len(new)==4
          and dict(collections.Counter(a[k]['status'] for k in ret))==cfg['retired_status_counts']
          and {k for k in ret if a[k]['status']=='conditional'}=={cfg['retired_conditional']}
          and all(b[k]['status']=='open' for k in new),
          {'retired':sorted(ret),'new':sorted(new)})
    check('counts and no surviving status promotion',len(b)==748
          and statuses=={'proved':610,'open':129,'conditional':9}
          and len(edges)==cfg['expected_edges'] and all(a[k]['status']==b[k]['status'] for k in survivors),
          {'nodes':len(b),'statuses':statuses,'arrows':len(edges)})
    expected_changes=cfg['changed_survivors_sha256']
    check('only independently reviewed surviving records changed',changed==set(expected_changes)
          and all(sha(canon(b[k]))==v for k,v in expected_changes.items()),{'changed':sorted(changed)})
    check('all four new statements equal their independently reviewed fingerprints',
          all(sha(canon(b[k]))==v for k,v in cfg['new_nodes'].items()))
    def ancestors(nodes):
        memo={};active=set()
        def visit(k):
            if k not in nodes: raise ValueError('missing prerequisite '+k)
            if k in active: raise ValueError('dependency cycle at '+k)
            if k in memo: return memo[k]
            active.add(k);v=set()
            for d in nodes[k]['needs']: v.add(d);v.update(visit(d))
            active.remove(k);memo[k]=v;return v
        for k in nodes: visit(k)
        return memo
    aa=ancestors(a);bb=ancestors(b)
    lost={k:sorted((aa[k]&survivors)-(bb[k]&survivors)) for k in survivors
          if (aa[k]&survivors)-(bb[k]&survivors)}
    gained={k:sorted((bb[k]&survivors)-(aa[k]&survivors)) for k in survivors
            if (bb[k]&survivors)-(aa[k]&survivors)}
    root=cur[META[0]]['meta']['proofRoot']
    reviewed_gains={k:sorted(v) for k,v in cfg['allowed_gained_ancestors'].items()}
    preserved_pairs=sum(len(aa[k]&survivors) for k in survivors)
    check('DAG, complete target closure and PRESERVED surviving ancestors with ONLY reviewed gains',
          not lost and gained==reviewed_gains and preserved_pairs==cfg['expected_old_surviving_ancestor_pairs']
          and len(survivors)==744 and bb[root]|{root}==set(b),
          {'lost':lost,'gained_old_ancestors':gained,'reviewed_gains':reviewed_gains,
           'preserved_old_pairs':preserved_pairs,'target':root,'closure':len(bb[root]|{root})})
    check('every retained Conditional statement and guard unchanged',
          all(a[k]==b[k] for k in survivors if a[k]['status']=='conditional'))
    old_alias=old[META[0]]['meta']['aliases'];alias=cur[META[0]]['meta']['aliases']
    alias_errors=[]
    for key,ids in old_alias.items():
        if set(ids)&survivors != set(alias.get(key,[]))&survivors: alias_errors.append(key)
    check('every surviving legacy alias retained and active aliases have no dangling IDs',
          not alias_errors and all(set(ids)<=set(b) for ids in alias.values()),alias_errors)
    # Deep archive checks point to independently declared exact old values, never author's code.
    archive_errors=[]
    touched=ret|changed
    for item in cfg['archive_checks']:
        value=pointer(jread(item['path']),item.get('pointer',[]))
        original=pointer(old[item['baseline_path']],item.get('baseline_pointer',[]))
        select=item.get('select')
        if select=='touched_nodes': original={k:a[k] for k in touched}
        elif select=='touched_catalogue':
            q={n['id']:n for n in old[META[1]]['nodes']};original={k:q[k] for k in touched}
        elif select=='touched_mapping': original={k:original[k] for k in touched}
        elif select=='retired_active_support_rows':
            original=[{'packet':name,'index':index,'record':row}
                      for name,packet in old[META[1]]['sourceEvidence'].items() if packet.get('current')
                      for index,row in enumerate(packet.get('records',[]))
                      if set(row.get('activeSupport',[]))&ret]
        elif select=='peer_review_files': original={k:original[k] for k in cfg['peer_review_file_keys']}
        elif select=='receipt_paths_hashes': original={k:{f:v[f] for f in ['path','sha256']} for k,v in original.items()}
        if value!=original: archive_errors.append({'path':item['path'],'pointer':item.get('pointer',[])})
    check('complete original node/catalogue/decision/reference/source-review lineage archived exactly',
          len(cfg['archive_checks'])>=5 and not archive_errors,archive_errors)
    cat0={n['id']:n for n in old[META[1]]['nodes']};cat={n['id']:n for n in cur[META[1]]['nodes']}
    dec=cur[META[2]]['nodes'];refs=cur[META[3]]['nodes']
    check('catalogue preserves all old inactive originals and exact live records',
          set(cat)==set(cat0)|new and all(cat[k]==b[k] for k in b)
          and all(cat[k]==cat0[k] for k in set(cat0)-set(b)))
    check('decision/reference inventories complete; unrelated reference records unchanged',
          set(dec)==set(cat) and all(dec[k]['action']==('keep' if k in b else 'preserve-only')
          and dec[k].get('reason') for k in cat) and set(refs)==set(b)
          and all(refs[k]==old[META[3]]['nodes'][k] for k in survivors-changed)
          and cur[META[3]]['sources']==old[META[3]]['sources']
          and cur[META[3]]['references']==old[META[3]]['references'])
    packet_errors=[];p0=old[META[1]]['sourceEvidence'];p1=cur[META[1]]['sourceEvidence']
    for name,p in p0.items():
        now=p1.get(name,{})
        if {k:v for k,v in p.items() if k!='records'}!={k:v for k,v in now.items() if k!='records'}:
            packet_errors.append(name+':metadata')
        rr={r['path']:r for r in p.get('records',[])};nn={r['path']:r for r in now.get('records',[])}
        if set(rr)!=set(nn): packet_errors.append(name+':inventory')
        for path,r in rr.items():
            n=nn.get(path,{})
            if {k:v for k,v in r.items() if k!='activeSupport'}!={k:v for k,v in n.items() if k!='activeSupport'}:
                packet_errors.append(name+':source:'+path)
            expected_support=([k for k in r.get('activeSupport',[]) if k not in ret]
                              if p.get('current') else r.get('activeSupport',[]))
            if n.get('activeSupport',[]) != expected_support:
                packet_errors.append(name+':retainedSupport:'+path)
            if not set(n.get('activeSupport',[]))<=set(b): packet_errors.append(name+':danglingSupport:'+path)
    check('all accepted catalogue packet identities/pins preserved; ONLY exact retired-activeSupport filtering',
          set(p0)==set(p1) and not packet_errors,packet_errors)
    audit0=old[META[4]];audit=cur[META[4]]
    pin_bad={p:{'expected':s,'actual':filehash(p)} for p,s in audit0['sourceSha256'].items() if filehash(p)!=s}
    approved_extra=cfg['allowed_source_pin_additions']
    expected_pins={**audit0['sourceSha256'],**approved_extra}
    extra_bad={p:{'expected':s,'actual':filehash(p)} for p,s in approved_extra.items() if filehash(p)!=s}
    check('ALL3165 accepted source pins preserved; ONLY baseline-bound approved existing-source addition',
          len(audit0['sourceSha256'])==cfg['expected_old_source_count'] and not (set(approved_extra)&set(audit0['sourceSha256']))
          and audit['sourceSha256']==expected_pins and len(audit['sourceSha256'])==cfg['expected_final_source_count']
          and not pin_bad and not extra_bad,{'old_pin_errors':pin_bad,'approved_addition_errors':extra_bad})
    audit_bad=[k for k,v in audit0.items() if k not in cfg['audit_mutable_keys'] and audit.get(k)!=v]
    check('every old accepted producer/receipt/controller record unchanged; ONLY approved new top-level key',
          not audit_bad and set(audit)-set(audit0)==set(cfg['new_audit_top_keys']),
          {'changed_old_records':audit_bad,'new_top_level_keys':sorted(set(audit)-set(audit0))})
    review_bad=[k for k in survivors-changed if audit['activeContracts'].get(k)!=audit0['activeContracts'][k]]
    check('active audit hashes/counts exact and unrelated active reviews unchanged',
          set(audit['activeContracts'])==set(b) and not review_bad
          and all(audit['activeContracts'][k]['nodeSha256']==sha(canon(b[k])) for k in b)
          and audit['activeNodeCount']==len(b) and audit['activeEdgeCount']==len(edges)
          and audit['statusCounts']==statuses,review_bad)
    def svg_objects(tree):
        ns={};es={}
        def walk(v):
            at=v.get('attributes',{})
            if at.get('class')=='node': ns[at['id'].removeprefix('node-')]=v;return
            if at.get('class')=='edge':
                title=next(c['text'] for c in v['children'] if c['tag']==NS+'title');es[title]=v;return
            for child in v.get('children',[]): walk(child)
        walk(tree);return ns,es
    n0,e0=svg_objects(old[META[6]]);n1,e1=svg_objects(cur[META[6]])
    def skeleton(x):
        if x.get('attributes',{}).get('class') in ('node','edge'): return None
        return {**x,'children':[v for c in x.get('children',[]) if (v:=skeleton(c)) is not None]}
    check('EVERY surviving frozen node object and all area/panel drawings EXACT',
          set(n1)==set(b) and all(n1[k]==n0[k] for k in survivors)
          and skeleton(cur[META[6]])==skeleton(old[META[6]]))
    def center(v):
        if v['tag']==NS+'ellipse': return (float(v['attributes']['cx']),float(v['attributes']['cy']))
        if v['tag']==NS+'polygon':
            xy=[tuple(map(float,p.split(','))) for p in v['attributes']['points'].split()]
            return ((min(x for x,y in xy)+max(x for x,y in xy))/2,
                    (min(y for x,y in xy)+max(y for x,y in xy))/2)
        for child in v.get('children',[]):
            found=center(child)
            if found is not None:return found
    slots=cfg['slot_map']
    check('four new nodes use only distinct reviewed vacated slots',
          set(slots)==new and len(set(slots.values()))==4 and set(slots.values())<=ret
          and all(center(n1[k])==center(n0[v]) for k,v in slots.items()))
    def panels(layout):return {k:(area['id'],panel['id']) for area in layout['areas'] for panel in area['panels'] for k in panel['nodeIds']}
    pm0=panels(old[META[7]]);pm=panels(cur[META[7]])
    def panel_skeleton(x):return [{**area,'panels':[{k:v for k,v in p.items() if k!='nodeIds'} for p in area['panels']]} for area in x['areas']]
    membership=[k for area in cur[META[7]]['areas'] for p in area['panels'] for k in p['nodeIds']]
    check('all survivor panel memberships fixed; new nodes inherit vacated-slot panels only',
          set(pm)==set(b) and len(membership)==len(b) and all(pm[k]==pm0[k] for k in survivors)
          and all(pm[k]==pm0[v] for k,v in slots.items())
          and panel_skeleton(cur[META[7]])==panel_skeleton(old[META[7]]))
    added_edges=set(e1)-set(e0);top_bad=[]
    for edge in added_edges:
        d,k=edge.split('->')
        if pm[d]==pm[k] and not center(n1[d])[1]<center(n1[k])[1]:top_bad.append(edge)
    check('old surviving arrow geometry exact; new within-panel prerequisites above results',
          set(e1)=={d+'->'+k for d,k in edges}
          and all(e1[k]==e0[k] for k in set(e1)&set(e0))
          and len(added_edges)==cfg['expected_added_edges'] and not top_bad,
          {'new_edges':sorted(added_edges),'wrong_new_within_panel':top_bad})
    frozen={'groups':cur[META[0]]['meta']['groups'],'nodes':[{k:n[k] for k in ('id','title','group','needs')} for n in cur[META[0]]['nodes']]}
    lock=cur[META[8]]
    check('structure manifest and all locked digests current',cur[META[5]]==frozen
          and lock['nodes']==len(b) and lock['edges']==len(edges)
          and all(filehash('blueprint/'+p)==s for p,s in lock['files'].items()))
    receipt_bad=[v['path'] for v in cfg['peer_receipts'].values() if filehash(v['path'])!=v['sha256']]
    check('ALL six accepted peer evidence receipts retain exact independently reviewed bytes',not receipt_bad,receipt_bad)
    oldpacket='docs/research/proper-ray-native-simplification-20261210/agents/final-preservation'
    oldpacket_diff=git('diff','--name-only',cfg['old_review_checkpoint'],'--',oldpacket).decode().splitlines()
    check('earlier46-PASS packet remains verbatim at immutable4d5 checkpoint',not oldpacket_diff,oldpacket_diff)
    note=cfg['peer_readme_original_note'];prior_readmes=read('blueprint/evidence/proper-ray-native-simplification-20261210/prior-readme-summaries.md').decode()
    current_readme=read('blueprint/README.md').decode()
    section=re.search(r'<!-- BEGIN continuation-local-fullness-4f58 -->.*?<!-- END continuation-local-fullness-4f58 -->',current_readme,re.S)
    check('exact original peer README note archived; current note keeps historical scope',
          note in prior_readmes and section is not None and 'histor' in section.group(0).lower()
          and 'verification-82ac107a.json' in section.group(0)
          and 'Only this action moves from Open to Conditional' not in section.group(0))
    manifest_path='blueprint/atomic/manifest.json'
    manifest0=old[manifest_path];manifest=cur[manifest_path]
    check('ALL peer accepted atomic manifest records preserved; only campaign addition',
          all(manifest.get(k)==v for k,v in manifest0.items())
          and set(manifest)-set(manifest0)=={'properRayNativeSimplification20261210'})
    peer_key='continuationLocalFullness4f58'
    check('latest peer Conditional acceptance and guards preserved outside active graph',
          a[cfg['retired_conditional']]['status']=='conditional'
          and peer_key in audit0 and audit.get(peer_key)==audit0[peer_key]
          and cfg['retired_conditional'] not in b)
    changed_paths=git('diff','--name-only',BASE,'--').decode().splitlines()
    peer_errors=sorted((set(changed_paths)&set(cfg['peer_paths']))-set(cfg['peer_overlay_paths']))
    check('peer source/proof/validation packets unchanged outside exact shared graph overlay',
          not peer_errors,{'peer_paths':len(cfg['peer_paths']),'peer240_paths':len(cfg['peer240_paths']),
          'changed_unapproved_peer_paths':peer_errors})
    allowed=set(META)|set(cfg['allowed_publication_paths'])
    unexpected=[p for p in changed_paths if p not in allowed and not p.startswith('docs/research/')]
    untracked=git('ls-files','--others','--exclude-standard').decode().splitlines()
    unexpected_new=[p for p in untracked if p not in allowed and not p.startswith('docs/research/')]
    check('protected Lean/production/controller/template/paper bytes unchanged',
          not unexpected and not unexpected_new,{'changed_tracked':changed_paths,'unexpected':unexpected,'unexpected_new':unexpected_new})
    for p,digest in cfg['candidate_sha256'].items():
        check('independently frozen candidate bytes: '+p,filehash(p)==digest)
    for item in cfg.get('honesty_checks',[]):
        check('no fresh qualification: '+item['path'],pointer(jread(item['path']),item['pointer'])==item['expected'])
    html=read('blueprint/index.html').decode();svg=read('blueprint/dependency_graph.svg').decode()
    match=re.search(r'const data\s*=\s*',html);embedded,_=json.JSONDecoder().raw_decode(html[match.end():])
    actual={n['id']:n for n in embedded['nodes']};extras={'sources','mathReferences','mathContext','mathReferenceNote'};html_bad=[]
    for k,n in b.items():
        rendered=actual.get(k,{})
        if {key:v for key,v in rendered.items() if key not in extras}!=n:html_bad.append(k+':record')
        if rendered.get('sources')!=[{'path':p,'sha256':filehash(p)} for p in n['files']]:html_bad.append(k+':sources')
        if rendered.get('mathReferences')!=refs[k]['references'] or rendered.get('mathContext')!=refs[k]['context'] or rendered.get('mathReferenceNote')!=refs[k].get('note',''):
            html_bad.append(k+':references')
    check('actual built HTML embeds exact current statements/inventories/source bindings',
          set(actual)==set(b) and len(embedded['nodes'])==len(b) and not html_bad
          and embedded['meta'].get('source_digest')==filehash(META[0])
          and embedded['meta'].get('math_reference_digest')==filehash(META[3]),html_bad)
    xml=ET.fromstring(svg);actual_nodes={g.get('id').removeprefix('node-'):g for g in xml.iter(NS+'g') if g.get('class')=='node'}
    actual_edges={g.find(NS+'title').text for g in xml.iter(NS+'g') if g.get('class')=='edge'}
    check('actual standalone/inline SVG exact node and arrow inventories',
          set(actual_nodes)==set(b) and actual_edges==set(e1) and svg.strip() in html)
    title_bad=[]
    for k in new:
        visible=' '.join(''.join(v.itertext()) for v in actual_nodes[k].iter(NS+'text'))
        if ' '.join(visible.split())!=' '.join(b[k]['title'].split()):title_bad.append({'id':k,'visible':visible,'expected':b[k]['title']})
    check('actual four new SVG titles replace the retired labels exactly',not title_bad,title_bad)
    ready_bad=[]
    for k,v in actual_nodes.items():
        ready=b[k]['status']=='open' and all(b[d]['status']=='proved' for d in b[k]['needs'])
        if v.get('data-inputs-formalized')!=str(ready).lower():ready_bad.append(k)
    check('Open readiness iff all inputs Formalized; no status promotion',not ready_bad,ready_bad)
    result={'schema':'independent-proper-ray-peer240-final-preservation.v1','baseline':BASE,
            'ready_token':args.ready_token,'head_at_read':git('rev-parse','HEAD').decode().strip(),
            'script_sha256':sha(Path(__file__).read_bytes()),'config_sha256':sha(canon(cfg)),
            'checks':results,'pass':all(c['pass'] for c in results),'statuses':statuses,
            'nodes':len(b),'edges':len(edges),'input_sha256':{p:filehash(p) for p in META},
            'no_build_or_compiler_run':True,'no_new_acceptance_claim':True}
    (out/'verification.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
    lines=['# Independent proper-ray final preservation audit','',
           '**'+('PASS' if result['pass'] else 'HOLD')+'** against immutable baseline `'+BASE+'`.','',
           'Own stdlib code, immutable Git object batch and bounded source hashes only. No author migration imports/invocation, build, Lean, network or consultation.','',
           f'Observed {len(b)} nodes / {len(edges)} arrows; statuses {statuses}.','',
           '## Independent checks','']
    lines += [('- PASS: ' if c['pass'] else '- FAIL: ')+c['check'] for c in results]
    lines += ['','All original mathematical producer/status and proof-acceptance limits remain. Structural preservation grants no new proof acceptance.','']
    (out/'report.md').write_text('\n'.join(lines))
    (out/'status.json').write_text(json.dumps({'state':'PASS' if result['pass'] else 'HOLD','verification_sha256':filehash(str((out/'verification.json').relative_to(repo)))},indent=2)+'\n')
    print(json.dumps({'pass':result['pass'],'checks':len(results),'failed':[c['check'] for c in results if not c['pass']]}))
    return 0 if result['pass'] else 1
if __name__=='__main__':sys.exit(main())
