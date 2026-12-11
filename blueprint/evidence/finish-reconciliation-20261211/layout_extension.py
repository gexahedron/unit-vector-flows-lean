#!/usr/bin/env python3
"""Append new blueprint actions without moving surviving frozen geometry.

This is a one-off reconciliation helper, not a build-controller change. It reads
new milestones/layout_areas from the repo and immutable old layout snapshots.
It stages candidate frozen files in --output-dir. Only --apply writes them into
the checkout, after both independent SVG geometry audits pass. The ordinary
blueprint/build.py must then regenerate the actual public HTML/SVG outputs.

New actions must belong to brand-new panels in brand-new areas. Existing
surviving memberships and every existing frame/node coordinate stay fixed.
The tree uses fixed-node vertical feasibility constraints: impossible insertions
fail rather than silently repositioning an old node.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
import subprocess
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

BASE = Path(__file__).resolve().parent
NS = '{http://www.w3.org/2000/svg}'
XLINK = '{http://www.w3.org/1999/xlink}'
MARGIN = 160.0
GAP = 32.0
TREE_LABELS = {}


def load(path):
    return json.loads(path.read_text())


def encode(value):
    return json.dumps(value, ensure_ascii=False, indent=2) + '\n'


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def root_graph(layout, build):
    svg = build.layout_element(copy.deepcopy(layout))
    graph = svg.find(NS+'g')
    assert graph is not None
    height = float(graph.get('transform').removeprefix('translate(0 ').removesuffix(')'))
    view = list(map(float,svg.get('viewBox').split()))
    assert view[:2] == [0,0] and abs(view[3]-height) < .02
    return svg,graph,view[2],height


def key_of(group):
    return group.find(NS+'title').text


def bounds(group, height):
    shape = group.find('.//'+NS+'ellipse')
    if shape is not None:
        cx,cy,rx,ry = (float(shape.get(k)) for k in ('cx','cy','rx','ry'))
        return cx-rx,cy+height-ry,cx+rx,cy+height+ry
    shape = group.find('.//'+NS+'polygon')
    points = [tuple(map(float,p.split(','))) for p in shape.get('points').split()]
    return min(p[0] for p in points), min(p[1] for p in points)+height, max(p[0] for p in points), max(p[1] for p in points)+height


def geometry_signature(group):
    names = {'x','y','cx','cy','rx','ry','points','d','transform','width','height'}
    return [(e.tag,{k:v for k,v in e.attrib.items() if k in names}) for e in group.iter()]


def topological(nodes):
    order,seen,active = [],set(),set()
    def visit(key):
        assert key in nodes, f'Missing dependency: {key}'
        assert key not in active, f'Dependency cycle: {key}'
        if key in seen:
            return
        active.add(key)
        for dep in nodes[key]['needs']:
            visit(dep)
        active.remove(key)
        seen.add(key)
        order.append(key)
    for key in nodes:
        visit(key)
    return order


def memberships(classification):
    rows = [(key,area['id'],panel['id']) for area in classification['areas'] for panel in area['panels'] for key in panel['nodeIds']]
    assert len(rows)==len({r[0] for r in rows}), 'Duplicate classification membership'
    return {key:(area,panel) for key,area,panel in rows}


def svg_node(node,cx,cy,w,h,area,org,font=13.0,baseline=4.85):
    group=ET.Element(NS+'g',{'id':'node-'+node['id'],'class':'node'})
    if area is not None:
        group.set('data-area-id',area)
    ET.SubElement(group,NS+'title').text=node['id']
    linkgroup=ET.SubElement(group,NS+'g',{'id':'a_node-'+node['id']})
    link=ET.SubElement(linkgroup,NS+'a',{XLINK+'href':'#'+node['id'],XLINK+'title':f"{node['title']} — {org.STATUS[node['status']]} · {node['paperLabel']}"})
    fill,stroke=org.COLORS[node['status']]
    ET.SubElement(link,NS+'ellipse',{'fill':fill,'stroke':stroke,'cx':f'{cx:.6f}','cy':f'{cy:.6f}','rx':f'{w/2:.6f}','ry':f'{h/2:.6f}'})
    lines=org.label(node).splitlines()
    for index,line in enumerate(lines):
        text=ET.SubElement(link,NS+'text',{'text-anchor':'middle','x':f'{cx:.6f}','y':f'{cy+(index-(len(lines)-1)/2)*15+baseline:.6f}','font-family':'Times,serif','font-size':f'{font:.2f}'})
        text.text=line
    return group


def svg_frame(kind,key,title,x,y,w,h,offset,color=None,org=None):
    attrs={'class':'proof-'+kind,'id':kind+'-'+key}
    if kind=='area':
        attrs.update({'data-area-id':key,'data-area-title':title,'data-area-color':color})
    group=ET.Element(NS+'g',attrs)
    rect={'x':str(x),'y':str(y-offset),'width':str(w),'height':str(h)}
    if kind=='area':
        rect.update({'rx':'22','fill':org.pale_color(color),'stroke':color,'stroke-width':'2'})
        tx,ty,font=x+28,y+46,48
    else:
        rect.update({'rx':'12','fill':'#ffffff','fill-opacity':'.60','stroke':'#cbd4dc','stroke-width':'1'})
        tx,ty,font=x+18,y+26,20
    ET.SubElement(group,NS+'rect',rect)
    text=ET.SubElement(group,NS+'text',{'x':str(tx),'y':str(ty-offset),'font-family':'Helvetica,Arial,sans-serif','font-size':str(font),'fill':'#253746' if kind=='area' else '#41566a'})
    if kind=='area':
        text.set('font-weight','600')
    text.text=title
    return group


def check_baseline(data,classification,oldclassification,svg,graph,nodes,added,height,org,refresh_labels=False):
    current=memberships(classification)
    previous=memberships(oldclassification)
    assert set(current)==set(nodes), 'Classification must cover exactly current nodes'
    oldareas={a['id'] for a in oldclassification['areas']}
    oldpanels={p['id'] for a in oldclassification['areas'] for p in a['panels']}
    for key in set(nodes)-added:
        assert current[key]==previous[key], f'Surviving membership changed: {key}'
    for key in added:
        assert current[key][0] not in oldareas and current[key][1] not in oldpanels, f'New action needs a new external panel/area: {key}'
    oldgroups={key_of(g):g for g in graph if g.get('class')=='node'}
    assert set(nodes)-added <= set(oldgroups)
    for key in set(nodes)-added:
        shown=' '.join((e.text or '') for e in oldgroups[key].iter(NS+'text'))
        wanted=' '.join(org.label(nodes[key]).splitlines())
        if shown!=wanted:
            assert refresh_labels, f'Existing displayed label changed; use --refresh-labels for explicit bounded text refresh: {key}: {shown!r} -> {wanted!r}'
            texts=list(oldgroups[key].iter(NS+'text'))
            lines=org.label(nodes[key]).splitlines()
            assert len(lines)<=len(texts), f'Refreshed label needs more lines than frozen slots: {key}'
            measured=org.local_layout([nodes[key]],'TB',{key:set()})['nodes'][key]
            oldbox=bounds(oldgroups[key],height)
            assert measured[2]<=oldbox[2]-oldbox[0]+.1 and measured[3]<=oldbox[3]-oldbox[1]+.1, f'Refreshed label would outgrow frozen ellipse: {key}'
            # Keep each original x/y/font/anchor and leave unused slots empty.
            for i,text in enumerate(texts):
                text.text=lines[i] if i<len(lines) else ''
            print(f'Refreshed displayed label within immutable shape and text anchors: {key}',flush=True)
    return current,oldgroups


def add_grouped(svg,graph,width,height,data,classification,oldclassification,nodes,added,org,refresh_labels=False):
    current,oldgroups=check_baseline(data,classification,oldclassification,svg,graph,nodes,added,height,org,refresh_labels)
    oldareas={a['id'] for a in oldclassification['areas']}
    ancestors=org.ancestor_sets(data['nodes'])
    extension_x=math.ceil((width+90)/10)*10
    for area in classification['areas']:
        if area['id'] in oldareas:
            continue
        prepared=[]
        for panel in area['panels']:
            ids=panel['nodeIds']
            assert set(ids)<=added and ids, f'New panel must contain only new actions: {panel["id"]}'
            layout=org.local_layout([nodes[key] for key in ids],'TB',ancestors)
            pw=max(layout['width']+44,len(panel['title'])*20*.62+36)
            ph=layout['height']+88
            prepared.append((panel,layout,pw,ph))
        aw=max(sum(p[2] for p in prepared)+30*(len(prepared)-1)+60,len(area['title'])*48*.62+56)
        ah=max(p[3] for p in prepared)+96
        assert ah+2*MARGIN<=height, f'New area too tall for fixed existing height: {area["id"]}: {ah} > {height-2*MARGIN}'
        ax,ay=extension_x,MARGIN
        graph.append(svg_frame('area',area['id'],area['title'],ax,ay,aw,ah,height,area['color'],org))
        px=ax+30
        for panel,layout,pw,ph in prepared:
            py=ay+66
            graph.append(svg_frame('panel',panel['id'],panel['title'],px,py,pw,ph,height))
            ox=px+(pw-layout['width'])/2
            oy=py+66
            for key,(x,y,w,h) in layout['nodes'].items():
                graph.append(svg_node(nodes[key],ox+x,oy+layout['height']-y-height,w,h,area['id'],org))
            px+=pw+30
        extension_x+=aw+90
    return max(width,extension_x+MARGIN-90),height


def compact_tree_sizes(nodes,added,org):
    """Measure one-line new tree labels at 12pt in 23.04pt ellipses.

    This changes new glyphs only. Graphviz reports the actual Times text width;
    a separate corner test requires a 0.9em ascent/0.3em descent envelope plus
    1pt horizontal padding to lie inside the ellipse. Existing nodes and the
    grouped-view 13pt glyphs are unaffected. Distinct near-adjacent tree ranks
    use different x lanes, so their small vertical gap does not obstruct ports.
    """
    keys=[key for key in sorted(added) if len(org.label(nodes[key]).splitlines())==1]
    if not keys:
        return {}
    source=['digraph measured {','node [shape=ellipse,fontname="Times-Roman",fontsize=12,margin="0.11,0",height="0.32"];']
    source.extend(org.quote(key)+' [label='+org.quote(org.label(nodes[key]))+'];' for key in keys)
    source.append('}')
    objects=json.loads(subprocess.run(['dot','-Tjson'],input='\n'.join(source),text=True,capture_output=True,check=True).stdout)['objects']
    result={}
    for obj in objects:
        key=obj['name']; w=float(obj['width'])*72; h=23.04
        textop=next(op for op in obj['_ldraw_'] if op['op']=='T')
        font=12.0; baseline=4.28; textwidth=float(textop['width'])
        halftext=textwidth/2+1.0
        maxy=max(abs(baseline-.9*font),abs(baseline+.3*font))
        # Modest horizontal padding may grow a new node; no old shape changes.
        required_rx=halftext/math.sqrt(1-(maxy/(h/2))**2)
        w=max(w,2*required_rx)
        utilization=(halftext/(w/2))**2+(maxy/(h/2))**2
        assert utilization<=1.0000001, f'New compact tree text envelope escapes ellipse: {key}'
        TREE_LABELS[key]={'font':font,'baseline':baseline,'textWidth':textwidth,'height':h,'width':w,'maxCornerEllipseValue':utilization,'ascentEnvelopeEm':.9,'descentEnvelopeEm':.3,'horizontalPadding':1.0}
        result[key]=(w,h)
    return result


def tree_positions(graph,height,nodes,added,order,org):
    old={key_of(g):bounds(g,height) for g in graph if g.get('class')=='node' and key_of(g) in nodes}
    # Graphviz is used only to measure the new labels, not to move old nodes.
    sizes={}
    if added:
        measured=org.local_layout([nodes[k] for k in order if k in added],'TB',org.ancestor_sets(list(nodes.values())))
        sizes={key:(v[2],v[3]) for key,v in measured['nodes'].items()}
        # Standard 13pt new labels fit after exact theorem applications are pruned.
    tops,bottoms={},{}
    errors=[]
    for key in order:
        required=max([MARGIN]+[bottoms[dep]+GAP for dep in nodes[key]['needs']])
        if key not in added:
            top,bottom=old[key][1],old[key][3]
            # The frozen baseline already passes >=4; preserve its tighter gaps.
            violating=[dep for dep in nodes[key]['needs'] if bottoms[dep]+4.0001>top and dep in added]
            if violating:
                errors.append({'result':key,'fixed_top':top,'inserted_prerequisites':violating,'required_top':max(bottoms[d]+4 for d in violating)})
        else:
            required=max([MARGIN]+[bottoms[dep]+4.001 for dep in nodes[key]['needs']])
            top,bottom=required,required+sizes[key][1]
            if bottom>height-MARGIN:
                errors.append({'new_action':key,'required_bottom':bottom,'view_bottom':height-MARGIN})
        tops[key],bottoms[key]=top,bottom
    # New edges between old nodes can themselves contradict frozen global ranks.
    for key in order:
        for dep in nodes[key]['needs']:
            if dep not in added and key not in added and bottoms[dep]+3.999>tops[key]:
                errors.append({'fixed_source':dep,'fixed_result':key,'clearance':tops[key]-bottoms[dep]})
    assert not errors, 'No append-only top-down tree exists at these fixed old positions:\n'+json.dumps(errors,indent=2)
    return sizes,tops,bottoms


def add_tree(graph,width,height,nodes,added,order,org):
    sizes,tops,bottoms=tree_positions(graph,height,nodes,added,order,org)
    lanes=[]
    lane_width=max((v[0] for v in sizes.values()),default=0)+80
    for key in sorted(added,key=lambda k:(tops[k],order.index(k))):
        index=next((i for i,intervals in enumerate(lanes) if all(bottoms[key]+30<lo or tops[key]-30>hi for lo,hi in intervals)),None)
        if index is None:
            index=len(lanes)
            lanes.append([])
        lanes[index].append((tops[key],bottoms[key]))
        w,h=sizes[key]
        x=width+90+index*lane_width+lane_width/2
        spec=TREE_LABELS.get(key,{})
        graph.append(svg_node(nodes[key],x,(tops[key]+bottoms[key])/2-height,w,h,None,org,font=spec.get('font',13.0),baseline=spec.get('baseline',4.85)))
    return width+90+len(lanes)*lane_width+MARGIN if lanes else width,height


def replace_edges(graph,nodes,classification,tree):
    old={key_of(g):g for g in graph if g.get('class')=='edge'}
    for g in list(graph):
        if g.get('class')=='edge' or (g.get('class')=='node' and key_of(g) not in nodes):
            graph.remove(g)
    area_of={key:area for key,(area,_) in memberships(classification).items()}
    for node in nodes.values():
        for dep in node['needs']:
            key=dep+'->'+node['id']
            if key in old:
                group=old[key]
            else:
                cross=not tree and area_of[dep]!=area_of[node['id']]
                color='#aebbc6' if cross else '#929da6'
                group=ET.Element(NS+'g',{'id':'recovery-edge-'+hashlib.sha256(key.encode()).hexdigest()[:16],'class':'edge'})
                ET.SubElement(group,NS+'title').text=key
                ET.SubElement(group,NS+'path',{'fill':'none','stroke':color,'stroke-width':'.6' if cross else '.7','d':'M0,0 L1,1'})
                ET.SubElement(group,NS+'polygon',{'fill':color,'stroke':color,'stroke-width':'.6' if cross else '.7','points':'0,0 1,1 0,1'})
            graph.append(group)


def resize(svg,width,height):
    svg.set('width',f'{width:.6f}pt')
    svg.set('height',f'{height:.6f}pt')
    svg.set('viewBox',f'0 0 {width:.6f} {height:.6f}')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,default=Path.cwd())
    parser.add_argument('--baseline-dir',type=Path,default=BASE/'baseline-layout')
    parser.add_argument('--output-dir',type=Path,default=BASE/'layout-candidate')
    parser.add_argument('--reason',required=True)
    parser.add_argument('--refresh-labels',action='store_true',help='Refresh changed surviving labels only if their measured dimensions fit the frozen shape and original text slots')
    parser.add_argument('--preflight',action='store_true',help='Check membership, labels and tree feasibility without routing or writing')
    parser.add_argument('--apply',action='store_true',help='Write validated frozen candidate files into repo')
    args=parser.parse_args()
    repo=args.repo.resolve(); bp=repo/'blueprint'
    sys.path.insert(0,str(bp))
    import build
    import organized_layout as org
    from route_layout import route_edges
    from geometry import assert_geometry
    from arrow_geometry import STYLE
    data=load(bp/'milestones.json'); classification=load(bp/'layout_areas.json')
    oldclassification=load(args.baseline_dir/'layout_areas.json')
    oldstructure=load(args.baseline_dir/'frozen.json')
    nodes={n['id']:n for n in data['nodes']}; oldids={n['id'] for n in oldstructure['nodes']}
    assert len(nodes)==len(data['nodes'])
    added=set(nodes)-oldids; removed=oldids-set(nodes)
    order=topological(nodes)
    print(json.dumps({'added':sorted(added),'removed':sorted(removed),'nodes':len(nodes),'edges':sum(len(n['needs']) for n in nodes.values())},indent=2),flush=True)
    prepared=[]
    for tree,name in [(False,'frozen_layout.json'),(True,'dependency_tree_layout.json')]:
        svg,graph,width,height=root_graph(load(args.baseline_dir/name),build)
        retained={g.get('id'):geometry_signature(g) for g in graph if g.get('class') in ('proof-area','proof-panel') or (g.get('class')=='node' and key_of(g) in nodes)}
        if tree:
            # The same bounded text refresh applies to tree node shapes.
            oldgroups={key_of(g):g for g in graph if g.get('class')=='node'}
            for key in set(nodes)-added:
                group=oldgroups[key]
                texts=list(group.iter(NS+'text'))
                shown=' '.join((e.text or '') for e in texts)
                lines=org.label(nodes[key]).splitlines()
                if shown!=' '.join(lines):
                    assert args.refresh_labels, f'Tree label changed: {key}; use --refresh-labels'
                    measured=org.local_layout([nodes[key]],'TB',{key:set()})['nodes'][key]
                    oldbox=bounds(group,height)
                    assert len(lines)<=len(texts) and measured[2]<=oldbox[2]-oldbox[0]+.1 and measured[3]<=oldbox[3]-oldbox[1]+.1, f'Refreshed tree label would outgrow frozen shape: {key}'
                    for i,text in enumerate(texts):
                        text.text=lines[i] if i<len(lines) else ''
            width,height=add_tree(graph,width,height,nodes,added,order,org)
        else:
            width,height=add_grouped(svg,graph,width,height,data,classification,oldclassification,nodes,added,org,args.refresh_labels)
        replace_edges(graph,nodes,classification,tree)
        resize(svg,width,height)
        assert all(geometry_signature(next(g for g in graph if g.get('id')==key))==signature for key,signature in retained.items()), 'Surviving node/panel/area geometry changed'
        prepared.append((tree,name,svg,graph,width,height))
    if args.preflight:
        print('Append-only membership, displayed-label, tree-rank and immutable-geometry preflight passed.',flush=True)
        return
    outputs={}
    metrics={}
    for tree,name,svg,graph,width,height in prepared:
        print(f'Routing {name} in {width:.1f}×{height:.1f}; existing node/frame positions preserved.',flush=True)
        areas=[{'id':'global','panels':[{'id':'global','nodeIds':list(nodes)}]}] if tree else classification['areas']
        routing=route_edges(graph,areas,width,height)
        svg.set('data-arrow-geometry',STYLE)
        build.normalize_paint_order(svg)
        report=assert_geometry(svg,data,None if tree else classification)
        outputs[name]=encode(build.layout_data(svg))
        metrics[name]={'nodes':len(nodes),'edges':sum(len(n['needs']) for n in nodes.values()),'width':width,'height':height,'routing':routing,'warnings':''}
        if tree:
            metrics[name]['newLabelSizing']=copy.deepcopy(TREE_LABELS)
        outputs['extension-'+('tree' if tree else 'grouped')+'-audit.json']=encode(report)
        print(f'Geometry audit passed: {name}',flush=True)
    outputs['frozen.json']=encode(build.structure(data))
    date=data['meta']['freezeDate']
    common={'date':date,'reason':args.reason,'nodes':len(nodes),'edges':sum(len(n['needs']) for n in nodes.values())}
    outputs['frozen.lock.json']=encode({**common,'files':{name:digest(outputs[name]) if name in outputs else hashlib.sha256((bp/name).read_bytes()).hexdigest() for name in ('frozen.json','frozen_layout.json','layout_areas.json')}})
    outputs['dependency_tree.lock.json']=encode({**common,'mode':'ungrouped','metrics':metrics['dependency_tree_layout.json'],'files':{name:digest(outputs[name]) for name in ('frozen.json','dependency_tree_layout.json')}})
    args.output_dir.mkdir(parents=True,exist_ok=True)
    for name,text in outputs.items():
        (args.output_dir/name).write_text(text)
    if args.apply:
        for name in ('frozen.json','frozen_layout.json','dependency_tree_layout.json','frozen.lock.json','dependency_tree.lock.json'):
            (bp/name).write_text(outputs[name])
        print('Applied validated frozen candidates. Run ordinary blueprint/build.py to regenerate public outputs.',flush=True)
    else:
        print(f'Staged all validated candidates in {args.output_dir}; repo remains unchanged.',flush=True)

if __name__=='__main__':
    main()
