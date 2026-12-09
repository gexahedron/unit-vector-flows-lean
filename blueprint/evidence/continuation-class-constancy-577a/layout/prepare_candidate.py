#!/usr/bin/env python3
"""Prepare a bounded blueprint correction without modifying the source checkout.

This program reads the current checkout, preserves every unrelated JSON subtree,
and writes a guarded candidate under --out. It does not assert Lean acceptance or
change the action's status, statement, assumptions, files, or evidence.
Only Python's standard library is needed.
"""
import argparse
import copy
import difflib
import hashlib
import importlib.util
import json
import math
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

TARGET = 'transverse-test-image--continuation-class-local-constancy'
OLD_SOURCE = 'capped-weights--continuation-moving-track-labels'
NEW_SOURCE = 'continuation-regularity'
OLD_NEEDS = ['continuation-analysis--native-local-zeros', 'signed-classes',
             'native-labelled-square', OLD_SOURCE]
NEW_NEEDS = OLD_NEEDS[:-1] + [NEW_SOURCE]
STATEMENT = ('For every required continuation problem and every pair of full chords x, y, '
             'the original labelled class of native K-strips is locally constant on the '
             'index-one fibre of K from x to y with its native topology.')
ASSUMPTIONS = ('Use the required selected comparison problems and retained data '
               'specified in continuation-analysis--end-window-passage.')
EDGES = {
    'edge1198': ('continuation-analysis--native-local-zeros', TARGET),
    'edge1199': ('signed-classes', TARGET),
    'edge1200': ('native-labelled-square', TARGET),
    'edge1201': (NEW_SOURCE, TARGET),
    'edge1203': (TARGET, 'transverse-test-image--continuation-boundary-count'),
}
FILES = ['milestones.json', 'frozen.json', 'frozen_layout.json', 'frozen.lock.json']
READ_FILES = FILES + ['layout_areas.json', 'build.py']
NS = 'http://www.w3.org/2000/svg'
DELTA = (53.30, 227.11)
OLD_CENTRE = (7516.70, -4089.18)
NEW_CENTRE = (7570.00, -3862.07)
REASON = (
    'Bounded continuation-class local-constancy dependency correction: replace the '
    'unneeded broad moving-label prerequisite with the actual retained continuation '
    'regularity prerequisite; keep the original action statement and assumptions. '
    'Move only this target by (+53.30,+227.11) to respect the existing panel order '
    'and reroute its five incident edges. Preserve every other node/edge subtree, '
    'all visual areas and panels, and the original viewport. '
    'This structural preparation does not change or certify the proof status.'
)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def dump(x):
    return json.dumps(x, ensure_ascii=False, indent=2) + '\n'


def walk(x):
    yield x
    for c in x['children']:
        yield from walk(c)


def groups(layout, cls):
    return {x['attributes']['id']: x for x in walk(layout)
            if x['attributes'].get('class') == cls}


def title(group):
    return next(x['text'] for x in group['children'] if x['tag'].endswith('}title'))


def shape(group):
    e = next((x for x in walk(group) if x['tag'].endswith('}ellipse')), None)
    if e is not None:
        a = e['attributes']
        return ('ellipse', *(float(a[k]) for k in ('cx', 'cy', 'rx', 'ry')))
    p = next(x for x in walk(group) if x['tag'].endswith('}polygon'))
    pts = [tuple(map(float, s.split(','))) for s in p['attributes']['points'].split()]
    xs, ys = zip(*pts)
    # The only non-ellipse node in the frozen graph is its rectangular target.
    assert set(pts) <= {(x, y) for x in (min(xs), max(xs)) for y in (min(ys), max(ys))}
    return ('rectangle', (min(xs)+max(xs))/2, (min(ys)+max(ys))/2,
            (max(xs)-min(xs))/2, (max(ys)-min(ys))/2)


def fmt(x):
    return f'{x:.4f}'.rstrip('0').rstrip('.')


def point(p):
    return f'{fmt(p[0])},{fmt(p[1])}'


def add(a, b):
    return (a[0]+b[0], a[1]+b[1])


def sub(a, b):
    return (a[0]-b[0], a[1]-b[1])


def mul(a, t):
    return (a[0]*t, a[1]*t)


def unit(a):
    return mul(a, 1/math.hypot(*a))


def line(a, b):
    v = sub(b, a)
    return (a, add(a, mul(v, 1/3)), add(a, mul(v, 2/3)), b)


def rounded_polyline(points, radius=12):
    """Use cubic quarter-circle corners and cubic representations of lines."""
    segments, current = [], points[0]
    kappa = 4*(math.sqrt(2)-1)/3
    for i in range(1, len(points)-1):
        previous, corner, following = points[i-1:i+2]
        incoming, outgoing = sub(corner, previous), sub(following, corner)
        a, b = unit(incoming), unit(outgoing)
        assert abs(a[0]*b[0] + a[1]*b[1]) < 1e-10
        r = min(radius, math.hypot(*incoming)/3, math.hypot(*outgoing)/3)
        start, end = sub(corner, mul(a, r)), add(corner, mul(b, r))
        if math.hypot(*sub(start, current)) > 1e-10:
            segments.append(line(current, start))
        segments.append((start, add(start, mul(a, r*kappa)),
                         sub(end, mul(b, r*kappa)), end))
        current = end
    if math.hypot(*sub(points[-1], current)) > 1e-10:
        segments.append(line(current, points[-1]))
    return segments


def top_at(s, x):
    _, cx, cy, rx, ry = s
    return (x, cy-ry*math.sqrt(1-((x-cx)/rx)**2))


def arrow(tip, direction):
    direction = unit(direction)
    base = sub(tip, mul(direction, 5.5))
    normal = (-direction[1], direction[0])
    return base, [add(base, mul(normal, 1.925)), tip,
                  sub(base, mul(normal, 1.925)), add(base, mul(normal, 1.925))]


def routes(shapes):
    """Five explicit routes, in the original graph's absolute SVG coordinates."""
    target = shapes[TARGET]
    _, cx, cy, rx, ry = target
    result = {}
    # Native zero chart: leave its left boundary, approach the target's upper right.
    _, sx, sy, srx, _ = shapes[EDGES['edge1198'][0]]
    tip = top_at(target, cx+80)
    c1, c2 = (7970, sy), (7730, -4186.83)
    base, head = arrow(tip, sub(tip, c2))
    result['edge1198'] = ([( (sx-srx, sy), c1, c2, base )], head, tip)
    # Signed classes: use the analysis/discs gutter, then the vertex/edge gutter.
    _, sx, sy, _, sry = shapes['signed-classes']
    tip = top_at(target, cx-40)
    base, head = arrow(tip, (0, 1))
    result['edge1199'] = (rounded_polyline([
        (sx, sy+sry), (sx, -10303), (6440, -10303), (6440, -7506),
        (7138, -7506), (7138, -4038), (cx-40, -4038), base,
    ], radius=12), head, tip)
    # The labelled square leaves its local row through the empty right corridor.
    _, sx, sy, _, sry = shapes['native-labelled-square']
    tip = top_at(target, cx+40)
    base, head = arrow(tip, (0, 1))
    result['edge1200'] = (rounded_polyline([
        (sx, sy+sry), (sx, -8170), (7420, -8170), (7420, -7490),
        (7153, -7490), (7153, -4062), (cx+40, -4062), base,
    ], radius=10), head, tip)
    # Original regularity prerequisite, with ordinary within-panel styling.
    _, sx, sy, srx, _ = shapes[NEW_SOURCE]
    tip = (cx+rx*math.cos(math.pi/6), cy-ry*math.sin(math.pi/6))
    c1, c2 = (8070, sy), (7765, sy)
    bend = (7720, -4028)
    terminal_control = (7700, -3900)
    base, head = arrow(tip, sub(tip, terminal_control))
    result['edge1201'] = ([( (sx-srx, sy), c1, c2, bend ),
                          (bend, (7688, -3984), terminal_control, base)], head, tip)
    # Existing boundary-count consumer, with its complete target ellipse retained.
    _, tx, ty, _, try_ = shapes[EDGES['edge1203'][1]]
    tip = (tx, ty-try_)
    base, head = arrow(tip, (0, 1))
    gap = tip[1]-(cy+ry)
    result['edge1203'] = ([( (cx, cy+ry), (cx, cy+ry+gap*.35),
                            (tx, cy+ry+gap*.7), base )], head, tip)
    return result


def split(c):
    a, b, d, e = c
    ab, bd, de = mul(add(a,b), .5), mul(add(b,d), .5), mul(add(d,e), .5)
    abd, bde = mul(add(ab,bd), .5), mul(add(bd,de), .5)
    mid = mul(add(abd,bde), .5)
    return (a,ab,abd,mid), (mid,bde,de,e)


def segment_hits(c, s, padding=0, depth=0):
    """Conservative subdivision using the cubic Bezier convex-hull property.

    A disjoint control-point rectangle certifies no contact. A contained sample
    certifies contact. Unresolved intervals at the depth limit count as contact.
    """
    kind, cx, cy, rx, ry = s
    rx += padding; ry += padding
    xs, ys = zip(*c)
    xmin,xmax,ymin,ymax = min(xs),max(xs),min(ys),max(ys)
    if xmax < cx-rx or xmin > cx+rx or ymax < cy-ry or ymin > cy+ry:
        return False
    if kind == 'ellipse':
        dx = max(xmin-cx, cx-xmax, 0)/rx
        dy = max(ymin-cy, cy-ymax, 0)/ry
        if dx*dx+dy*dy > 1+1e-12:
            return False
        inside = lambda p: ((p[0]-cx)/rx)**2+((p[1]-cy)/ry)**2 < 1-1e-10
    else:
        inside = lambda p: abs(p[0]-cx)<rx-1e-10 and abs(p[1]-cy)<ry-1e-10
    left, right = split(c)
    if any(inside(p) for p in (c[0], left[-1], c[-1])):
        return True
    if depth >= 24:
        return True
    return segment_hits(left, s, padding, depth+1) or segment_hits(right, s, padding, depth+1)


def parse_path(group):
    """Parse the existing Graphviz M/C-only paths and their translation."""
    transform = group['attributes'].get('transform')
    offset = (0,0)
    if transform:
        m = re.fullmatch(r'translate\(([-.0-9]+)\s+([-.0-9]+)\)', transform)
        assert m, transform
        offset = tuple(map(float,m.groups()))
    path = next(x for x in group['children'] if x['tag'].endswith('}path'))
    d = path['attributes']['d']
    assert re.findall('[A-Za-z]',d) == ['M','C'], d
    nums = list(map(float,re.findall(r'[-+]?(?:\d*\.\d+|\d+)(?:[eE][-+]?\d+)?',d)))
    assert (len(nums)-2)%6 == 0
    current = add(tuple(nums[:2]),offset)
    segments = []
    for i in range(2,len(nums),6):
        points = [add(tuple(nums[j:j+2]),offset) for j in (i,i+2,i+4)]
        segments.append((current,*points))
        current = points[-1]
    return segments


def ancestors(data, key):
    nodes = {n['id']:n for n in data['nodes']}
    visited, active = set(), set()
    def visit(k):
        assert k in nodes, ('missing dependency',k)
        assert k not in active, ('cycle',k)
        if k in visited:
            return
        active.add(k)
        for parent in nodes[k]['needs']:
            visit(parent)
        active.remove(k)
        visited.add(k)
    visit(key)
    return visited


def mask_changed(layout):
    x = copy.deepcopy(layout)
    for g in walk(x):
        gid = g['attributes'].get('id')
        if gid in EDGES or gid == 'node-'+TARGET:
            g.clear(); g.update(tag='masked',attributes={'id':gid},text=None,tail=None,children=[])
    return x


def prepare(repo, out):
    repo, out = repo.resolve(), out.resolve()
    assert not out.is_relative_to(repo), 'Candidate output must be outside the source checkout'
    blueprint = repo/'blueprint'
    original_bytes = {name:(blueprint/name).read_bytes() for name in READ_FILES}
    data = json.loads(original_bytes['milestones.json'])
    frozen = json.loads(original_bytes['frozen.json'])
    layout = json.loads(original_bytes['frozen_layout.json'])
    lock = json.loads(original_bytes['frozen.lock.json'])
    original_data, original_layout = copy.deepcopy(data), copy.deepcopy(layout)
    nodes = {n['id']:n for n in data['nodes']}
    assert len(nodes)==len(data['nodes'])==791
    target = nodes[TARGET]
    assert target['statement']==STATEMENT and target['assumptions']==ASSUMPTIONS
    assert target['needs']==OLD_NEEDS
    assert target['status']=='open', 'Do not overwrite a new status/evidence update'
    original_target = copy.deepcopy(target)
    target['needs'] = NEW_NEEDS.copy()
    ftarget = next(n for n in frozen['nodes'] if n['id']==TARGET)
    assert ftarget['needs']==OLD_NEEDS
    ftarget['needs'] = NEW_NEEDS.copy()

    oldnodes, oldedges = groups(original_layout,'node'), groups(original_layout,'edge')
    newnodes, newedges = groups(layout,'node'), groups(layout,'edge')
    assert len(oldnodes)==791 and len(oldedges)==2332
    assert {gid for gid,g in oldedges.items() if TARGET in title(g).split('->')}==set(EDGES)
    assert shape(oldnodes['node-'+TARGET])==('ellipse',*OLD_CENTRE,115.68,27.32)
    for x in walk(newnodes['node-'+TARGET]):
        a = x['attributes']
        for field, delta in [('cx',DELTA[0]),('cy',DELTA[1]),('x',DELTA[0]),('y',DELTA[1])]:
            if field in a:
                a[field] = f'{float(a[field])+delta:.2f}'
    shapes = {k.removeprefix('node-'):shape(g) for k,g in newnodes.items()}
    assert shapes[TARGET]==('ellipse',*NEW_CENTRE,115.68,27.32)
    route_data = routes(shapes)
    node_hits = []
    for eid,(source,dest) in EDGES.items():
        group = newedges[eid]
        expected_old_source = OLD_SOURCE if eid=='edge1201' else source
        assert title(group)==f'{expected_old_source}->{dest}'
        segments, head, tip = route_data[eid]
        # Round before checking: acceptance is about the serialized geometry.
        segments = [tuple(tuple(float(fmt(v)) for v in p) for p in s) for s in segments]
        head = [tuple(float(fmt(v)) for v in p) for p in head]
        assert all(all(c[i][1] <= c[i+1][1]+1e-8 for i in range(3))
                   for c in segments), ('route is not top-to-bottom',eid)
        for endpoint,key in [(segments[0][0],source),(head[1],dest)]:
            kind,x,y,a,b = shapes[key]
            assert kind=='ellipse'
            assert abs(((endpoint[0]-x)/a)**2+((endpoint[1]-y)/b)**2-1)<1e-5, \
                ('route endpoint does not meet its original ellipse',eid,key,endpoint)
        route_data[eid] = (segments,head,tip)
        d = 'M'+point(segments[0][0])+'C'+' '.join(
            ' '.join(point(p) for p in s[1:]) for s in segments)
        group['attributes'].pop('transform',None)
        local = eid not in ('edge1199','edge1200')
        group['attributes']['opacity'] = '.72' if local else '.28'
        color, width = ('#8c98a2','0.7') if local else ('#aebbc6','0.6')
        for x in group['children']:
            if x['tag'].endswith('}title'):
                x['text'] = f'{source}->{dest}'
            elif x['tag'].endswith('}path'):
                x['attributes'].update(d=d,stroke=color,**{'stroke-width':width})
            elif x['tag'].endswith('}polygon'):
                x['attributes'].update(points=' '.join(map(point,head)),fill=color,
                                       stroke=color,**{'stroke-width':width})
            else:
                raise AssertionError(('unexpected edge child',x['tag']))
        # Check both the curve and arrowhead against every non-incident node.
        for key,s in shapes.items():
            if key in (source,dest):
                continue
            geometry = segments + [line(a,b) for a,b in zip(head,head[1:])]
            if any(segment_hits(c,s,padding=2) for c in geometry):
                node_hits.append((eid,key))
    assert not node_hits, ('new routes contact a node within 2pt',node_hits)

    # The changed ellipse has disjoint bounding boxes with all other node shapes.
    _,cx,cy,rx,ry = shapes[TARGET]
    bbox_overlaps = []
    for key,(_,x,y,a,b) in shapes.items():
        if key != TARGET and abs(cx-x)<rx+a and abs(cy-y)<ry+b:
            bbox_overlaps.append(key)
    assert not bbox_overlaps, bbox_overlaps
    assert mask_changed(original_layout)==mask_changed(layout)
    changed_nodes = [k for k in oldnodes if oldnodes[k]!=newnodes[k]]
    changed_edges = [k for k in oldedges if oldedges[k]!=newedges[k]]
    assert changed_nodes==['node-'+TARGET] and set(changed_edges)==set(EDGES)
    assert {k:v for k,v in original_target.items() if k!='needs'} == {
        k:v for k,v in target.items() if k!='needs'}
    copy_check = copy.deepcopy(data)
    next(n for n in copy_check['nodes'] if n['id']==TARGET)['needs']=OLD_NEEDS
    assert copy_check==original_data
    old_all,new_all = ancestors(original_data,'target'),ancestors(data,'target')
    assert old_all==new_all==set(nodes)
    old_local,new_local = ancestors(original_data,TARGET),ancestors(data,TARGET)
    assert old_local-new_local=={OLD_SOURCE,'continuation-analysis--parameter-data'}
    assert not new_local-old_local
    assert sum(len(n['needs']) for n in data['nodes'])==2332

    # Existing long arrows are deliberately drawn behind nodes throughout the
    # frozen graph. Record any such underpasses at the old/new node locations;
    # this diagnostic never edits an unrelated edge to conceal an underpass.
    old_under, new_under = [], []
    old_shape = shape(oldnodes['node-'+TARGET])
    for eid,g in oldedges.items():
        if eid in EDGES:
            continue
        ss = parse_path(g)
        if any(segment_hits(c,old_shape) for c in ss):
            old_under.append({'id':eid,'title':title(g)})
        if any(segment_hits(c,shapes[TARGET]) for c in ss):
            new_under.append({'id':eid,'title':title(g)})

    candidate = out/'candidate'
    candidate.mkdir(parents=True,exist_ok=True)
    for name,obj in [('milestones.json',data),('frozen.json',frozen),('frozen_layout.json',layout)]:
        (candidate/name).write_text(dump(obj))
    (candidate/'layout_areas.json').write_bytes(original_bytes['layout_areas.json'])
    lock['reason'] = str(lock['reason'])+' '+REASON
    for name in lock['files']:
        assert name in ('frozen.json','frozen_layout.json','layout_areas.json')
        lock['files'][name] = sha((candidate/name).read_bytes())
    (candidate/'frozen.lock.json').write_text(dump(lock))

    # Run the unchanged renderer against isolated copies. No freeze/relayout API.
    spec = importlib.util.spec_from_file_location('current_blueprint_build',blueprint/'build.py')
    build = importlib.util.module_from_spec(spec); spec.loader.exec_module(build)
    build.HERE, build.ROOT = candidate, repo
    assert build.structure(data)==frozen
    build.validate_action_inputs(data)
    svg = build.fixed_graph(data)
    (out/'candidate.svg').write_text(svg)
    baseline = build.layout_element(original_layout)
    (out/'baseline.svg').write_text(ET.tostring(baseline,encoding='unicode')+'\n')
    audit_path = str(data['meta']['sourceAudit'])
    node_digest = build.reviewed_action_digest(target)

    # Compare every changed scalar/container path in a machine-readable list.
    def changes(a,b,path=()):
        if a==b:
            return []
        if isinstance(a,dict) and isinstance(b,dict) and a.keys()==b.keys():
            return sum((changes(a[k],b[k],path+(k,)) for k in a),[])
        if isinstance(a,list) and isinstance(b,list) and len(a)==len(b):
            return sum((changes(x,y,path+(i,)) for i,(x,y) in enumerate(zip(a,b))),[])
        return [{'path':list(path),'before':a,'after':b}]
    change_lists = {}
    for name in FILES:
        change_lists[name] = changes(json.loads(original_bytes[name]),json.loads((candidate/name).read_bytes()))
    (out/'exact-changes.json').write_text(dump(change_lists))
    diff = ''.join(''.join(difflib.unified_diff(
        original_bytes[name].decode().splitlines(True),
        (candidate/name).read_text().splitlines(True),
        fromfile='a/blueprint/'+name,tofile='b/blueprint/'+name)) for name in FILES)
    (out/'candidate.patch').write_text(diff)
    source_head = subprocess.run(['git','rev-parse','HEAD'],cwd=repo,check=True,
                                 capture_output=True,text=True).stdout.strip()
    report = {
        'purpose':'Geometry/dependency candidate only; proof status unchanged; no Lean acceptance asserted.',
        'sourceHead':source_head,
        'sourceFilesSha256':{name:sha(content) for name,content in original_bytes.items()},
        'candidateFilesSha256':{name:sha((candidate/name).read_bytes()) for name in FILES},
        'nodeCount':791,'edgeCount':2332,
        'changedNodes':changed_nodes,'changedEdges':sorted(changed_edges),
        'unchangedNodeSubtrees':790,'unchangedEdgeSubtrees':2327,
        'allOtherLayoutSubtreesUnchanged':True,
        'rootViewportUnchanged':original_layout['attributes']==layout['attributes'],
        'layoutAreasSha256':sha(original_bytes['layout_areas.json']),
        'targetCentreBefore':OLD_CENTRE,'targetCentreAfter':NEW_CENTRE,'targetDelta':DELTA,
        'targetRadiusUnchanged':[115.68,27.32],
        'neighborBoundingBoxGapsPt':{
            'transverse-test-image--continuation-sewing-weight':(cx-rx)-(7331.7+96.05),
            'continuation-maps--zero-dimensional-compactness':(7834.7-114.61)-(cx+rx),
        },
        'placementDecision':'The initial candidate (7629.44,-3980.93) had 8 preserved edge underpasses. A bounded deterministic search of 478 valid nearby points found a slot with 3, matching the original count. The chosen centre aligns with the existing -3862.07 row, keeps 26.57/34.41pt horizontal neighbor gaps, and preserves every other node and edge.',
        'targetStatusUnchanged':target['status'],
        'targetStatementAndAssumptionsUnchanged':True,
        'oldNeeds':OLD_NEEDS,'newNeeds':NEW_NEEDS,
        'finalTargetReachableNodesBefore':len(old_all),'finalTargetReachableNodesAfter':len(new_all),
        'actionAncestorCountBefore':len(old_local),'actionAncestorCountAfter':len(new_local),
        'removedActionAncestors':sorted(old_local-new_local),
        'addedActionAncestors':sorted(new_local-old_local),
        'unchangedRendererFixedGraph':'PASS: frozen hashes, full graph inventory, areas, panels, all same-panel node ordering, edge titles.',
        'unchangedValidateActionInputs':'PASS',
        'dagAndReachability':'PASS',
        'targetNodeBoundingBoxOverlaps':bbox_overlaps,
        'newRouteNodeCollisionsWithin2Pt':node_hits,
        'newRouteTopToBottomMonotonicity':'PASS: every cubic control polygon has nondecreasing y.',
        'newRouteEndpointAttachment':'PASS: every source start and target arrow tip lies on its original ellipse within 1e-5 normalized squared-radius tolerance after serialization.',
        'nodeCollisionMethod':'Cubic Bezier convex-hull subdivision against all 791 original node shapes; arrowhead sides included; non-incident ellipse radii enlarged by 2pt; unresolved intervals rejected.',
        'preservedEdgeUnderpassesAtOldPosition':old_under,
        'preservedEdgeUnderpassesAtNewPosition':new_under,
        'sourceAuditUpdateNeeded':{'path':audit_path,'target':TARGET,'nodeSha256ForUnchangedOpenStatus':node_digest,
            'note':'The final integrator must supply reviewed proof sources and status after actual compiler/evidence acceptance, then recompute reviewed_action_digest. This candidate deliberately does not alter the audit or claim acceptance.'},
        'exactChangedJsonPaths':{name:len(xs) for name,xs in change_lists.items()},
        'normalFullBuildNotRun':'Only the unchanged fixed_graph/validate_action_inputs were run on temporary copies. The actual source-audit/evidence update and normal blueprint/build.py run belong to final integration after compiler acceptance.',
    }
    (out/'report.json').write_text(dump(report))
    for name,b in original_bytes.items():
        assert (blueprint/name).read_bytes()==b, ('source mutated during preparation',name)
    print(dump({key:report[key] for key in [
        'sourceHead','nodeCount','edgeCount','changedNodes','changedEdges',
        'unchangedNodeSubtrees','unchangedEdgeSubtrees','targetCentreAfter',
        'neighborBoundingBoxGapsPt','unchangedRendererFixedGraph',
        'newRouteNodeCollisionsWithin2Pt','exactChangedJsonPaths']}))
    print('Preserved edge underpasses at old/new position:',len(old_under),len(new_under))


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    prepare(args.repo,args.out)
