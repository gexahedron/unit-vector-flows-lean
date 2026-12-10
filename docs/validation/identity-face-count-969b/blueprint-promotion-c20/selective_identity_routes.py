"""Preserve every unrelated saved atlas route during the one-action revision.

Replay the unchanged baseline router on a copy and capture its raw spines only
after requiring exact saved path and arrowhead equality. Reserve those exact
unaffected spines in the unchanged Router, then route only the new incoming
edges. No routing or geometry source file is modified.
"""
import copy
import hashlib
import json
import re
import sys
import xml.etree.ElementTree as ET

NS = '{http://www.w3.org/2000/svg}'


def element(data):
    out = ET.Element(data['tag'], data['attributes'])
    out.text, out.tail = data['text'], data['tail']
    out.extend(element(child) for child in data['children'])
    return out


def data(node):
    return {'tag':node.tag, 'attributes':dict(node.attrib), 'text':node.text,
        'tail':node.tail, 'children':[data(child) for child in node]}


def edge_map(graph):
    return {group.find(NS+'title').text:group for group in graph
        if group.get('class') == 'edge'}


def route_signature(group):
    return (group.find(NS+'path').get('d'), group.find(NS+'polygon').get('points'))


def reroute(layout, old_layout, classification, changed_names, blueprint_dir):
    sys.path.insert(0,str(blueprint_dir))
    import route_layout
    original_router, original_path = route_layout.Router, route_layout.path_d
    old_svg = element(old_layout)
    old_graph = old_svg.find(NS+'g')
    height_match = re.fullmatch(r'translate\(0 ([\d.]+)\)',old_graph.get('transform',''))
    assert height_match, 'Unexpected exact baseline graph transform'
    height = float(height_match.group(1))
    width = float(old_svg.get('viewBox').split()[2])
    old_edges = edge_map(old_graph)
    captured = []

    def capture(points, y_offset=0):
        captured.append(copy.deepcopy(points))
        return original_path(points,y_offset=y_offset)

    replay = copy.deepcopy(old_graph)
    print('Replaying exact current baseline atlas routes on an isolated copy.',flush=True)
    route_layout.path_d = capture
    try:
        baseline_report = route_layout.route_edges(replay,classification['areas'],width,height)
    finally:
        route_layout.path_d = original_path
    replay_edges = edge_map(replay)
    assert list(replay_edges) == list(old_edges)
    assert len(captured) == len(old_edges)
    for key in old_edges:
        assert route_signature(replay_edges[key]) == route_signature(old_edges[key]), ('Baseline route replay drift',key)
    assert [data(g) for g in replay if g.get('class') != 'edge'] == [data(g) for g in old_graph if g.get('class') != 'edge']
    spines = dict(zip(old_edges,captured))

    svg = element(layout)
    graph = svg.find(NS+'g')
    assert graph.get('transform') == old_graph.get('transform')
    assert svg.get('viewBox') == old_svg.get('viewBox')
    current_edges = edge_map(graph)
    changed = set(changed_names)
    assert changed <= current_edges.keys()
    preserved = set(current_edges)-changed
    assert preserved <= old_edges.keys()
    for key in preserved:
        assert data(current_edges[key]) == data(old_edges[key]), ('Unrelated route changed before selective routing',key)

    class ReservedRouter(original_router):
        def __init__(self,width,height,obstacles):
            super().__init__(width,height,obstacles)
            for key in old_edges:
                if key in preserved:
                    self.reserve(spines[key])

    selected = copy.deepcopy(graph)
    for group in list(selected):
        if group.get('class') == 'edge' and group.find(NS+'title').text not in changed:
            selected.remove(group)
    assert set(edge_map(selected)) == changed
    route_layout.Router = ReservedRouter
    try:
        new_report = route_layout.route_edges(selected,classification['areas'],width,height)
    finally:
        route_layout.Router = original_router
    assert route_layout.Router is original_router and route_layout.path_d is original_path
    replacement = edge_map(selected)
    for i,group in enumerate(list(graph)):
        if group.get('class') == 'edge':
            key = group.find(NS+'title').text
            if key in changed:
                graph.remove(group)
                graph.insert(i,replacement[key])
    final_edges = edge_map(graph)
    assert all(data(final_edges[key]) == data(old_edges[key]) for key in preserved)
    assert [data(g) for g in graph if g.get('class') != 'edge'] == [data(g) for g in element(layout).find(NS+'g') if g.get('class') != 'edge']
    return data(svg), {
        'method':'Exact unchanged-router baseline replay; reserve every unaffected captured raw spine; route only incident edges using unchanged Router/path_d.',
        'baselineReplay':baseline_report, 'baselinePathAndArrowheadEquality':True,
        'reservedUnchangedRoutes':len(preserved), 'reroutedEdges':sorted(changed),
        'selectiveRouteResult':new_report,
        'capturedSpinesSha256':hashlib.sha256(json.dumps(spines,sort_keys=True).encode()).hexdigest(),
        'commonRoutingCodeModified':False, 'geometryGateStillRequired':True}
