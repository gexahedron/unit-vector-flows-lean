"""One ungrouped top-down layout of the complete mathematical dependency DAG.

Generation is explicit, never part of ordinary status/evidence builds. Graphviz
chooses node positions only. The existing atlas router replaces every edge and
the independent geometry reader checks the actual result without any frames.
"""

import subprocess
import xml.etree.ElementTree as ET

from arrow_geometry import STYLE
from organized_layout import COLORS, STATUS, ancestor_sets, edge_key, label, local_layout, quote
from route_layout import route_edges

NS = 'http://www.w3.org/2000/svg'
MARGIN = 160


def render(data, positions=None):
    """Return a complete SVG and metrics, without changing mathematical data.

    ``positions`` permits a caller to reuse an already computed exact Graphviz
    result during an explicitly coordinated initial generation. Normal callers
    leave it unset. No area or panel objects are ever drawn.
    """
    nodes = data['nodes']
    lookup = {node['id']: node for node in nodes}
    assert len(lookup) == len(nodes), 'Duplicate mathematical node'
    layout = positions if positions is not None else local_layout(nodes, 'TB', ancestor_sets(nodes))
    assert set(layout['nodes']) == set(lookup), 'Global layout omitted a node'
    width = round(layout['width'] + 2 * MARGIN, 2)
    height = round(layout['height'] + 2 * MARGIN, 2)
    lines = ['digraph dependencies {',
             'graph [layout=neato,notranslate=true,bgcolor="transparent",pad=0,overlap=true,sep="+0",splines=line,outputorder="edgesfirst"];',
             'node [shape=ellipse,style=filled,fontname="Times-Roman",fontsize=13,margin="0.11,0.06",height=0.36,penwidth=1];',
             'edge [color="#8c98a2",arrowsize=0.55,penwidth=0.7,tailport=s,headport=n];']
    for node in nodes:
        key = node['id']
        x, y, w, h = layout['nodes'][key]
        fill, stroke = COLORS[node['status']]
        attrs = {'id': 'node-' + key, 'label': label(node),
                 'fillcolor': fill, 'color': stroke,
                 'pos': f'{MARGIN+x:.4f},{height-(MARGIN+layout["height"]-y):.4f}!',
                 'pin': 'true', 'width': str(w / 72), 'height': str(h / 72),
                 'URL': '#' + key,
                 'tooltip': f'{node["title"]} — {STATUS[node["status"]]} · {node["paperLabel"]}'}
        if key == 'target':
            attrs.update(shape='box', penwidth='2')
        lines.append(quote(key) + ' [' + ', '.join(k + '=' + quote(v) for k, v in attrs.items()) + '];')
    for node in nodes:
        for dep in node['needs']:
            lines.append(f'{quote(dep)} -> {quote(node["id"])};')
    lines.append('}')
    result = subprocess.run(['neato', '-n2', '-Tsvg'], input='\n'.join(lines) + '\n',
                            text=True, capture_output=True, check=True)
    svg = ET.fromstring(result.stdout[result.stdout.index('<svg'):])
    svg.set('viewBox', f'0 0 {width:.2f} {height:.2f}')
    svg.set('width', f'{width:.2f}pt')
    svg.set('height', f'{height:.2f}pt')
    svg.set('data-arrow-geometry', STYLE)
    graph = svg.find(f'{{{NS}}}g')
    graph.set('transform', f'translate(0 {height:.2f})')
    background = graph.find(f'{{{NS}}}polygon')
    if background is not None:
        graph.remove(background)
    for group in graph:
        if group.get('class') == 'edge':
            edge_key(group)
    # This one virtual routing bucket controls edge opacity only. It creates
    # no SVG frame or heading and does not change or classify the proof records.
    routing = route_edges(graph, [{'id': 'global', 'panels': [
        {'id': 'global', 'nodeIds': list(lookup)}]}], width, height)
    actual_nodes = {g.get('id', '').removeprefix('node-') for g in graph if g.get('class') == 'node'}
    actual_edges = {g.find(f'{{{NS}}}title').text for g in graph if g.get('class') == 'edge'}
    expected_edges = {dep + '->' + n['id'] for n in nodes for dep in n['needs']}
    assert actual_nodes == set(lookup) and actual_edges == expected_edges
    assert not any(g.get('class') in ('proof-area', 'proof-panel') for g in graph)
    return svg, {'nodes': len(nodes), 'edges': len(expected_edges),
                 'width': width, 'height': height, 'routing': routing,
                 'warnings': result.stderr}
