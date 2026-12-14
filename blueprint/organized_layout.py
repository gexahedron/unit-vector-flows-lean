#!/usr/bin/env python3
"""Arrange the existing proof DAG in fixed, classified panels.

Called only by an explicitly requested freeze or relayout. Ordinary builds
reuse the stored geometry. Panel ranks respect the full DAG, including paths
through other panels. Every link uses the shared snark-atlas bend geometry and
avoids nodes and panel headings.
"""

import copy
import json
import math
import shlex
import subprocess
import textwrap
import xml.etree.ElementTree as ET

NS = "http://www.w3.org/2000/svg"
XLINK = "http://www.w3.org/1999/xlink"
ET.register_namespace("", NS)
ET.register_namespace("xlink", XLINK)
COLORS = {"proved": ("#c8e9ae", "#60953b"), "partial": ("#c4e2f3", "#507e9a"),
          "open": ("#ffffff", "#777777"), "conditional": ("#e5d9f2", "#8a6ba6")}
STATUS = {"proved": "Formalized", "partial": "Partial", "open": "Open", "conditional": "Conditional"}


def quote(value):
    return json.dumps(value, ensure_ascii=False)


def edge_key(group):
    """Graphviz includes visual port names in titles; publish only node IDs."""
    title = group.find(f'{{{NS}}}title')
    source, target = title.text.split('->')
    title.text = source.removesuffix(':s') + '->' + target.removesuffix(':n')
    return title.text


def pale_color(value):
    rgb = [int(value.lstrip("#")[i:i + 2], 16) for i in (0, 2, 4)]
    return "#" + "".join(f"{round(.09 * c + .91 * 255):02x}" for c in rgb)


def label(node):
    lines = textwrap.wrap(node.get("label", node["title"]), 27)
    if node.get("paperResult"):
        lines.insert(0, node["paperLabel"])
    return "\n".join(lines)


def ancestor_sets(nodes):
    """Full mathematical ancestry, used only to constrain visual ranks."""
    lookup = {node['id']: node for node in nodes}
    ancestors, active = {}, set()

    def visit(key):
        if key in ancestors:
            return ancestors[key]
        assert key not in active, f'Dependency cycle: {key}'
        active.add(key)
        result = set(lookup[key]['needs'])
        for dependency in lookup[key]['needs']:
            result.update(visit(dependency))
        active.remove(key)
        ancestors[key] = result
        return result

    for key in lookup:
        visit(key)
    return ancestors


def local_layout(nodes, direction, ancestors):
    ids = {n["id"] for n in nodes}
    lines = ["digraph panel {", f'graph [rankdir={direction},pad=0,nodesep="0.35",ranksep="0.6"];',
             'node [shape=ellipse,fontname="Times-Roman",fontsize=13,margin="0.11,0.06",height=0.36];',
             'edge [color="#8c98a2",arrowsize=0.55,penwidth=0.7,tailport=s,headport=n];']
    for node in nodes:
        shape = ',shape=box,penwidth=2' if node['id'] == 'target' else ''
        lines.append(f'{quote(node["id"])} [label={quote(label(node))}{shape}];')
    for node in nodes:
        for dep in node["needs"]:
            if dep in ids:
                lines.append(f'{quote(dep)} -> {quote(node["id"])};')
        # A dependency may leave this panel and return. Keep that ancestor above
        # its result too; these invisible constraints are not mathematical edges.
        local_ancestors = ancestors[node['id']] & ids
        covered = set().union(*(ancestors[key] for key in local_ancestors))
        nearest = local_ancestors - covered - set(node['needs'])
        for dep in sorted(nearest):
            lines.append(f'{quote(dep)} -> {quote(node["id"])} [style=invis];')
    lines.append("}")
    source = "\n".join(lines)
    output = subprocess.run(["dot", "-Tplain"], input=source, text=True,
                            capture_output=True, check=True).stdout
    result = {"nodes": {}}
    for line in output.splitlines():
        row = shlex.split(line)
        if row[0] == "graph":
            result.update(width=72 * float(row[2]), height=72 * float(row[3]))
        elif row[0] == "node":
            result["nodes"][row[1]] = tuple(72 * float(v) for v in row[2:6])
    result['source'] = source
    return result


def choose_panel_layout(nodes, ancestors):
    """Keep prerequisites above their results in every panel."""
    return local_layout(nodes, "TB", ancestors)


def pack_items(items, target_width, gap=30):
    """Deterministic shelves; input order is explicit reviewable classification order."""
    x = y = row_height = used_width = 0
    for item in items:
        if x and x + item["width"] > target_width:
            y += row_height + gap
            x = row_height = 0
        item["x"], item["y"] = x, y
        x += item["width"] + gap
        row_height = max(row_height, item["height"])
        used_width = max(used_width, x - gap)
    return used_width, y + row_height


def render(data, classification):
    nodes = data["nodes"]
    lookup = {n["id"]: n for n in nodes}
    ancestors = ancestor_sets(nodes)
    areas = copy.deepcopy(classification["areas"])
    declared = [key for area in areas for panel in area["panels"] for key in panel["nodeIds"]]
    assert len(declared) == len(set(declared)) == len(nodes)
    assert set(declared) == set(lookup)
    area_of = {key: a["id"] for a in areas for p in a["panels"] for key in p["nodeIds"]}
    for area in areas:
        for panel in area["panels"]:
            layout = choose_panel_layout([lookup[key] for key in panel["nodeIds"]], ancestors)
            panel["layout"] = layout
            panel["width"] = layout["width"] + 44
            # Leave a routing lane between the heading and top incoming ports.
            panel["height"] = layout["height"] + 88
        count = len(area["panels"])
        cap = 5400 if count >= 7 else 3900 if count >= 3 else 3100
        width, height = pack_items(area["panels"], area.get("panelRowWidth", cap))
        area["width"], area["height"] = width + 60, height + 96
    # Choose a landscape layout close to 1.6 without stretching any local layout.
    options = []
    for cap in range(7800, 13001, 400):
        copied = [dict(a) for a in areas]
        width, height = pack_items(copied, cap, 90)
        ratio = width / height
        score = abs(math.log(ratio / 1.6)) + .07 * (width * height / 50e6)
        options.append((score, copied, width, height))
    _, placed, width, height = min(options, key=lambda x: x[0])
    for area, placed_area in zip(areas, placed):
        area["x"], area["y"] = placed_area["x"] + 160, placed_area["y"] + 160
    # Put the small conclusion under the vertex calculation when that shelf gap is free.
    goal = next((a for a in areas if a['id'] == 'theorem'), None)
    vertex = next((a for a in areas if a['id'] == 'vertex'), None)
    if goal is not None and vertex is not None:
        gx, gy = vertex['x'], vertex['y'] + vertex['height'] + 90
        def collides(other):
            return (gx < other['x'] + other['width'] + 30 and
                    gx + goal['width'] + 30 > other['x'] and
                    gy < other['y'] + other['height'] + 30 and
                    gy + goal['height'] + 30 > other['y'])
        if not any(collides(a) for a in areas if a is not goal):
            goal['x'], goal['y'] = gx, gy
            width = max(a['x'] + a['width'] for a in areas) - 160
            height = max(a['y'] + a['height'] for a in areas) - 160
    width += 320
    height += 320
    positions = {}
    lines = ["digraph blueprint {",
             'graph [layout=neato,notranslate=true,bgcolor="transparent",pad=0,overlap=true,sep="+0",splines=line,outputorder="edgesfirst"];',
             'node [shape=ellipse,style=filled,fontname="Times-Roman",fontsize=13,margin="0.11,0.06",height=0.36,penwidth=1];',
             'edge [color="#929da6",arrowsize=0.55,penwidth=0.7,tailport=s,headport=n];']
    for area in areas:
        for panel in area["panels"]:
            ox = area["x"] + 30 + panel["x"] + 22
            oy = area["y"] + 66 + panel["y"] + 66
            local = panel["layout"]
            for key, (x, y, w, h) in local["nodes"].items():
                px = ox + x
                py = height - (oy + local["height"] - y)
                positions[key] = (px, py)
                node = lookup[key]
                fill, stroke = COLORS[node["status"]]
                attrs = {"id": "node-" + key, "label": label(node), "fillcolor": fill,
                         "color": stroke, "pos": f"{px:.4f},{py:.4f}!", "pin": "true",
                         "width": str(w / 72), "height": str(h / 72), "URL": "#" + key,
                         "tooltip": f'{node["title"]} — {STATUS[node["status"]]} · {node["paperLabel"]}'}
                if key == "target":
                    attrs.update(shape="box", penwidth="2")
                lines.append(quote(key) + " [" + ", ".join(k + "=" + quote(v) for k, v in attrs.items()) + "];")
    for node in nodes:
        for dep in node["needs"]:
            cross = area_of[dep] != area_of[node["id"]]
            attrs = ' [color="#aebbc6",penwidth="0.6"]' if cross else ""
            lines.append(f'{quote(dep)} -> {quote(node["id"])}{attrs};')
    lines.append("}")
    dot = "\n".join(lines) + "\n"
    rendered = subprocess.run(["neato", "-n2", "-Tsvg"], input=dot, text=True,
                              capture_output=True, check=True)
    svg = ET.fromstring(rendered.stdout[rendered.stdout.index("<svg"):])
    svg.set("viewBox", f"0 0 {width:.2f} {height:.2f}")
    svg.set("width", f"{width:.2f}pt")
    svg.set("height", f"{height:.2f}pt")
    graph = svg.find(f"{{{NS}}}g")
    graph.set("transform", f"translate(0 {height:.2f})")
    background = graph.find(f"{{{NS}}}polygon")
    if background is not None:
        graph.remove(background)
    for old in list(graph):
        if old.get('class') == 'edge':
            edge_key(old)
            old.set('opacity','.28')
    insert_at = 1
    for area in areas:
        g = ET.Element(f"{{{NS}}}g", {"class": "proof-area", "id": "area-" + area["id"],
                       "data-area-id": area["id"], "data-area-title": area["title"],
                       "data-area-color": area["color"]})
        ET.SubElement(g, f"{{{NS}}}rect", {"x": str(area["x"]), "y": str(area["y"] - height),
                      "width": str(area["width"]), "height": str(area["height"]),
                      "rx": "22", "fill": pale_color(area["color"]), "stroke": area["color"], "stroke-width": "2"})
        title = ET.SubElement(g, f"{{{NS}}}text", {"x": str(area["x"] + 28),
                              "y": str(area["y"] + 46 - height), "font-family": "Helvetica,Arial,sans-serif",
                              "font-size": "48", "font-weight": "600", "fill": "#253746"})
        title.text = area["title"]
        graph.insert(insert_at, g)
        insert_at += 1
        for panel in area["panels"]:
            px, py = area["x"] + 30 + panel["x"], area["y"] + 66 + panel["y"]
            pg = ET.Element(f"{{{NS}}}g", {"class": "proof-panel", "id": "panel-" + panel["id"]})
            ET.SubElement(pg, f"{{{NS}}}rect", {"x": str(px), "y": str(py - height),
                          "width": str(panel["width"]), "height": str(panel["height"]), "rx": "12",
                          "fill": "#ffffff", "fill-opacity": "0.60", "stroke": "#cbd4dc", "stroke-width": "1"})
            text = ET.SubElement(pg, f"{{{NS}}}text", {"x": str(px + 18), "y": str(py + 26 - height),
                                 "font-family": "Helvetica,Arial,sans-serif", "font-size": "20", "fill": "#41566a"})
            text.text = panel["title"]
            graph.insert(insert_at, pg)
            insert_at += 1
    actual_nodes = {g.get("id", "").removeprefix("node-") for g in graph if g.get("class") == "node"}
    from arrow_geometry import STYLE
    from route_layout import route_edges
    routing = route_edges(graph, areas, width, height)
    svg.set('data-arrow-geometry',STYLE)
    for group in graph:
        if group.get("class") == "node":
            group.set("data-area-id", area_of[group.get("id").removeprefix("node-")])
    actual_edges = {g.find(f"{{{NS}}}title").text for g in graph if g.get("class") == "edge"}
    expected_edges = {dep + "->" + n["id"] for n in nodes for dep in n["needs"]}
    assert actual_nodes == set(lookup)
    assert actual_edges == expected_edges
    return ET.tostring(svg, encoding="unicode") + "\n", dot, {
        "nodes": len(actual_nodes), "edges": len(actual_edges), "width": width, "height": height,
        "areas": [{k: a[k] for k in ("id", "title", "x", "y", "width", "height")} for a in areas],
        "routing": routing, "warnings": rendered.stderr}


def build_svg(data, config):
    """Return the complete fixed geometry for the unchanged mathematical DAG."""
    return render(data, config)[0]
