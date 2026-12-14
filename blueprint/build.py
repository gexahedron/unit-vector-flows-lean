#!/usr/bin/env python3
"""Build the offline, curated paper blueprint. This does not run Lean."""

import datetime
import argparse
import hashlib
from html import escape
import json
import re
import subprocess
import textwrap
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
from urllib.parse import urlsplit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
COLORS = {
    "proved": ("#c8e9ae", "#60953b"),
    "partial": ("#c4e2f3", "#507e9a"),
    "open": ("#ffffff", "#777777"),
    "conditional": ("#e5d9f2", "#8a6ba6"),
}
STATUS_NAMES = {
    "proved": "Formalized", "partial": "Partial",
    "open": "Open", "conditional": "Conditional",
}
SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"
ET.register_namespace("", SVG_NS)
ET.register_namespace("xlink", XLINK_NS)


EDITIONS = {'v1': '_v1', 'v1.5': '_v1_5', 'v2': ''}


def edition_file(edition, name):
    """Keep the original v2 URLs and isolate every edition's files and locks."""
    stem, extension = name.rsplit('.', 1)
    return f'{stem}{EDITIONS[edition]}.{extension}'


def artifact(data, name):
    return edition_file(data['meta'].get('edition', 'v2'), name)


def dependency_graph(data):
    area_file = HERE / artifact(data, 'layout_areas.json')
    if area_file.exists():
        from organized_layout import build_svg
        return build_svg(data, json.loads(area_file.read_text()))
    quote = lambda value: json.dumps(value, ensure_ascii=False)
    lines = [
        'digraph blueprint {',
        'graph [rankdir=TB, bgcolor="transparent", pad="0.15", nodesep="0.22", ranksep="0.5", outputorder="edgesfirst"];',
        'node [shape=ellipse, style=filled, fontname="Times-Roman", fontsize=13, margin="0.11,0.06", height=0.36, penwidth=1];',
        'edge [color="#999999", arrowsize=0.55, penwidth=0.7];',
    ]
    for node in data["nodes"]:
        fill, stroke = COLORS[node["status"]]
        label = "\n".join(textwrap.wrap(node.get("label", node["title"]), 27))
        tooltip = f'{node["title"]} — {STATUS_NAMES[node["status"]]} · {node["paperLabel"]}'
        attrs = {
            "id": f'node-{node["id"]}', "label": label,
            "fillcolor": fill, "color": stroke,
            "URL": f'#{node["id"]}', "tooltip": tooltip,
        }
        if node["id"] == "target":
            attrs["penwidth"] = "2"
            attrs["shape"] = "box"
        lines.append(f'{quote(node["id"])} [' + ", ".join(f'{key}={quote(value)}' for key, value in attrs.items()) + '];')
    for node in data["nodes"]:
        for dependency in node["needs"]:
            lines.append(f'{quote(dependency)} -> {quote(node["id"])};')
    lines.append('}')
    dot = "\n".join(lines) + "\n"
    (HERE / artifact(data, 'dependency_graph.dot')).write_text(dot)
    svg = subprocess.run(["dot", "-Tsvg"], input=dot, text=True,
                         capture_output=True, check=True).stdout
    svg = svg[svg.index("<svg"):]
    return svg


def structure(data):
    """Fields that cannot change during ordinary status/evidence maintenance."""
    return {
        'groups': data['meta']['groups'],
        'nodes': [{key: node[key] for key in ('id', 'title', 'group', 'needs')}
                  for node in data['nodes']],
    }


def layout_data(element):
    """Store the locked vector layout as data, not as a second published SVG."""
    return {
        "tag": element.tag,
        "attributes": element.attrib,
        "text": element.text,
        "tail": element.tail,
        "children": [layout_data(child) for child in element],
    }


def layout_element(data):
    element = ET.Element(data["tag"], data["attributes"])
    element.text, element.tail = data["text"], data["tail"]
    element.extend(layout_element(child) for child in data["children"])
    return element


def rerouted_frozen_graph(data, tree=False):
    """Change arrow paths only, retaining the exact saved scene geometry."""
    lock_name = artifact(data, 'dependency_tree.lock.json') if tree else artifact(data, 'frozen.lock.json')
    layout_name = artifact(data, 'dependency_tree_layout.json') if tree else artifact(data, 'frozen_layout.json')
    lock = json.loads((HERE / lock_name).read_text())
    for name,digest in lock['files'].items():
        assert hashlib.sha256((HERE/name).read_bytes()).hexdigest() == digest, \
            f'Frozen blueprint changed: {name}'
    assert structure(data) == json.loads((HERE/artifact(data, 'frozen.json')).read_text()), \
        'A route-only change cannot change the mathematical structure'
    svg = layout_element(json.loads((HERE/layout_name).read_text()))
    graph = svg.find(f'{{{SVG_NS}}}g')
    transform = re.fullmatch(r'translate\(0 ([\d.]+)\)',graph.get('transform',''))
    assert transform, 'Unexpected frozen graph transform'
    # The viewBox is rounded for presentation; use the exact saved translation
    # to retain attachment to the immutable node boundaries.
    height = float(transform.group(1))
    width = float(svg.get('viewBox').split()[2])
    before = [layout_data(g) for g in graph if g.get('class') != 'edge']
    from route_layout import route_edges
    if tree:
        # Match the single opacity group used by global_tree.render.
        areas = [{'panels': [{'id': 'global', 'nodeIds': [n['id'] for n in data['nodes']]}]}]
    else:
        areas = json.loads((HERE/artifact(data, 'layout_areas.json')).read_text())['areas']
    routing = route_edges(graph, areas, width, height)
    assert before == [layout_data(g) for g in graph if g.get('class') != 'edge'], \
        'A route-only change moved a node, panel or area'
    return svg, routing


def freeze(data, reason, routes_only=False):
    """Explicit structural revision, used only for a user-authorized refreeze."""
    assert reason.strip(), 'Record the explicit user request authorizing this freeze'
    if routes_only:
        from geometry import assert_geometry
        svg, _ = rerouted_frozen_graph(data)
        tree_svg, routing = rerouted_frozen_graph(data, tree=True)
        assert_geometry(tree_svg, data)
    else:
        svg = ET.fromstring(dependency_graph(data))
    area_file = HERE / artifact(data, 'layout_areas.json')
    if area_file.exists():
        from geometry import assert_geometry
        assert_geometry(svg, data, json.loads(area_file.read_text()))
    # Validate both candidates before replacing any frozen files.
    if routes_only:
        name = artifact(data, 'dependency_tree_layout.json')
        old_tree = json.loads((HERE / name).read_text())
        if layout_data(tree_svg) != old_tree:
            metrics = json.loads((HERE / artifact(data, 'dependency_tree.lock.json')).read_text())['metrics']
            metrics['width'], metrics['height'] = map(float, tree_svg.get('viewBox').split()[2:])
            metrics['routing'] = routing
            save_tree_layout(data, reason, tree_svg, metrics)
    else:
        (HERE / artifact(data, 'frozen.json')).write_text(json.dumps(structure(data), ensure_ascii=False, indent=2) + '\n')
    layout = layout_data(svg)
    (HERE / artifact(data, 'frozen_layout.json')).write_text(json.dumps(layout, ensure_ascii=False, indent=2) + '\n')
    lock = dict(date=data['meta']['freezeDate'], reason=reason,
                nodes=len(data['nodes']), edges=sum(len(n['needs']) for n in data['nodes']),
                files={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest()
                       for name in (artifact(data, 'frozen.json'),artifact(data, 'frozen_layout.json'),artifact(data, 'layout_areas.json'))
                       if (HERE/name).exists()})
    (HERE / artifact(data, 'frozen.lock.json')).write_text(json.dumps(lock, indent=2) + '\n')


def refresh_tree_layout(data, reason):
    """Explicitly generate the alternate layout, retaining grouped geometry."""
    assert reason.strip(), 'Record the user request authorizing the global layout'
    assert structure(data) == json.loads((HERE / artifact(data, 'frozen.json')).read_text()), \
        'Generating another view cannot change the mathematical structure'
    from global_tree import render
    from geometry import assert_geometry
    svg, metrics = render(data)
    assert_geometry(svg, data)
    save_tree_layout(data, reason, svg, metrics)


def save_tree_layout(data, reason, svg, metrics):
    name = artifact(data, 'dependency_tree_layout.json')
    (HERE / name).write_text(json.dumps(layout_data(svg), ensure_ascii=False, indent=2) + '\n')
    lock = dict(date=data['meta']['freezeDate'], reason=reason,
                nodes=len(data['nodes']), edges=sum(len(n['needs']) for n in data['nodes']),
                mode='ungrouped', metrics=metrics,
                files={p:hashlib.sha256((HERE/p).read_bytes()).hexdigest()
                       for p in (artifact(data, 'frozen.json'), name)})
    (HERE / artifact(data, 'dependency_tree.lock.json')).write_text(json.dumps(lock, indent=2) + '\n')


def open_with_formalized_inputs(node, nodes):
    return node['status'] == 'open' and all(nodes[key]['status'] == 'proved'
                                          for key in node['needs'])


def normalize_paint_order(svg):
    """Paint backgrounds first, arrows next and nodes last, without moving them."""
    graph = svg.find(f'{{{SVG_NS}}}g')
    assert graph is not None, 'Missing SVG graph'
    def layer(child):
        roles = child.get('class', '').split()
        return 2 if 'node' in roles else 1 if 'edge' in roles else 0
    # Python's stable sort retains order within each layer and reuses the
    # original objects: coordinates, labels, links and saved paths stay exact.
    graph[:] = sorted(graph, key=layer)


def fixed_graph(data, view='grouped'):
    """Render the locked layout data with current status styling."""
    assert view in ('grouped', 'tree'), 'Unknown blueprint view'
    tree = view == 'tree'
    lock_name = artifact(data, 'dependency_tree.lock.json') if tree else artifact(data, 'frozen.lock.json')
    layout_name = artifact(data, 'dependency_tree_layout.json') if tree else artifact(data, 'frozen_layout.json')
    assert (HERE / lock_name).exists(), \
        'Missing dependency-tree cache; generate it explicitly with --refresh-tree-layout USER_REQUEST'
    lock = json.loads((HERE / lock_name).read_text())
    for name, digest in lock["files"].items():
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, \
            f"Frozen blueprint changed: {name}"
    inventory = json.loads((HERE / artifact(data, 'frozen.json')).read_text())
    assert structure(data) == inventory, \
        'Frozen structure changed. Ordinary updates may change statuses/evidence only; a structural revision requires an explicit user-authorized refreeze.'
    frozen = {node["id"]: node for node in inventory["nodes"]}
    assert len(frozen) == len(inventory["nodes"]) == lock["nodes"]
    assert sum(len(node["needs"]) for node in frozen.values()) == lock["edges"]
    live = {node["id"]: node for node in data["nodes"]}
    svg = layout_element(json.loads((HERE / layout_name).read_text()))
    groups = svg.findall(f".//{{{SVG_NS}}}g")
    svg_nodes = {group.attrib["id"].removeprefix("node-"): group
                 for group in groups if group.get("class") == "node"}
    assert svg_nodes.keys() == frozen.keys(), "Frozen SVG node mismatch"
    area_file = HERE / artifact(data, 'layout_areas.json')
    if tree:
        assert not any(g.get('class') in ('proof-area', 'proof-panel') for g in groups), \
            'The ungrouped view must contain no area or panel frames'
    elif area_file.exists():
        areas = json.loads(area_file.read_text())['areas']
        memberships = [(key, area['id']) for area in areas
                       for panel in area['panels'] for key in panel['nodeIds']]
        assert len(memberships) == len(set(key for key, _ in memberships)) == len(live), \
            'Every active node needs exactly one visual area'
        assert set(key for key, _ in memberships) == live.keys(), 'Visual area inventory changed'
        for key, area_id in memberships:
            assert svg_nodes[key].get('data-area-id') == area_id, f'Wrong visual area: {key}'
        area_of = dict(memberships)
        panel_of = {key: panel['id'] for area in areas for panel in area['panels']
                    for key in panel['nodeIds']}
        def node_y(key):
            node = svg_nodes[key]
            ellipse = node.find(f'.//{{{SVG_NS}}}ellipse')
            if ellipse is not None:
                return float(ellipse.get('cy'))
            polygon = node.find(f'.//{{{SVG_NS}}}polygon')
            ys = [float(point.split(',')[1]) for point in polygon.get('points').split()]
            return (min(ys) + max(ys)) / 2
        for group in groups:
            if group.get('class') != 'edge':
                continue
            source, target = group.find(f'{{{SVG_NS}}}title').text.split('->')
            if panel_of[source] == panel_of[target]:
                assert node_y(source) < node_y(target), \
                    f'Panel dependency must run top-to-bottom: {source} -> {target}'
            group.set('data-cross-area', str(area_of[source] != area_of[target]).lower())
            group.set('data-cross-panel', str(panel_of[source] != panel_of[target]).lower())
        area_groups = {group.get('data-area-id'): group for group in groups
                       if group.get('class') == 'proof-area'}
        assert area_groups.keys() == {area['id'] for area in areas}, 'Frozen visual areas changed'
        panels = {panel['id']: panel for area in areas for panel in area['panels']}
        panel_groups = {group.get('id').removeprefix('panel-'): group for group in groups
                        if group.get('class') == 'proof-panel'}
        assert panel_groups.keys() == panels.keys(), 'Frozen visual panels changed'
        for key, panel in panels.items():
            complete = bool(panel['nodeIds']) and all(live[node_id]['status'] == 'proved'
                                                     for node_id in panel['nodeIds'])
            panel_groups[key].set('data-complete', str(complete).lower())
    edges = {group.find(f"{{{SVG_NS}}}title").text
             for group in groups if group.get("class") == "edge"}
    expected_edges = {f'{dep}->{node["id"]}'
                      for node in frozen.values() for dep in node["needs"]}
    assert edges == expected_edges, "Frozen SVG edge mismatch"
    for key, group in svg_nodes.items():
        node = live[key]
        if node.get('paperResult'):
            number = group.find(f'.//{{{SVG_NS}}}text')
            assert number is not None and number.text == node['paperLabel'], \
                f'Frozen paper number differs from the action: {key}'
            number.set('font-weight', 'bold')
            number.set('fill', '#203951')
        fill, stroke = COLORS[node["status"]]
        inputs_formalized = open_with_formalized_inputs(node, live)
        group.set('data-inputs-formalized', str(inputs_formalized).lower())
        for tag in ("ellipse", "polygon", "path"):
            for shape in group.iter(f"{{{SVG_NS}}}{tag}"):
                shape.set("fill", fill)
                shape.set("stroke", '#263341' if inputs_formalized else stroke)
                shape.set('stroke-width', '3' if inputs_formalized else '2' if key == 'target' else '1')
                shape.attrib.pop('vector-effect', None)
        for link in group.iter(f"{{{SVG_NS}}}a"):
            link.set(f"{{{XLINK_NS}}}title",
                     f'{node["title"]} — {STATUS_NAMES[node["status"]]} · {node["paperLabel"]}' +
                     (' · All inputs Formalized' if inputs_formalized else ''))
    normalize_paint_order(svg)
    rendered = ET.tostring(svg, encoding="unicode") + "\n"
    if tree or area_file.exists():
        from geometry import assert_geometry
        report = assert_geometry(svg, data, None if tree else json.loads(area_file.read_text()))
        svg_name = artifact(data, 'dependency_tree.svg') if tree else artifact(data, 'dependency_graph.svg')
        report['files'] = {
            artifact(data, 'milestones.json'): hashlib.sha256((HERE / artifact(data, 'milestones.json')).read_bytes()).hexdigest(),
            layout_name: hashlib.sha256((HERE / layout_name).read_bytes()).hexdigest(),
            svg_name: hashlib.sha256(rendered.encode()).hexdigest(),
        }
        if not tree:
            report['files'][artifact(data, 'layout_areas.json')] = hashlib.sha256(area_file.read_bytes()).hexdigest()
        report_name = artifact(data, 'tree-layout-audit.json') if tree else artifact(data, 'layout-audit.json')
        (HERE / report_name).write_text(json.dumps(report, indent=2) + '\n')
    return rendered


def view_links(view, data):
    return '\n'.join(
        f'<a class="view-option" href="{artifact(data, path)}"' +
        (' aria-current="page"' if view == key else '') + f'>{label}</a>'
        for key, path, label in (('grouped', 'index.html', 'Grouped'),
                                 ('tree', 'dependency-tree.html', 'Dependency tree')))


def write_page(template, data, svg, view='grouped'):
    layout_name = "dependency_tree_layout.json" if view == "tree" else "frozen_layout.json"
    layout_key = hashlib.sha256((HERE / artifact(data, layout_name)).read_bytes()).hexdigest()[:16]
    payload_data = dict(data, meta=dict(data["meta"], viewLayout=layout_key))
    payload = json.dumps(payload_data, ensure_ascii=False).replace("<", "\\u003c")
    status_counts = Counter(node["status"] for node in data["nodes"])
    edition = data['meta'].get('edition', 'v2')

    def legend_entry(status, label, count):
        content = f'<i class="key {status}"></i>{label} ({count})'
        if edition != 'v2':
            return f'    <button type="button" data-status="{status}" aria-haspopup="dialog">{content}</button>'
        return f'    <span>{content}</span>'

    legend = "\n".join(legend_entry(status, label, status_counts[status])
                       for status, label in STATUS_NAMES.items() if status_counts[status])
    nodes = {node['id']: node for node in data['nodes']}
    input_count = sum(open_with_formalized_inputs(node, nodes) for node in data['nodes'])
    if input_count:
        legend += '\n' + legend_entry('inputs-formalized', 'Open with formalized inputs', input_count)
    basename = 'index.html' if view == 'grouped' else 'dependency-tree.html'
    switch = ''.join(
        f'<a class="edition" href="{edition_file(other, basename)}" title="Open the {other} proof">{other}</a>'
        for other in EDITIONS if other != edition)
    page = template.replace("/*BLUEPRINT_DATA*/", payload)
    page = page.replace('<!--BLUEPRINT_EDITION-->', switch)
    if edition != 'v2':
        page = page.replace('Jain’s first conjecture</title>', f'Jain’s first conjecture · {edition}</title>')
    page = page.replace("<!--BLUEPRINT_DAG-->", svg)
    page = page.replace("<!--BLUEPRINT_LEGEND-->", legend)
    page = page.replace('<!--BLUEPRINT_VIEWS-->', view_links(view, data))
    page_name, svg_name = (('index.html', 'dependency_graph.svg') if view == 'grouped'
                          else ('dependency-tree.html', 'dependency_tree.svg'))
    (HERE / artifact(data, page_name)).write_text(page)
    (HERE / artifact(data, svg_name)).write_text(svg)


def preserved_routes(data):
    """Keep the displayed graph on the reviewed route and retain every old record."""
    if data['meta'].get('atomicPlan'):
        return preserved_atomic_routes(data)
    manifest = json.loads((HERE / "pruning/manifest.json").read_text())
    for name, digest in manifest["before"].items():
        assert hashlib.sha256((HERE / "pruning" / name).read_bytes()).hexdigest() == digest, \
            f"Pre-pruning catalogue changed: {name}"
    catalogue = json.loads((HERE / "pruning/catalogue.json").read_text())
    original = {node["id"]: node for node in catalogue["nodes"]}
    baseline = json.loads((HERE / "pruning/before-milestones.json").read_text())
    assert {node["id"] for node in baseline["nodes"]} <= original.keys(), \
        "The pruning catalogue lost a pre-existing milestone"
    assert len(original) == len(catalogue["nodes"]), "Duplicate catalogue node"
    archive = json.loads((HERE / "archived.json").read_text())
    retired = {node["id"]: node for node in archive["nodes"]}
    live = {node["id"]: node for node in data["nodes"]}
    assert len(retired) == len(archive["nodes"]), "Duplicate archived node"
    assert not live.keys() & retired.keys(), "A node is both active and archived"
    assert live.keys() | retired.keys() == original.keys(), "Pruning lost a node"
    decisions = json.loads((HERE / "pruning/decisions.json").read_text())["nodes"]
    assert decisions.keys() == original.keys(), "Every retained/archived node needs a reason"
    for key, node in live.items():
        assert decisions[key]["action"] == "keep" and decisions[key]["reason"]
        assert node["needs"] == decisions[key]["needs"], f"Unreviewed dependencies: {key}"
    for key, node in retired.items():
        assert decisions[key]["action"] == "archive" and decisions[key]["reason"]
        assert node["archiveReason"] == decisions[key]["reason"]
        assert {field: node[field] for field in original[key]} == original[key], \
            f"Archived statement/evidence changed: {key}"
        for name in node["files"]:
            path = (ROOT / name).resolve()
            assert path.is_relative_to(ROOT) and path.is_file(), f"Archived source lost: {name}"
    required = set()

    def require(key):
        assert key in live, f"Current proof refers to archived/missing node: {key}"
        if key in required:
            return
        required.add(key)
        for dependency in live[key]["needs"]:
            require(dependency)

    require(data["meta"]["proofRoot"])
    assert required == live.keys(), "The current diagram contains nodes outside the final proof"
    aliases = catalogue["meta"].get("aliases", {})
    data["meta"]["archivedView"] = dict(path="archived.html", ids=list(retired),
        aliases=[key for key, targets in aliases.items() if not set(targets) & live.keys()])
    return archive


def preserved_atomic_routes(data):
    """Validate the single-action graph without deleting its bundled ancestry."""
    directory = HERE / 'atomic'
    manifest = json.loads((directory / 'manifest.json').read_text())
    for name, digest in manifest['preserved'].items():
        path = (HERE / name).resolve()
        assert path.is_relative_to(HERE) and path.is_file()
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, \
            f'Preserved blueprint history changed: {name}'
    baseline = json.loads((directory / 'before-milestones.json').read_text())
    assert not baseline['meta'].get('atomicPlan')
    archive = preserved_routes(baseline)
    for node in baseline['nodes']:
        for name in node['files']:
            path = (ROOT / name).resolve()
            assert path.is_relative_to(ROOT) and path.is_file(), f'Original bundled source lost: {name}'
    catalogue = json.loads((directory / 'catalogue.json').read_text())
    candidates = {node['id']: node for node in catalogue['nodes']}
    assert len(candidates) == len(catalogue['nodes']), 'Duplicate action in atomic catalogue'
    legacy = {node['id'] for node in baseline['nodes']}
    coverage = json.loads((directory / 'coverage.json').read_text())
    assert set(coverage['nodes']) == legacy, 'Every bundled record needs a preservation/decomposition decision'
    for node in baseline['nodes']:
        original_digest = hashlib.sha256(json.dumps(node, ensure_ascii=False, sort_keys=True).encode()).hexdigest()
        assert coverage['nodes'][node['id']]['originalSha256'] == original_digest, \
            f'Original bundled record lost or changed: {node["id"]}'
    decisions = json.loads((directory / 'decisions.json').read_text())['nodes']
    assert set(decisions) == set(candidates), 'Every candidate action needs a relevance decision'
    live = {node['id']: node for node in data['nodes']}
    assert len(live) == len(data['nodes']) and set(live) <= set(candidates)
    for key, node in candidates.items():
        assert node['legacyId'] in legacy
        assert node['status'] in {'proved', 'open', 'conditional'}, f'Bundled progress status: {key}'
        assert isinstance(node['statement'], str) and node['statement'].strip()
        assert not set(node) & {'done', 'partial', 'todo', 'scopeNote', 'summary'}, \
            f'Bundled work list in action: {key}'
        assert decisions[key]['reason'], f'Missing proof-relevance reason: {key}'
        if key in live:
            assert node == live[key], f'Unreviewed action change: {key}'
            assert decisions[key]['action'] == 'keep'
        else:
            assert decisions[key]['action'] == 'preserve-only'
        for name in node['files']:
            path = (ROOT / name).resolve()
            assert path.is_relative_to(ROOT) and path.is_file(), f'Preserved action source lost: {name}'
    # A source library can remain useful after its action leaves the diagram.
    # Keep every recorded source, and pin the explicitly current snapshot.
    for packet in catalogue.get('sourceEvidence', {}).values():
        seen_sources = set()
        for record in packet.get('records', []):
            name = record['path']
            assert name not in seen_sources, f'Duplicate recorded source: {name}'
            seen_sources.add(name)
            path = (ROOT / name).resolve()
            assert path.is_relative_to(ROOT) and path.is_file(), f'Preserved library source lost: {name}'
            assert re.fullmatch(r'[0-9a-f]{64}', record['sourceSha256'])
            if packet.get('current'):
                assert hashlib.sha256(path.read_bytes()).hexdigest() == record['sourceSha256'], \
                    f'Current reviewed source changed: {name}'
                assert set(record.get('activeSupport', [])) <= live.keys(), \
                    f'Source refers to a pruned action: {name}'
    required = set()

    def require(key):
        assert key in live, f'Full proof refers to a pruned/missing action: {key}'
        if key not in required:
            required.add(key)
            for dependency in live[key]['needs']:
                require(dependency)

    require(data['meta']['proofRoot'])
    assert required == set(live), 'Unneeded actions remain outside the full-proof prerequisite closure'
    data['meta']['archivedView'] = baseline['meta']['archivedView']
    data['meta']['bundledView'] = {'path': 'bundled.html', 'ids': sorted(legacy - set(live))}
    return archive


def write_bundled_history(data):
    """Keep the original multi-claim cards available outside the active diagram."""
    baseline = json.loads((HERE / 'atomic/before-milestones.json').read_text())
    references = json.loads((HERE / 'atomic/before-math-references.json').read_text())
    payload = {
        'nodes': baseline['nodes'], 'active': [],
        'recordPath': 'bundled.html',
        'otherRecords': [dict(id=node['id'], title=node['title'], path='archived.html')
                         for node in json.loads((HERE / 'archived.json').read_text())['nodes']],
        'aliases': baseline['meta'].get('aliases', {}),
        'mathReferences': references['references'],
        'mathSources': {
            key: {field: source.get(field) for field in ('author', 'title', 'edition', 'url', 'linkType')}
            for key, source in references['sources'].items()
        },
    }
    for node in payload['nodes']:
        node['archiveReason'] = 'Original bundled record preserved before the single-action proof revision.'
        binding = references['nodes'][node['id']]
        node['mathReferences'] = binding['references']
        node['mathContext'] = binding['context']
        node['mathReferenceNote'] = binding.get('note', '')
    template = (HERE / 'archive_template.html').read_text()
    template = template.replace('<!--BLUEPRINT_VIEWS-->', '')
    template = template.replace('Archived proof routes', 'Preserved bundled records')
    template = template.replace('archived.html', 'bundled.html')
    template = template.replace('href="archived.json"', 'href="atomic/before-milestones.json"')
    template = template.replace('href="pruning/decisions.json"', 'href="atomic/decisions.json"')
    template = template.replace('Pruning decisions', 'Action relevance decisions')
    page = template.replace('/*ARCHIVED_DATA*/', json.dumps(payload, ensure_ascii=False).replace('<', '\\u003c'))
    (HERE / 'bundled.html').write_text(page)


def write_archive(data, archive):
    """Publish the preserved statements separately from the current proof DAG."""
    catalogue = json.loads((HERE / "pruning/catalogue.json").read_text())
    references = json.loads((HERE / "pruning/catalogue-math-references.json").read_text())
    assert references["nodes"].keys() == {node["id"] for node in catalogue["nodes"]}
    payload = json.loads(json.dumps(archive))
    payload["active"] = [{"id": node["id"], "title": node["title"]} for node in data["nodes"]]
    if data['meta'].get('atomicPlan'):
        bundled = json.loads((HERE / 'atomic/before-milestones.json').read_text())
        payload['otherRecords'] = [dict(id=node['id'], title=node['title'], path='bundled.html')
                                   for node in bundled['nodes']]
    payload["aliases"] = catalogue["meta"].get("aliases", {})
    payload["mathReferences"] = references["references"]
    payload["mathSources"] = {
        key: {field: source.get(field) for field in ("author", "title", "edition", "url", "linkType")}
        for key, source in references["sources"].items()
    }
    for node in payload["nodes"]:
        binding = references["nodes"][node["id"]]
        node["mathReferences"] = binding["references"]
        node["mathContext"] = binding["context"]
        node["mathReferenceNote"] = binding.get("note", "")
    template = (HERE / "archive_template.html").read_text()
    template = template.replace('<!--BLUEPRINT_VIEWS-->', '')
    assert template.count("/*ARCHIVED_DATA*/") == 1
    page = template.replace("/*ARCHIVED_DATA*/", json.dumps(payload, ensure_ascii=False).replace("<", "\\u003c"))
    (HERE / "archived.html").write_text(page)


def add_math_references(data, reference_dir=None):
    """Attach checked reading locations without changing the frozen graph."""
    path = HERE / artifact(data, 'math-references.json')
    catalogue = json.loads(path.read_text())
    sources, references, bindings = (catalogue[key] for key in ("sources", "references", "nodes"))
    node_ids = {node["id"] for node in data["nodes"]}
    assert bindings.keys() == node_ids, "Mathematical references must cover exactly the frozen nodes"
    for key, source in sources.items():
        assert source["pages"] > 0 and re.fullmatch(r"[0-9a-f]{64}", source["sha256"])
        # Only the manuscript ships with the repository. External editions retain
        # their checked fingerprints and can be revalidated from a local collection.
        source_path = None
        if source.get("path"):
            source_path = (ROOT / source["path"]).resolve()
            assert source_path.is_relative_to(ROOT), f"Source outside repository: {key}"
        else:
            reference_file = Path(source["referenceFile"])
            assert not reference_file.is_absolute() and ".." not in reference_file.parts
            if reference_dir is not None:
                source_path = (reference_dir / reference_file).resolve()
                assert source_path.is_relative_to(reference_dir)
        if source_path is not None:
            assert source_path.is_file() and source_path.suffix == ".pdf", \
                f"Missing mathematical source: {key} ({source_path})"
            assert hashlib.sha256(source_path.read_bytes()).hexdigest() == source["sha256"], \
                f"Mathematical source changed; recheck its reading locations: {source_path}"
        assert all(source.get(field) for field in ("author", "title", "edition"))
        assert source.get("linkType") in {"none", "page", "pdf"}, f"Missing public link policy: {key}"
        if key == "manuscript":
            assert source["linkType"] == "none" and not source.get("url"), \
                "The manuscript must remain an unlinked citation"
        else:
            url = urlsplit(source.get("url", ""))
            assert source["linkType"] in {"page", "pdf"} and url.scheme == "https" \
                and url.hostname and url.hostname not in {"localhost", "127.0.0.1", "::1"} \
                and not url.fragment, f"Missing public HTTPS source URL: {key}"
        if source.get("tex"):
            tex = (ROOT / source["tex"]).resolve()
            assert tex.is_relative_to(ROOT) and tex.is_file()
            assert hashlib.sha256(tex.read_bytes()).hexdigest() == source["texSha256"], \
                f"Manuscript changed; recheck its reading locations: {source['tex']}"
    for key, ref in references.items():
        assert ref["source"] in sources, f"Unknown mathematical source: {key}"
        source = sources[ref["source"]]
        assert 1 <= ref["page"] <= ref["endPage"] <= source["pages"], \
            f"Invalid PDF page range: {key}"
        assert ref["location"] and ref["search"], f"Missing reading location/search phrase: {key}"
        if ref.get("texLabel"):
            assert "\\label{" + ref["texLabel"] + "}" in (ROOT / source["tex"]).read_text(), \
                f"Missing manuscript label: {key}"
    for node in data["nodes"]:
        binding = bindings[node["id"]]
        keys = binding["references"]
        assert keys and len(keys) == len(set(keys)), f"Missing/duplicate mathematical references: {node['id']}"
        assert all(key in references for key in keys), f"Unknown mathematical reference: {node['id']}"
        if node.get("paperResult"):
            first = references[keys[0]]
            assert first["source"] == "manuscript" and first.get("texLabel") == node["paperResult"], \
                f"Wrong manuscript statement for {node['id']}"
        assert binding["context"], f"Missing mathematical context: {node['id']}"
        node["mathReferences"] = keys
        node["mathContext"] = binding["context"]
        node["mathReferenceNote"] = binding.get("note", "")
    # Local PDF paths/fingerprints are build-time evidence, not publication links.
    data["mathSources"] = {
        key: {field: source[field] for field in ("author", "title", "edition", "url", "linkType")
              if field in source}
        for key, source in sources.items()
    }
    if data["meta"].get("edition") in ("v1", "v1.5"):
        data["mathSources"]["manuscript"]["tex"] = sources["manuscript"]["tex"]
    data["mathReferences"] = references
    data["meta"]["math_reference_digest"] = hashlib.sha256(path.read_bytes()).hexdigest()


def validate_action_inputs(data):
    """Check explicit conditional premises and selected-witness dependencies.

    This validates recorded contracts, not the mathematics of the cited sources.
    Generic proved implications may have ordinary hypotheses without input nodes;
    Conditional applications must identify the unfinished actions they await.
    """
    nodes = {node['id']: node for node in data['nodes']}
    ancestors = {}

    def prerequisites(key):
        if key not in ancestors:
            result = set(nodes[key]['needs'])
            for dependency in nodes[key]['needs']:
                result.update(prerequisites(dependency))
            ancestors[key] = result
        return ancestors[key]

    for key, node in nodes.items():
        conditions = node.get('conditionalOn', [])
        if node['status'] == 'conditional':
            assert conditions, f'Conditional action has no explicit premise inputs: {key}'
            targets = [entry['node'] for entry in conditions]
            assert len(targets) == len(set(targets)), f'Duplicate conditional input: {key}'
            assert set(targets) <= set(node['needs']), f'Conditional premise lacks an incoming arrow: {key}'
            assert all(entry.get('hypothesis', '').strip() for entry in conditions), \
                f'Conditional input has no mathematical meaning: {key}'
            assert any(nodes[dependency]['status'] != 'proved'
                       for dependency in targets), \
                f'Conditional action has no unfinished input; review its application status: {key}'
        else:
            assert not conditions, f'Only conditional applications carry conditionalOn: {key}'
        if node['status'] == 'proved':
            assert all(nodes[dependency]['status'] == 'proved'
                       for dependency in node['needs']), \
                f'Formalized action awaits an unfinished input: {key}'
        for role, witness in node.get('witnesses', {}).items():
            assert role in {'family', 'weight', 'section', 'orbit', 'lift',
                            'continuationData', 'continuationWeight',
                            'continuationSection', 'continuationMember',
                            'homotopyData', 'homotopySection',
                            'properStageDisc', 'properStageBody',
                            'collarRealization'}, \
                f'Unknown selected-witness role: {key}/{role}'
            assert witness in nodes, f'Missing selected-witness action: {key}/{role}'
            assert witness == key or witness in prerequisites(key), \
                f'Selected witness is not supplied by an input: {key}/{role}'
            # A consumer cannot silently replace a witness attached by its input.
            for dependency in node['needs']:
                previous = nodes[dependency].get('witnesses', {}).get(role)
                assert previous is None or previous == witness, \
                    f'Selected witness changed across an arrow: {dependency} -> {key}/{role}'


def reviewed_action_digest(node):
    """Bind a source review to the actual statement, status and input contract."""
    generated = {'sources', 'mathReferences', 'mathContext', 'mathReferenceNote'}
    record = {key: value for key, value in node.items() if key not in generated}
    return hashlib.sha256(json.dumps(record, ensure_ascii=False,
                                    sort_keys=True).encode()).hexdigest()


def validate_source_review(data):
    """Reject unreviewed drift after the complete source-level audit.

    The receipt records the review's scope; this does not run Lean or verify
    theorem application automatically. Update only the affected review records
    when intentionally changing a statement or its mathematical inputs.
    """
    name = data['meta'].get('sourceAudit')
    if name is None:
        return
    path = (HERE / name).resolve()
    assert path.is_relative_to(HERE) and path.is_file(), 'Missing source-audit receipt'
    receipt = json.loads(path.read_text())
    contracts = receipt['activeContracts']
    assert set(contracts) == {node['id'] for node in data['nodes']}, \
        'Source audit must cover exactly the active actions'
    required_sources = set()
    for node in data['nodes']:
        review = contracts[node['id']]
        assert review['nodeSha256'] == reviewed_action_digest(node), \
            f'Statement/status/inputs changed after source review: {node["id"]}'
        assert review['reviewBasis'] and review['sourceChecks'], \
            f'Missing mathematical source-review basis: {node["id"]}'
        required_sources.update(node['files'])
        required_sources.update(check['path'] for check in review['sourceChecks'])
    assert required_sources <= receipt['sourceSha256'].keys(), \
        'Source audit omitted an active citation or checked source fingerprint'
    for name, digest in receipt['sourceSha256'].items():
        path = (ROOT / name).resolve()
        assert path.is_relative_to(ROOT) and path.is_file()
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, \
            f'Source changed after the recorded action audit: {name}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    for edition, option in [('v1', '--v1'), ('v1.5', '--v1-5'), ('v2', '--v2')]:
        selection.add_argument(option, dest='edition', action='store_const', const=edition,
                               help=f'Build only {edition}. Explicit layout operations default to v2.')
    revision = parser.add_mutually_exclusive_group()
    revision.add_argument('--freeze', metavar='USER_REQUEST',
                        help='Explicitly replace the locked structure/layout after a user-authorized revision')
    revision.add_argument('--relayout', metavar='USER_REQUEST',
                        help='Replace only the visual layout; the mathematical structure must be unchanged')
    revision.add_argument('--refresh-tree-layout', metavar='USER_REQUEST',
                        help='Explicitly generate the cached complete ungrouped DAG without moving grouped nodes')
    parser.add_argument('--routes-only', action='store_true',
                        help='With --relayout, reroute arrows while preserving every saved node/panel/area position')
    parser.add_argument('--reference-dir', type=Path,
                        help='Optionally recheck the external PDF editions in this local directory')
    args = parser.parse_args()
    if args.routes_only and args.relayout is None:
        parser.error('--routes-only requires --relayout with the explicit user request')
    if args.edition:
        build_edition(args, args.edition)
    elif any(x is not None for x in (args.relayout, args.freeze, args.refresh_tree_layout)):
        build_edition(args, 'v2')
    else:
        for edition in EDITIONS:
            build_edition(args, edition)


def build_edition(args, edition):
    registry = HERE / edition_file(edition, 'milestones.json')
    data = json.loads(registry.read_text())
    assert data['meta'].get('edition', 'v2') == edition, 'Wrong blueprint edition'
    if edition == 'v2' and (HERE / 'atomic/manifest.json').exists():
        assert data['meta'].get('atomicPlan'), 'An older bundled revision cannot replace the single-action blueprint'
    archive = None if edition != 'v2' else preserved_routes(data)
    nodes = {node["id"]: node for node in data["nodes"]}
    assert len(nodes) == len(data["nodes"]), "Duplicate node IDs"
    for alias, targets in data["meta"].get("aliases", {}).items():
        assert alias not in nodes and targets and set(targets) <= nodes.keys(), \
            f"Invalid blueprint bookmark: {alias}"
    visited, active = set(), set()

    def visit(key):
        assert key in nodes, f"Missing dependency: {key}"
        assert key not in active, f"Dependency cycle at {key}"
        if key in visited:
            return
        active.add(key)
        for dependency in nodes[key]["needs"]:
            visit(dependency)
        active.remove(key)
        visited.add(key)

    if edition != 'v2':
        visit(data['meta']['proofRoot'])
        assert visited == nodes.keys(), f'Actions outside the {edition} proof: {nodes.keys() - visited}'
    for node in nodes.values():
        visit(node["id"])
        assert 'current' not in node, 'The frozen diagram has no hidden milestones'
        assert node["status"] in {"proved", "conditional", "partial", "open"}
        assert node["group"] in data["meta"]["groups"]
        assert node["files"] or node["status"] != "proved", f"Missing sources for {node['id']}"
        node["sources"] = []
        for name in node["files"]:
            path = ROOT / name
            assert path.is_file(), f"Missing source: {name}"
            assert path.resolve().is_relative_to(ROOT)
            node["sources"].append({
                "path": name,
                "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            })
    validate_action_inputs(data)
    validate_source_review(data)
    sections = data["meta"].get("sections", [])
    section_ids = {section["id"] for section in sections}
    for node in nodes.values():
        assert node.get("paper", "foundations") in section_ids
    data["meta"]["generated"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    data["meta"]["source_digest"] = hashlib.sha256(registry.read_bytes()).hexdigest()
    add_math_references(data, args.reference_dir.resolve() if args.reference_dir else None)
    if edition != 'v2':
        from validate_v1 import check_actions
        check_actions(data, ROOT)
    template = (HERE / "template.html").read_text()
    assert template.count("/*BLUEPRINT_DATA*/") == 1
    assert template.count("<!--BLUEPRINT_DAG-->") == 1
    assert template.count("<!--BLUEPRINT_LEGEND-->") == 1
    assert template.count('<!--BLUEPRINT_VIEWS-->') == 1
    assert template.count('<!--BLUEPRINT_EDITION-->') == 1
    if args.relayout is not None:
        assert structure(data) == json.loads((HERE / artifact(data, 'frozen.json')).read_text()), \
            'A layout-only change cannot change nodes, titles, groups or dependencies'
        freeze(data, args.relayout, routes_only=args.routes_only)
    elif args.freeze is not None:
        freeze(data, args.freeze)
        if edition != 'v2':
            refresh_tree_layout(data, args.freeze)
    elif args.refresh_tree_layout is not None:
        refresh_tree_layout(data, args.refresh_tree_layout)
    svg = fixed_graph(data)
    tree_svg = fixed_graph(data, 'tree')
    write_page(template, data, svg)
    write_page(template, data, tree_svg, 'tree')
    if edition != 'v2':
        counts = Counter(STATUS_NAMES[n['status']] for n in nodes.values())
        print(f"Built {edition} with {len(nodes)} actions, {sum(len(n['needs']) for n in nodes.values())} arrows and {dict(counts)}.")
        return
    write_archive(data, archive)
    if data['meta'].get('atomicPlan'):
        write_bundled_history(data)
    print(f"Built the frozen v2 blueprint: {len(nodes)} nodes, "
          f"{sum(len(n['needs']) for n in nodes.values())} arrows; "
          f"{len(archive['nodes'])} preserved separately in the archive. "
          "Mathematical references, source preservation, final-proof reachability, DAG and structure/layout lock checked.")


if __name__ == "__main__":
    main()
