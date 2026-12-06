#!/usr/bin/env python3
"""Append the one reviewed finite-chord prerequisite without relaying out a graph.

Run only after the integration has appended SOURCE to the mass node's needs in
milestones.json and atomic/catalogue.json. Default is a read-only plan; --apply
writes only frozen.json, frozen_layout.json and frozen.lock.json. No freeze(),
Graphviz, relayout, catalogue update or page rendering is invoked here.
"""
from __future__ import annotations

import argparse
import copy
import hashlib
import json
import math
import os
from pathlib import Path
import re
import tempfile

SOURCE = 'cylindrical-test-curves--member-chords-finite'
TARGET = 'cross-block-bubbles--profile-bubble-mass'
EDGE_ID = 'edge-profile-mass-member-chords-finite'
SVG = '{http://www.w3.org/2000/svg}'
DECODER = json.JSONDecoder()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Span:
    def __init__(self, value, start, end, children=None):
        self.value, self.start, self.end = value, start, end
        self.children = children


def parse_spans(text):
    """Keep exact character spans so unchanged JSON subtrees are never serialized."""
    def space(i):
        while i < len(text) and text[i].isspace():
            i += 1
        return i

    def value(i):
        i = space(i)
        start = i
        if text[i] == '{':
            entries, result = {}, {}
            i = space(i + 1)
            while text[i] != '}':
                key, i = DECODER.raw_decode(text, i)
                require(isinstance(key, str) and key not in entries, 'Duplicate/nonstring JSON key')
                i = space(i)
                require(text[i] == ':', 'Malformed JSON object')
                child = value(i + 1)
                entries[key], result[key] = child, child.value
                i = space(child.end)
                if text[i] == '}':
                    break
                require(text[i] == ',', 'Malformed JSON object separator')
                i = space(i + 1)
            return Span(result, start, i + 1, entries)
        if text[i] == '[':
            entries = []
            i = space(i + 1)
            while text[i] != ']':
                child = value(i)
                entries.append(child)
                i = space(child.end)
                if text[i] == ']':
                    break
                require(text[i] == ',', 'Malformed JSON array separator')
                i = space(i + 1)
            return Span([child.value for child in entries], start, i + 1, entries)
        result, end = DECODER.raw_decode(text, i)
        return Span(result, start, end)

    result = value(0)
    require(not text[result.end:].strip(), 'Trailing content in JSON document')
    return result


def append_array(text, array, item):
    require(isinstance(array.children, list) and array.children, 'Expected a nonempty append-only array')
    last = array.children[-1]
    indent = text[text.rfind('\n', 0, last.start) + 1:last.start]
    require(not indent.strip(), 'Expected one JSON array item per indented line')
    encoded = json.dumps(item, ensure_ascii=False, indent=2).replace('\n', '\n' + indent)
    insertion = ',\n' + indent + encoded
    result = text[:last.end] + insertion + text[last.end:]
    require(result[:last.end] == text[:last.end] and result[last.end + len(insertion):] == text[last.end:],
            'Append changed existing JSON bytes')
    return result


def replace_spans(text, replacements):
    for span, value in sorted(replacements, key=lambda pair: pair[0].start, reverse=True):
        text = text[:span.start] + json.dumps(value, ensure_ascii=False) + text[span.end:]
    return text


def walk(node):
    yield node
    for child in node['children']:
        yield from walk(child)


def ellipse(node):
    require(not any(n['attributes'].get('transform') for n in walk(node)),
            'Node-local transforms need an explicit coordinate review')
    shapes = [n for n in walk(node) if n['tag'] == SVG + 'ellipse']
    require(len(shapes) == 1, 'Expected one ellipse for this original node')
    result = tuple(float(shapes[0]['attributes'][key]) for key in ('cx', 'cy', 'rx', 'ry'))
    require(result[2] > 0 and result[3] > 0, 'Nonpositive ellipse radius')
    return result


def split_curve(points):
    a, b, c, d = points
    mid = lambda x, y: ((x[0] + y[0]) / 2, (x[1] + y[1]) / 2)
    ab, bc, cd = mid(a, b), mid(b, c), mid(c, d)
    abc, bcd = mid(ab, bc), mid(bc, cd)
    center = mid(abc, bcd)
    return (a, ab, abc, center), (center, bcd, cd, d)


def curve_clears_ellipse(points, shape, depth=0):
    """Certify clearance by subdivided Bézier convex-hull bounding boxes."""
    cx, cy, rx, ry = shape
    rx, ry = rx + 3, ry + 3
    xs = [(p[0] - cx) / rx for p in points]
    ys = [(p[1] - cy) / ry for p in points]
    near = lambda values: max(min(values), 0, -max(values))
    if near(xs) ** 2 + near(ys) ** 2 > 1:
        return True
    if depth == 14:
        return False
    left, right = split_curve(points)
    return curve_clears_ellipse(left, shape, depth + 1) and curve_clears_ellipse(right, shape, depth + 1)


def route(source, target, obstacles):
    sx, sy, srx, sry = source
    tx, ty, trx, try_ = target
    dx, dy = tx - sx, ty - sy
    length = math.hypot(dx, dy)
    require(length > 0 and sy < ty, 'This prerequisite must run from the earlier node to the lower node')
    nx, ny = -dy / length, dx / length

    def anchor(shape, toward):
        x, y, rx, ry = shape
        vx, vy = toward[0] - x, toward[1] - y
        scale = math.hypot(vx / rx, vy / ry)
        require(scale > 0, 'Undefined ellipse anchor')
        return x + vx / scale, y + vy / scale

    # Read the current geometry; no node position or existing route is fixed here.
    bends = [0] + [sign * step for step in range(50, 1001, 50) for sign in (-1, 1)]
    for bend in bends:
        c1 = (sx + dx / 3 + bend * nx, sy + dy / 3 + bend * ny)
        c2 = (sx + 2 * dx / 3 + bend * nx, sy + 2 * dy / 3 + bend * ny)
        start, tip = anchor(source, c1), anchor(target, c2)
        ux, uy = tip[0] - c2[0], tip[1] - c2[1]
        norm = math.hypot(ux, uy)
        ux, uy = ux / norm, uy / norm
        end = (tip[0] - 5.5 * ux, tip[1] - 5.5 * uy)
        points = (start, c1, c2, end)
        if not start[1] < c1[1] < c2[1] < end[1] < tip[1]:
            continue
        if not all(curve_clears_ellipse(points, shape) for shape in obstacles):
            continue
        left = (end[0] - 1.925 * uy, end[1] + 1.925 * ux)
        right = (end[0] + 1.925 * uy, end[1] - 1.925 * ux)
        for point, shape in ((start, source), (tip, target)):
            require(abs(((point[0] - shape[0]) / shape[2]) ** 2 +
                        ((point[1] - shape[1]) / shape[3]) ** 2 - 1) < 1e-10,
                    'Arrow endpoint is not on its ellipse boundary')
        fmt = lambda p: ','.join(f'{v:.8f}'.rstrip('0').rstrip('.') for v in p)
        return {'d': 'M' + fmt(start) + 'C' + ' '.join(map(fmt, (c1, c2, end))),
                'points': ' '.join(map(fmt, (left, tip, right, left))),
                'bend': bend, 'source_anchor': start, 'target_arrow_tip': tip,
                'cleared_other_ellipses': len(obstacles), 'clearance_margin': 3}
    raise ValueError('No certified clear monotone route; review the new edge without moving existing geometry')


def element(tag, attributes=None, text=None, children=None, tail='\n'):
    return {'tag': SVG + tag, 'attributes': attributes or {}, 'text': text,
            'tail': tail, 'children': children or []}


def structure(data):
    return {'groups': data['meta']['groups'],
            'nodes': [{key: node[key] for key in ('id', 'title', 'group', 'needs')} for node in data['nodes']]}


def run(repo, reason, apply):
    directory = repo / 'blueprint'
    names = ('frozen.json', 'frozen_layout.json', 'frozen.lock.json', 'layout_areas.json',
             'milestones.json', 'atomic/catalogue.json')
    raw = {name: (directory / name).read_bytes() for name in names}
    text = {name: value.decode('utf-8') for name, value in raw.items()}
    spans = {name: parse_spans(text[name]) for name in names[:3]}
    frozen, layout, lock = (spans[name].value for name in names[:3])
    require(reason.strip(), 'Record the user-authorized proof-completion reason')
    require({'frozen.json', 'frozen_layout.json', 'layout_areas.json'} <= lock['files'].keys(), 'Incomplete existing layout lock')
    for name, digest in lock['files'].items():
        require(sha((directory / name).read_bytes()) == digest, 'Existing frozen lock mismatch: ' + name)
    nodes = {node['id']: node for node in frozen['nodes']}
    require(len(nodes) == len(frozen['nodes']) == lock['nodes'], 'Existing frozen node inventory mismatch')
    require(SOURCE in nodes and TARGET in nodes, 'Original source/target action missing')
    require(sum(len(node['needs']) for node in nodes.values()) == lock['edges'], 'Existing frozen edge count mismatch')
    graph_positions = [i for i, child in enumerate(layout['children']) if child['attributes'].get('class') == 'graph']
    require(len(graph_positions) == 1, 'Expected one original SVG graph group')
    graph_position = graph_positions[0]
    graph = layout['children'][graph_position]
    graph_span = spans['frozen_layout.json'].children['children'].children[graph_position]
    svg_nodes = {child['attributes']['id'].removeprefix('node-'): child for child in graph['children']
                 if child['attributes'].get('class') == 'node'}
    require(svg_nodes.keys() == nodes.keys(), 'Existing SVG node inventory mismatch')
    edge_title = SOURCE + '->' + TARGET
    edges = [child for child in graph['children'] if child['attributes'].get('class') == 'edge']
    titles = [next(c['text'] for c in edge['children'] if c['tag'] == SVG + 'title') for edge in edges]
    expected_titles = {dep + '->' + node['id'] for node in nodes.values() for dep in node['needs']}
    require(len(titles) == len(set(titles)) and set(titles) == expected_titles, 'Existing SVG dependency routes mismatch')
    milestones = json.loads(text['milestones.json'])
    catalogue = json.loads(text['atomic/catalogue.json'])
    catalogue_mass = [node for node in catalogue['nodes'] if node['id'] == TARGET]
    require(len(catalogue_mass) == 1, 'Expected one mass action in the active catalogue')
    if SOURCE in nodes[TARGET]['needs']:
        require(structure(milestones) == frozen and catalogue_mass[0]['needs'] == nodes[TARGET]['needs'],
                'Already-present edge has inconsistent metadata')
        hashes = {name: sha(raw[name]) for name in names[:3]}
        return {'status': 'already-present', 'changed_files': {}, 'edge': edge_title,
                'added_edge': None, 'before_hashes': hashes, 'after_hashes': dict(hashes),
                'assertions': {'current_frozen_structure_and_geometry_match_metadata': True}}
    wanted = copy.deepcopy(frozen)
    target_position = next(i for i, node in enumerate(wanted['nodes']) if node['id'] == TARGET)
    wanted['nodes'][target_position]['needs'].append(SOURCE)
    require(structure(milestones) == wanted, 'Update only the mass prerequisite in milestones first; another structural difference is present')
    require(catalogue_mass[0]['needs'] == wanted['nodes'][target_position]['needs'], 'Update the exact mass prerequisite in the catalogue first')
    visiting, done = set(), set()
    wanted_nodes = {node['id']: node for node in wanted['nodes']}
    def visit(key):
        require(key not in visiting, 'The new dependency would create a cycle')
        if key in done:
            return
        visiting.add(key)
        for child in wanted_nodes[key]['needs']:
            visit(child)
        visiting.remove(key)
        done.add(key)
    for key in wanted_nodes:
        visit(key)
    require(not any(node['attributes'].get('id') == EDGE_ID for node in walk(layout)), 'New SVG edge ID already used')
    ellipses = {key: ellipse(node) for key, node in svg_nodes.items()
                if any(child['tag'] == SVG + 'ellipse' for child in walk(node))}
    require(SOURCE in ellipses and TARGET in ellipses, 'Source and target must retain their original ellipses')
    geometry = route(ellipses[SOURCE], ellipses[TARGET], [shape for key, shape in ellipses.items() if key not in (SOURCE, TARGET)])
    areas = json.loads(text['layout_areas.json'])['areas']
    memberships = {key: (area['id'], panel['id']) for area in areas for panel in area['panels'] for key in panel['nodeIds']}
    require(SOURCE in memberships and TARGET in memberships, 'Original visual membership missing')
    cross_area = memberships[SOURCE][0] != memberships[TARGET][0]
    cross_panel = memberships[SOURCE] != memberships[TARGET]
    color = '#929da6' if cross_panel else '#8c98a2'
    edge = element('g', {'id': EDGE_ID, 'class': 'edge', 'opacity': '.28' if cross_panel else '.72',
                        'data-cross-area': str(cross_area).lower(), 'data-cross-panel': str(cross_panel).lower()},
                   '\n', [element('title', text=edge_title),
                          element('path', {'fill': 'none', 'stroke': color, 'stroke-width': '0.7', 'd': geometry['d']}),
                          element('polygon', {'fill': color, 'stroke': color, 'stroke-width': '0.7', 'points': geometry['points']})], '\n\n')
    needs_span = spans['frozen.json'].children['nodes'].children[target_position].children['needs']
    new_frozen = append_array(text['frozen.json'], needs_span, SOURCE)
    new_layout = append_array(text['frozen_layout.json'], graph_span.children['children'], edge)
    require(json.loads(new_frozen) == wanted, 'Unexpected frozen structure edit')
    parsed_layout = parse_spans(new_layout)
    new_graph = parsed_layout.children['children'].children[graph_position]
    require(new_graph.value['children'][-1] == edge, 'New edge was not appended')
    restored_layout = copy.deepcopy(parsed_layout.value)
    restored_layout['children'][graph_position]['children'].pop()
    require(restored_layout == layout, 'An existing SVG subtree changed')
    for before, after in zip(graph_span.children['children'].children, new_graph.children['children'].children[:-1]):
        require(text['frozen_layout.json'][before.start:before.end] == new_layout[after.start:after.end],
                'An existing graph child changed byte-for-byte')
    frozen_hash, layout_hash = sha(new_frozen.encode()), sha(new_layout.encode())
    lock_span = spans['frozen.lock.json']
    new_reason = lock['reason'] + '\n\n' + reason.strip()
    new_lock = replace_spans(text['frozen.lock.json'], [
        (lock_span.children['reason'], new_reason), (lock_span.children['edges'], lock['edges'] + 1),
        (lock_span.children['files'].children['frozen.json'], frozen_hash),
        (lock_span.children['files'].children['frozen_layout.json'], layout_hash)])
    expected_lock = copy.deepcopy(lock)
    expected_lock.update(reason=new_reason, edges=lock['edges'] + 1)
    expected_lock['files'].update({'frozen.json': frozen_hash, 'frozen_layout.json': layout_hash})
    require(json.loads(new_lock) == expected_lock, 'Unexpected frozen lock edit')
    outputs = {'frozen.json': new_frozen.encode(), 'frozen_layout.json': new_layout.encode(), 'frozen.lock.json': new_lock.encode()}
    report = {'status': 'applied' if apply else 'planned', 'edge': edge_title, 'reason': reason.strip(),
              'nodes': lock['nodes'], 'edges_before': lock['edges'], 'edges_after': lock['edges'] + 1,
              'new_edge_id': EDGE_ID, 'geometry': geometry, 'preserved_existing_graph_children': len(graph['children']),
              'old_svg_subtrees_byte_for_byte': True, 'groups_areas_nodes_old_edges_unchanged': True,
              'changed_files': {name: {'before_sha256': sha(raw[name]), 'after_sha256': sha(data)} for name, data in outputs.items()},
              'before_hashes': {name: sha(raw[name]) for name in outputs},
              'after_hashes': {name: sha(data) for name, data in outputs.items()},
              'added_edge': {'id': EDGE_ID, 'source': SOURCE, 'target': TARGET},
              'assertions': {'only_mass_needs_appended': True, 'all_old_svg_subtrees_byte_for_byte': True,
                'groups_areas_node_coordinates_and_old_routes_unchanged': True,
                'ellipse_boundary_anchors_and_arrowhead': True, 'no_full_freeze_or_relayout': True,
                'milestones_and_catalogue_already_match': True, 'acyclic': True}}
    if apply:
        require(all((directory / name).read_bytes() == value for name, value in raw.items()), 'An input changed during preparation')
        staged = {}
        try:
            for name, data in outputs.items():
                with tempfile.NamedTemporaryFile(dir=directory, prefix='.profile-mass-edge-', delete=False) as handle:
                    handle.write(data)
                    staged[name] = Path(handle.name)
                os.chmod(staged[name], (directory / name).stat().st_mode & 0o777)
            require(all((directory / name).read_bytes() == value for name, value in raw.items()), 'An input changed before commit')
            for name in outputs:
                os.replace(staged.pop(name), directory / name)
        finally:
            for path in staged.values():
                path.unlink(missing_ok=True)
        require(all((directory / name).read_bytes() == data for name, data in outputs.items()), 'Written output mismatch')
        require(all((directory / name).read_bytes() == raw[name] for name in names[3:]), 'Unowned metadata changed')
    return report


def apply_repair(repo: Path, reason: str) -> dict:
    """Apply exactly the reviewed edge after the caller updates its two metadata records."""
    return run(Path(repo).resolve(), reason, True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, required=True)
    parser.add_argument('--reason', required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    result = apply_repair(args.repo, args.reason) if args.apply else run(args.repo.resolve(), args.reason, False)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps(result, ensure_ascii=False, indent=2))
