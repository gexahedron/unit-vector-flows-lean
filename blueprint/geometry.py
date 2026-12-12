#!/usr/bin/env python3
"""Read-only validation of the actual frozen blueprint SVG.

This module deliberately does not import the layout generator. It uses only the
standard library and measures positions after SVG transforms. It checks every
mathematical edge, including paths whose endpoints are correctly attached but
whose historical bend passes through the target before returning to its tip.

Outgoing paths must leave the south port and incoming arrow tips must enter
the north port; both exact terminal tangents must point downward.
All coordinates/tolerances are SVG points. Cubics are flattened at <=4 pt
control-polygon steps; segments are then tested analytically against ellipses.
The 0.98-radius obstacle threshold excludes tiny border/rounding grazes. Node
text glyph metrics are not a portable stdlib capability; the independent audit
may additionally measure those using the installed fonts.
"""

import collections
import math
import re
import xml.etree.ElementTree as ET

NS = "{http://www.w3.org/2000/svg}"
NUMBER = r"[-+]?(?:\d*\.\d+|\d+\.?)(?:[eE][-+]?\d+)?"
IDENTITY = (1, 0, 0, 1, 0, 0)
ENDPOINT_TOLERANCE = 3.0
ORDER_CLEARANCE = 4.0
OBSTACLE_RADIUS = 0.98
SELF_RADIUS = 0.94
SHARED_ROUTE_TOLERANCE = 1e-4
SHARED_ROUTE_MINIMUM = 0.5


class GeometryError(ValueError):
    """The SVG does not faithfully/readably position its mathematical graph."""

    def __init__(self, message, report=None):
        super().__init__(message)
        self.report = report


def _matrix_product(m, n):
    a, b, c, d, e, f = m
    aa, bb, cc, dd, ee, ff = n
    return (a * aa + c * bb, b * aa + d * bb,
            a * cc + c * dd, b * cc + d * dd,
            a * ee + c * ff + e, b * ee + d * ff + f)


def _point(matrix, p):
    a, b, c, d, e, f = matrix
    x, y = p
    return a * x + c * y + e, b * x + d * y + f


def _transform(value):
    result = IDENTITY
    for name, args in re.findall(r"([A-Za-z]+)\s*\(([^)]*)\)", value or ""):
        v = list(map(float, re.findall(NUMBER, args)))
        if name == "translate":
            matrix = (1, 0, 0, 1, v[0], v[1] if len(v) > 1 else 0)
        elif name == "scale":
            matrix = (v[0], 0, 0, v[1] if len(v) > 1 else v[0], 0, 0)
        elif name == "matrix":
            matrix = tuple(v)
        elif name == "rotate":
            angle = math.radians(v[0])
            matrix = (math.cos(angle), math.sin(angle),
                      -math.sin(angle), math.cos(angle), 0, 0)
            if len(v) == 3:
                matrix = _matrix_product(
                    _matrix_product((1, 0, 0, 1, v[1], v[2]), matrix),
                    (1, 0, 0, 1, -v[1], -v[2]))
        else:
            raise GeometryError(f"Unsupported SVG transform: {name}")
        result = _matrix_product(result, matrix)
    return result


def _points(value):
    numbers = list(map(float, re.findall(NUMBER, value)))
    return list(zip(numbers[::2], numbers[1::2]))


def _bounds(points):
    return (min(p[0] for p in points), min(p[1] for p in points),
            max(p[0] for p in points), max(p[1] for p in points))


def _rectangle(bounds):
    x0, y0, x1, y1 = bounds
    return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]


def _bounds_overlap(a, b, margin=0):
    return (a[0] < b[2] - margin and b[0] < a[2] - margin and
            a[1] < b[3] - margin and b[1] < a[3] - margin)


def _convex_overlap(a, b, tolerance=0.5):
    """Separating-axis test; ellipse polygons are inscribed 64-gons."""
    for polygon in (a, b):
        for p, q in zip(polygon, polygon[1:] + polygon[:1]):
            nx, ny = p[1] - q[1], q[0] - p[0]
            length = math.hypot(nx, ny)
            if length < 1e-12:  # Graphviz closes boxes by repeating the first point.
                continue
            aa = [x * nx + y * ny for x, y in a]
            bb = [x * nx + y * ny for x, y in b]
            if min(max(aa), max(bb)) - max(min(aa), min(bb)) <= tolerance * length:
                return False
    return True


def _shape(element, matrix):
    tag = element.tag.rsplit("}", 1)[-1]
    if tag == "ellipse":
        # The renderer uses translations/scales. Fail explicitly rather than
        # silently mismeasure a newly introduced rotated/skewed ellipse.
        if abs(matrix[1]) > 1e-9 or abs(matrix[2]) > 1e-9:
            raise GeometryError("Rotated/skewed node ellipses need explicit audit support")
        cx, cy, rx, ry = (float(element.get(key)) for key in ("cx", "cy", "rx", "ry"))
        center = _point(matrix, (cx, cy))
        rx, ry = abs(matrix[0] * rx), abs(matrix[3] * ry)
        if min(rx, ry) <= 0:
            raise GeometryError("A node ellipse has zero size")
        polygon = [(center[0] + rx * math.cos(i * math.tau / 64),
                    center[1] + ry * math.sin(i * math.tau / 64)) for i in range(64)]
        return {"kind": "ellipse", "cx": center[0], "cy": center[1],
                "rx": rx, "ry": ry, "polygon": polygon, "bounds": _bounds(polygon)}
    if tag == "polygon":
        polygon = [_point(matrix, p) for p in _points(element.get("points"))]
    else:
        x, y, width, height = (float(element.get(key, 0))
                              for key in ("x", "y", "width", "height"))
        polygon = [_point(matrix, p) for p in _rectangle((x, y, x + width, y + height))]
    bounds = _bounds(polygon)
    return {"kind": "polygon", "polygon": polygon, "bounds": bounds,
            "cx": (bounds[0] + bounds[2]) / 2, "cy": (bounds[1] + bounds[3]) / 2}


def _path_points(value, matrix, with_tangents=False, with_segments=False,
                 with_primitives=False):
    tokens = re.findall(r"[A-Za-z]|" + NUMBER, value)
    index = 0
    command = None
    current = (0, 0)
    start = current
    output = []
    first_tangent = last_tangent = None
    segment_tangents = []
    primitives = []
    def record_tangents(first, last=None):
        nonlocal first_tangent, last_tangent
        last = first if last is None else last
        if math.hypot(*first) > 1e-10 and math.hypot(*last) > 1e-10:
            segment_tangents.append((first,last))
        if math.hypot(*first) > 1e-10 and first_tangent is None:
            first_tangent = first
        if math.hypot(*last) > 1e-10:
            last_tangent = last
    def difference(a, b):
        return a[0] - b[0], a[1] - b[1]
    while index < len(tokens):
        if tokens[index].isalpha():
            command = tokens[index]
            index += 1
        if command is None or command.upper() not in ("M", "L", "C", "Q", "H", "V", "Z"):
            raise GeometryError(f"Unsupported SVG path command: {command}")
        count = {"M": 2, "L": 2, "C": 6, "Q": 4, "H": 1, "V": 1, "Z": 0}[command.upper()]
        if command.upper() == "Z":
            record_tangents(difference(_point(matrix, start), _point(matrix, current)))
            primitives.append(('L', (_point(matrix, current), _point(matrix, start))))
            current = start
            output.append(_point(matrix, current))
            command = None
            continue
        values = list(map(float, tokens[index:index + count]))
        index += count
        relative = command.islower()
        base = current if relative else (0, 0)
        if command.upper() in ("M", "L"):
            previous = current
            current = values[0] + base[0], values[1] + base[1]
            output.append(_point(matrix, current))
            if command.upper() == "L":
                record_tangents(difference(_point(matrix, current), _point(matrix, previous)))
                primitives.append(('L', (_point(matrix, previous), _point(matrix, current))))
            if command.upper() == "M":
                start = current
                command = "l" if relative else "L"
        elif command.upper() in ("C", "Q"):
            control = [current] + [(values[j] + base[0], values[j + 1] + base[1])
                                   for j in range(0,count,2)]
            primitives.append((command.upper(), tuple(_point(matrix, p) for p in control)))
            if command.upper() == 'Q':
                # Exact degree elevation: the same quadratic, with cubic
                # controls, so flattening and endpoint tangents share one audit.
                a,b,c = control
                control = [a,tuple(a[i]+2*(b[i]-a[i])/3 for i in (0,1)),
                           tuple(c[i]+2*(b[i]-c[i])/3 for i in (0,1)),c]
            a, b, c, d = [_point(matrix, p) for p in control]
            initial = next((difference(p, a) for p in (b, c, d) if math.dist(p, a) > 1e-10), (0, 0))
            terminal = next((difference(d, p) for p in (c, b, a) if math.dist(p, d) > 1e-10), (0, 0))
            record_tangents(initial, terminal)
            length = sum(math.dist(x, y) for x, y in ((a, b), (b, c), (c, d)))
            steps = min(2048, max(8, math.ceil(length / 4)))
            for i in range(1, steps + 1):
                t = i / steps
                s = 1 - t
                output.append((s**3 * a[0] + 3 * s*s*t * b[0] + 3 * s*t*t * c[0] + t**3 * d[0],
                               s**3 * a[1] + 3 * s*s*t * b[1] + 3 * s*t*t * c[1] + t**3 * d[1]))
            current = control[-1]
        elif command.upper() == "H":
            previous = current
            current = values[0] + base[0], current[1]
            record_tangents(difference(_point(matrix, current), _point(matrix, previous)))
            primitives.append(('L', (_point(matrix, previous), _point(matrix, current))))
            output.append(_point(matrix, current))
        else:
            previous = current
            current = current[0], values[0] + base[1]
            record_tangents(difference(_point(matrix, current), _point(matrix, previous)))
            primitives.append(('L', (_point(matrix, previous), _point(matrix, current))))
            output.append(_point(matrix, current))
    if with_primitives:
        return output,first_tangent,last_tangent,segment_tangents,primitives
    if with_segments:
        return output,first_tangent,last_tangent,segment_tangents
    return (output, first_tangent, last_tangent) if with_tangents else output


def _boundary_distance(p, shape):
    if shape["kind"] == "ellipse":
        x, y = abs(p[0] - shape["cx"]), abs(p[1] - shape["cy"])
        rx, ry = shape["rx"], shape["ry"]
        def squared(angle):
            return (rx * math.cos(angle) - x)**2 + (ry * math.sin(angle) - y)**2
        # Interior points can have several stationary distances. Bracket the
        # closest of 65 quadrant samples before minimizing its neighborhood.
        nearest = min(range(65), key=lambda j: squared(j * math.pi / 128))
        lo, hi = max(0, (nearest - 1) * math.pi / 128), min(math.pi / 2, (nearest + 1) * math.pi / 128)
        for _ in range(35):
            left, right = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
            if squared(left) < squared(right):
                hi = right
            else:
                lo = left
        return math.sqrt(min(squared((lo + hi) / 2), squared(0), squared(math.pi / 2)))
    best = float("inf")
    polygon = shape["polygon"]
    for a, b in zip(polygon, polygon[1:] + polygon[:1]):
        dx, dy = b[0] - a[0], b[1] - a[1]
        denominator = dx * dx + dy * dy
        if denominator < 1e-12:
            continue
        t = max(0, min(1, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / denominator))
        best = min(best, math.dist(p, (a[0] + t * dx, a[1] + t * dy)))
    return best


def _segment_radius(a, b, shape):
    """Minimum normalized ellipse radius, or normalized box max-coordinate."""
    if shape["kind"] == "ellipse":
        ax, ay = (a[0] - shape["cx"]) / shape["rx"], (a[1] - shape["cy"]) / shape["ry"]
        bx, by = (b[0] - shape["cx"]) / shape["rx"], (b[1] - shape["cy"]) / shape["ry"]
        dx, dy = bx - ax, by - ay
        length = dx * dx + dy * dy
        t = max(0, min(1, -(ax * dx + ay * dy) / length)) if length else 0
        return math.hypot(ax + t * dx, ay + t * dy)
    # The only polygon node is an axis-aligned box. Minimize its convex
    # normalized max-coordinate function, so boundary touches stay at radius 1.
    x0, y0, x1, y1 = shape["bounds"]
    rx, ry = (x1 - x0) / 2, (y1 - y0) / 2
    def radius(t):
        return max(abs((a[0] + t * (b[0] - a[0]) - shape["cx"]) / rx),
                   abs((a[1] + t * (b[1] - a[1]) - shape["cy"]) / ry))
    lo, hi = 0., 1.
    for _ in range(36):
        left, right = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        if radius(left) < radius(right):
            hi = right
        else:
            lo = left
    return min(radius(0), radius(1), radius((lo + hi) / 2))


def _read_svg(root):
    groups = {"node": [], "edge": [], "proof-panel": [], "proof-area": []}
    def visit(element, parent_matrix, owner=None):
        matrix = _matrix_product(parent_matrix, _transform(element.get("transform")))
        role = next((name for name in element.get("class", "").split() if name in groups), None)
        if role:
            title = element.find(NS + "title")
            owner = {"role": role, "id": element.get("id"),
                     "geometry": element.get('data-arrow-geometry'),
                     "title": title.text if title is not None else None}
            groups[role].append(owner)
        if owner:
            tag = element.tag.rsplit("}", 1)[-1]
            if tag in ("ellipse", "polygon", "rect"):
                if owner["role"] == "edge":
                    polygon = [_point(matrix, p) for p in _points(element.get("points", ""))]
                    owner.setdefault("arrow_points", []).extend(polygon)
                    owner.setdefault("arrow_polygons", []).append(polygon)
                elif "shape" not in owner:
                    owner["shape"] = _shape(element, matrix)
            if tag == "path" and owner["role"] == "edge":
                owner.setdefault('commands',[]).extend(token for token in
                    re.findall('[A-Za-z]|'+NUMBER,element.get('d')) if token.isalpha())
                route, initial, terminal, segments, primitives = _path_points(
                    element.get("d"),matrix,with_primitives=True)
                owner.setdefault("paths", []).append(route)
                owner.setdefault('segment_tangents',[]).append(segments)
                owner.setdefault("path_tangents", []).append((initial, terminal))
                owner.setdefault("primitives", []).extend(primitives)
        for child in element:
            visit(child, matrix, owner)
    visit(root, IDENTITY)
    return groups


def _opposing_routes(edges):
    """Measure shared opposite travel directly from transformed SVG commands.

    Input/output conflicts are checked separately in _incident_routes. Straight legs
    are compared analytically, without flattening bends into false straight
    overlaps. Exact reversed Bezier segments are also rejected; partial curved
    overlaps with different subdivisions are outside this exact-curve check.
    """
    straight = collections.defaultdict(list)
    curves = collections.defaultdict(list)
    straight_issues, curve_issues, edge_pairs = [], [], set()
    line_count = curve_count = 0
    bucket_width = .001
    for edge in edges:
        title = edge['title']
        for kind, points in edge.get('primitives', ()):
            if kind == 'L':
                a, b = points
                dx, dy = b[0]-a[0], b[1]-a[1]
                length = math.hypot(dx, dy)
                if length <= SHARED_ROUTE_MINIMUM:
                    continue
                line_count += 1
                direction = 1 if dx > 1e-10 or abs(dx) <= 1e-10 and dy > 0 else -1
                ux, uy = direction*dx/length, direction*dy/length
                normal = ux*a[1]-uy*a[0]
                direction_key = round(ux, 7), round(uy, 7)
                bucket = math.floor(normal/bucket_width)
                low, high = sorted((a[0]*ux+a[1]*uy, b[0]*ux+b[1]*uy))
                # Adjacent buckets avoid losing a common line at a rounded
                # bucket boundary after nested SVG transforms.
                for candidate_bucket in (bucket-1,bucket,bucket+1):
                    for other in straight.get((direction_key,candidate_bucket), ()):
                        if other['edge'] == title or other['direction'] == direction:
                            continue
                        if max(abs(ux*p[1]-uy*p[0]-normal)
                               for p in other['points']) > SHARED_ROUTE_TOLERANCE:
                            continue
                        other_low, other_high = sorted(p[0]*ux+p[1]*uy for p in other['points'])
                        overlap = min(high,other_high)-max(low,other_low)
                        if overlap <= SHARED_ROUTE_MINIMUM:
                            continue
                        straight_issues.append({'a':other['edge'],'b':title,
                            'overlap_points':overlap,'segment_a':other['points'],'segment_b':points})
                        edge_pairs.add(tuple(sorted((other['edge'],title))))
                straight[direction_key,bucket].append({'edge':title,'direction':direction,
                                                       'points':points})
            elif kind in ('Q','C') and math.dist(points[0],points[-1]) > SHARED_ROUTE_MINIMUM:
                curve_count += 1
                forward = tuple(tuple(round(v,4) for v in p) for p in points)
                backward = forward[::-1]
                key = kind,min(forward,backward)
                direction = forward <= backward
                for other in curves[key]:
                    if other['edge'] == title or other['direction'] == direction:
                        continue
                    if max(math.dist(a,b) for a,b in zip(points,other['points'][::-1])) > SHARED_ROUTE_TOLERANCE:
                        continue
                    curve_issues.append({'a':other['edge'],'b':title,'kind':kind,
                                         'control_points':points})
                    edge_pairs.add(tuple(sorted((other['edge'],title))))
                curves[key].append({'edge':title,'direction':direction,'points':points})
    return {'straight_segments':line_count,'bezier_segments':curve_count,
            'opposing_straight_overlaps':len(straight_issues),
            'opposing_curve_overlaps':len(curve_issues),'opposing_edge_pairs':len(edge_pairs),
            'minimum_overlap_points':SHARED_ROUTE_MINIMUM},straight_issues,curve_issues


def _shared_arc(kind, p, q):
    """Test for a common interval, excluding a crossing or isolated contact."""
    tol = SHARED_ROUTE_TOLERANCE
    if kind == 'L':
        (x, y), (x1, y1) = p
        length = math.hypot(x1-x, y1-y)
        if length <= tol:
            return False
        dx, dy = (x1-x)/length, (y1-y)/length
        if any(abs(dx*(b-y) - dy*(a-x)) > tol for a, b in q):
            return False
        low, high = sorted(dx*(a-x) + dy*(b-y) for a, b in q)
        return min(length, high) - max(0, low) > tol

    if kind == 'Q':
        # The atlas bends are quadratic. For P(t) = A t² + B t + C,
        # project perpendicular to A to recover t on the entire parabola.
        # This also recognizes a bend split at different SVG command knots.
        a = tuple(x-2*y+z for x,y,z in zip(*p))
        b = tuple(2*(y-x) for x,y in zip(p[0],p[1]))
        det = a[0]*b[1] - a[1]*b[0]
        if abs(det) <= 1e-10:
            x,y = q[0]
            cross = (q[1][0]-x)*(q[2][1]-y) - (q[1][1]-y)*(q[2][0]-x)
            return abs(cross) <= 1e-10 and _shared_arc('L', (p[0],p[2]), (q[0],q[2]))
        def parameter(v):
            return (a[0]*(v[1]-p[0][1]) - a[1]*(v[0]-p[0][0])) / det
        first, last = parameter(q[0]), parameter(q[2])
        low, high = sorted((first, last))
        if min(1., high) - max(0., low) <= 1e-8:
            return False
        middle = tuple((x+2*y+z)/4 for x,y,z in zip(*q))
        for t, point in ((first,q[0]), ((first+last)/2,middle), (last,q[2])):
            expected = tuple((i*t+j)*t+k for i,j,k in zip(a,b,p[0]))
            if math.dist(expected,point) > tol:
                return False
        return True
    # Historical cubic paths are never generated by the atlas router.
    return any(all(math.dist(x,y) <= tol for x,y in zip(p,r)) for r in (q,q[::-1]))


def _incident_routes(edges):
    """Check each pair that can be highlighted blue and orange together."""
    incoming, outgoing = collections.defaultdict(list), collections.defaultdict(list)
    for edge in edges:
        source, target = edge['title'].split('->')
        segments = []
        for kind, points in edge.get('primitives', ()):
            if math.dist(points[0], points[-1]) <= SHARED_ROUTE_TOLERANCE:
                continue
            xs, ys = zip(*points)
            segments.append((kind, points, (min(xs), min(ys), max(xs), max(ys))))
        incoming[target].append((edge['title'], segments))
        outgoing[source].append((edge['title'], segments))
    defects, pairs = [], 0
    for node, ins in incoming.items():
        for source, left in ins:
            for target, right in outgoing.get(node, ()):
                pairs += 1
                for kind, p, box in left:
                    for other, q, obox in right:
                        if kind != other or not _bounds_overlap(box, obox, -SHARED_ROUTE_TOLERANCE):
                            continue
                        if _shared_arc(kind, p, q):
                            defects.append(dict(node=node, incoming=source, outgoing=target,
                                                kind=kind, segment_a=p, segment_b=q))
    return pairs, defects


def audit_geometry(svgRoot, data, classification=None):
    """Return counts, exact issue records and endpoint maxima without mutation.

    ``svgRoot`` is an ElementTree SVG root. ``data`` is milestones.json's decoded
    object; ``classification`` is layout_areas.json's decoded object, or None
    for one genuinely ungrouped DAG. Ungrouped validation requires zero frames
    and applies prerequisite ordering to the entire graph. No status,
    evidence, mathematical statement or dependency is rewritten.
    """
    issues = collections.defaultdict(list)
    ungrouped = classification is None
    if ungrouped:
        classification = {'areas': []}
    report = {"counts": {}, "issues": issues, "endpoint_maxima": {"start_gap": 0., "arrow_gap": 0.}}
    report['direction_checks'] = dict(bottom_exits=0, top_entries=0,
                                      downward_departures=0, downward_arrivals=0)
    groups = _read_svg(svgRoot)
    style = svgRoot.get('data-arrow-geometry')
    if style:
        report['arrow_geometry'] = {'style':style,'edges':len(groups['edge'])}
        for edge in groups['edge']:
            commands = edge.get('commands',())
            if edge['geometry'] != style or not set(commands) <= set('MLQ') or commands.count('M') != 1:
                issues['inconsistent_arrow_geometry'].append({'edge':edge['title'],
                    'geometry':edge['geometry'],'commands':edge.get('commands')})
    if style == 'atlas-quadratic-v1':
        # Permit small serialization errors in narrow bend windows. Every join
        # in the source atlas has continuous tangent direction.
        checked, maximum = 0, 0.
        for edge in groups['edge']:
            for segments in edge.get('segment_tangents',()):
                for index,(left,right) in enumerate(zip(segments,segments[1:])):
                    before,after = left[1],right[0]
                    cosine = sum(a*b for a,b in zip(before,after))/(math.hypot(*before)*math.hypot(*after))
                    angle = math.degrees(math.acos(max(-1.,min(1.,cosine))))
                    checked += 1
                    maximum = max(maximum,angle)
                    if angle > .25:
                        issues['sharp_arrow_join'].append({'edge':edge['title'],
                            'junction':index,'angle_degrees':angle})
        report['arrow_geometry'].update(joins_checked=checked,maximum_join_angle=maximum)
    nodes = {n["title"]: n for n in groups["node"]}
    panels = {p["id"].removeprefix("panel-"): p for p in groups["proof-panel"]}
    areas = {a["id"].removeprefix("area-"): a for a in groups["proof-area"]}
    records = {n["id"]: n for n in data["nodes"]}
    memberships = [(node, p["id"], a["id"]) for a in classification["areas"]
                   for p in a["panels"] for node in p["nodeIds"]]
    panel_of = {node: panel for node, panel, area in memberships}
    area_of = {node: area for node, panel, area in memberships}
    if ungrouped:
        panel_of = {key: 'global' for key in records}
    expected_panels = {p["id"] for a in classification["areas"] for p in a["panels"]}
    expected_areas = {a["id"] for a in classification["areas"]}
    expected_edges = {(dep, n["id"]) for n in records.values() for dep in n["needs"]}
    edge_pairs = [tuple(e["title"].split("->")) if e["title"] else () for e in groups["edge"]]
    actual_edges = set(edge_pairs)
    report["counts"].update(nodes=len(groups["node"]), edges=len(groups["edge"]),
                            panels=len(groups["proof-panel"]), areas=len(groups["proof-area"]))
    inventories = [("nodes", set(records), set(nodes), len(nodes), len(groups["node"])),
                   ("panels", expected_panels, set(panels), len(panels), len(groups["proof-panel"])),
                   ("areas", expected_areas, set(areas), len(areas), len(groups["proof-area"])),
                   ("edges", expected_edges, actual_edges, len(actual_edges), len(edge_pairs))]
    for name, expected, actual, unique_count, count in inventories:
        if expected != actual or unique_count != count:
            issues["inventory"].append({"kind": name, "missing": sorted(expected - actual),
                                        "extra": sorted(actual - expected), "duplicates": count - unique_count})
    if len(records) != len(data["nodes"]):
        issues["inventory"].append({"kind": "mathematical nodes", "duplicates": len(data["nodes"]) - len(records)})
    if not ungrouped and (len(memberships) != len(panel_of) or set(panel_of) != set(records)):
        issues["inventory"].append({"kind": "panel membership", "duplicates": len(memberships) - len(panel_of),
                                    "missing": sorted(set(records) - set(panel_of)), "extra": sorted(set(panel_of) - set(records))})
    for name, entries in groups.items():
        if name == "edge":
            continue
        for entry in entries:
            if "shape" not in entry:
                issues["missing_shape"].append({"group": entry["id"]})
    if issues:
        report["issue_counts"] = {key: len(value) for key, value in issues.items()}
        return report
    sharing, straight_overlaps, curve_overlaps = _opposing_routes(groups['edge'])
    report['route_sharing'] = sharing
    pairs, conflicts = _incident_routes(groups['edge'])
    sharing['input_output_pairs_checked'] = pairs
    sharing['input_output_overlaps'] = len(conflicts)
    if conflicts:
        issues['input_output_route_overlap'].extend(conflicts)
    if straight_overlaps:
        issues['opposing_straight_route_overlap'].extend(straight_overlaps)
    if curve_overlaps:
        issues['opposing_curve_route_overlap'].extend(curve_overlaps)
    viewbox = list(map(float, svgRoot.get("viewBox").replace(",", " ").split()))
    vx, vy, width, height = viewbox
    view = (vx, vy, vx + width, vy + height)
    for key, node in nodes.items():
        bounds = node["shape"]["bounds"]
        if not ungrouped:
            panel = panels[panel_of[key]]["shape"]["bounds"]
            overflow = [max(0, panel[0] - bounds[0]), max(0, panel[1] - bounds[1]),
                        max(0, bounds[2] - panel[2]), max(0, bounds[3] - panel[3])]
            if max(overflow) > 1:
                issues["node_outside_panel"].append({"node": key, "panel": panel_of[key], "overflow": overflow})
            if bounds[1] < panel[1] + 36:
                issues["node_in_panel_heading"].append({"node": key, "panel": panel_of[key]})
        if bounds[0] < view[0] or bounds[1] < view[1] or bounds[2] > view[2] or bounds[3] > view[3]:
            issues["node_outside_viewbox"].append({"node": key})
    for name, group in (("node", nodes), ("panel", panels), ("area", areas)):
        items = list(group.items())
        for i, (aid, a) in enumerate(items):
            for bid, b in items[i + 1:]:
                if (_bounds_overlap(a["shape"]["bounds"], b["shape"]["bounds"], .5) and
                        _convex_overlap(a["shape"]["polygon"], b["shape"]["polygon"], .5)):
                    issues[name + "_overlap"].append({"a": aid, "b": bid})
    for name, group in (("panel", panels), ("area", areas)):
        for key, entry in group.items():
            bounds = entry["shape"]["bounds"]
            if (bounds[0] < view[0] - 1 or bounds[1] < view[1] - 1 or
                    bounds[2] > view[2] + 1 or bounds[3] > view[3] + 1):
                issues[name + "_outside_viewbox"].append({name: key})
    for area in classification["areas"]:
        area_bounds = areas[area["id"]]["shape"]["bounds"]
        for panel in area["panels"]:
            bounds = panels[panel["id"]]["shape"]["bounds"]
            if bounds[1] < area_bounds[1] + 58:
                issues["panel_in_area_heading"].append({"panel": panel["id"], "area": area["id"]})
            if (bounds[0] < area_bounds[0] - 1 or bounds[1] < area_bounds[1] - 1 or
                    bounds[2] > area_bounds[2] + 1 or bounds[3] > area_bounds[3] + 1):
                issues["panel_outside_area"].append({"panel": panel["id"], "area": area["id"]})
    ancestor_cache = {}
    visiting = set()
    def ancestors(key):
        if key in visiting:
            raise GeometryError(f"Cyclic mathematical dependency while auditing geometry: {key}")
        if key not in ancestor_cache:
            visiting.add(key)
            result = set(records[key]["needs"])
            for dep in records[key]["needs"]:
                if dep not in records:
                    raise GeometryError(f"Unknown mathematical prerequisite: {dep}")
                result.update(ancestors(dep))
            visiting.remove(key)
            ancestor_cache[key] = result
        return ancestor_cache[key]
    for target in records:
        for source in sorted(ancestors(target)):
            if panel_of[source] != panel_of[target]:
                continue
            source_shape, target_shape = nodes[source]["shape"], nodes[target]["shape"]
            clearance = target_shape["bounds"][1] - source_shape["bounds"][3]
            if clearance < ORDER_CLEARANCE:
                kind = "direct" if (source, target) in expected_edges else "transitive"
                issues["prerequisite_not_above"].append({"source": source, "target": target,
                    "panel": panel_of[source], "kind": kind, "vertical_clearance": clearance})
    cell = 180
    grid = collections.defaultdict(set)
    for key, node in nodes.items():
        x0, y0, x1, y1 = node["shape"]["bounds"]
        for x in range(math.floor(x0 / cell), math.floor(x1 / cell) + 1):
            for y in range(math.floor(y0 / cell), math.floor(y1 / cell) + 1):
                grid[x, y].add(key)
    crossing_edges = crossing_pairs = own_excursions = 0
    for edge in groups["edge"]:
        source, target = edge["title"].split("->")
        paths = edge.get("paths", [])
        if len(paths) != 1 or len(paths[0]) < 2:
            issues["invalid_route"].append({"edge": edge["title"], "paths": len(paths)})
            continue
        route = paths[0]
        route_bounds = _bounds(route)
        if (route_bounds[0] < view[0] - 1 or route_bounds[1] < view[1] - 1 or
                route_bounds[2] > view[2] + 1 or route_bounds[3] > view[3] + 1):
            issues["route_outside_viewbox"].append({"source": source, "target": target, "bounds": route_bounds})
        start, end = route[0], route[-1]
        arrows = edge.get("arrow_points", [])
        if not arrows:
            issues["missing_arrowhead"].append({"edge": edge["title"]})
            continue
        head_gap = min(_boundary_distance(end, {"kind": "polygon", "polygon": p})
                       for p in edge["arrow_polygons"])
        if head_gap > 1.5:
            issues["disconnected_arrowhead"].append({"source": source, "target": target, "path_to_head_gap": head_gap})
        # Graphviz puts the tip second; hand-authored routes may put it first.
        # The actual tip is furthest forward along the final nonzero tangent.
        initial_tangent, tangent = edge["path_tangents"][0]
        if initial_tangent is None or tangent is None:
            issues["invalid_route"].append({"edge": edge["title"], "reason": "zero terminal tangent"})
            continue
        tip = max(arrows, key=lambda p: (p[0] - end[0]) * tangent[0] + (p[1] - end[1]) * tangent[1])
        source_shape, target_shape = nodes[source]["shape"], nodes[target]["shape"]
        south = source_shape["cx"], source_shape["bounds"][3]
        north = target_shape["cx"], target_shape["bounds"][1]
        if math.dist(start, south) > ENDPOINT_TOLERANCE:
            issues["source_not_bottom"].append({"source": source, "target": target,
                                                "start": start, "expected_south_port": south})
        else:
            report['direction_checks']['bottom_exits'] += 1
        if math.dist(tip, north) > ENDPOINT_TOLERANCE:
            issues["target_not_top"].append({"source": source, "target": target,
                                            "tip": tip, "expected_north_port": north})
        else:
            report['direction_checks']['top_entries'] += 1
        for role, vector in (("source", initial_tangent), ("target", tangent)):
            cosine = vector[1] / math.hypot(*vector)
            if vector[1] <= 0:
                issues[role + "_tangent_not_down"].append({"source": source, "target": target,
                    "tangent": vector, "downward_cosine": cosine})
            else:
                check = 'downward_departures' if role == 'source' else 'downward_arrivals'
                report['direction_checks'][check] += 1
        start_gap = _boundary_distance(start, nodes[source]["shape"])
        arrow_gap = _boundary_distance(tip, nodes[target]["shape"])
        report["endpoint_maxima"]["start_gap"] = max(report["endpoint_maxima"]["start_gap"], start_gap)
        report["endpoint_maxima"]["arrow_gap"] = max(report["endpoint_maxima"]["arrow_gap"], arrow_gap)
        if max(start_gap, arrow_gap) > ENDPOINT_TOLERANCE:
            issues["detached_endpoint"].append({"source": source, "target": target,
                                                "start_gap": start_gap, "arrow_gap": arrow_gap})
        for role, key in (("source", source), ("target", target)):
            radius = min(_segment_radius(a, b, nodes[key]["shape"]) for a, b in zip(route, route[1:]))
            if radius < SELF_RADIUS:
                own_excursions += 1
                issues["route_through_own_" + role].append({"source": source, "target": target,
                                                            "minimum_normalized_radius": radius})
        touched = {}
        for a, b in zip(route, route[1:]):
            box = _bounds((a, b))
            candidates = set()
            for x in range(math.floor(box[0] / cell), math.floor(box[2] / cell) + 1):
                for y in range(math.floor(box[1] / cell), math.floor(box[3] / cell) + 1):
                    candidates.update(grid.get((x, y), ()))
            for key in candidates - {source, target}:
                shape = nodes[key]["shape"]
                if not _bounds_overlap(box, shape["bounds"]):
                    continue
                radius = _segment_radius(a, b, shape)
                if radius < OBSTACLE_RADIUS:
                    touched[key] = min(radius, touched.get(key, 2))
        if touched:
            crossing_edges += 1
            crossing_pairs += len(touched)
            issues["route_crosses_unrelated_node"].append({"source": source, "target": target,
                "cross_panel": panel_of[source] != panel_of[target],
                "crossings": [{"node": key, "minimum_normalized_radius": value}
                              for key, value in sorted(touched.items())]})
    report["counts"].update(crossing_edges=crossing_edges, crossing_pairs=crossing_pairs,
                            own_node_excursions=own_excursions)
    report["issue_counts"] = {key: len(value) for key, value in sorted(issues.items())}
    return report


def assert_geometry(svgRoot, data, classification=None):
    """Return the audit report or raise GeometryError with precise first cases."""
    report = audit_geometry(svgRoot, data, classification)
    if report["issue_counts"]:
        summaries = [f"{count} {key}" for key, count in report["issue_counts"].items()]
        cases = []
        for key, entries in report["issues"].items():
            for entry in entries[:2]:
                cases.append(f"{key}: {entry}")
        raise GeometryError("Blueprint geometry failed: " + "; ".join(summaries) +
                            ". First cases: " + "; ".join(cases), report)
    return report
