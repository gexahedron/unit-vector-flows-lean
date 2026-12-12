"""One obstacle router and snark-atlas bend geometry for every dependency.

Called only during explicit relayouts. The mathematical graph and node geometry
are inputs: only paths and arrowheads are replaced. A rectilinear grid keeps
routes outside node bounding boxes and title labels; cardinal ports attach to
the actual node boundaries, exiting south and entering north. There is
deliberately no unsafe straight fallback.
"""

from collections import defaultdict
import heapq
import math
import xml.etree.ElementTree as ET

from arrow_geometry import CORNER_TRIM, HEAD_HEIGHT, HEAD_LENGTH, STYLE, path_d

NS = '{http://www.w3.org/2000/svg}'
STEP = 10
CLEARANCE = 5


def compact(points):
    result = []
    for point in points:
        if result and math.dist(point, result[-1]) < .001:
            continue
        while len(result) >= 2:
            a, b = result[-2:]
            if abs((b[0]-a[0])*(point[1]-b[1]) -
                   (b[1]-a[1])*(point[0]-b[0])) > .001:
                break
            # Do not erase a turn back on the same axis.
            if (b[0]-a[0])*(point[0]-b[0]) + (b[1]-a[1])*(point[1]-b[1]) < 0:
                break
            result.pop()
        result.append(point)
    return result


def intersects(a, b, rect):
    """Closed line segment / rectangle intersection (Liang--Barsky)."""
    lo, hi = 0., 1.
    for start, delta, low, high in ((a[0], b[0]-a[0], rect[0], rect[2]),
                                   (a[1], b[1]-a[1], rect[1], rect[3])):
        if abs(delta) < 1e-10:
            if start < low or start > high:
                return False
        else:
            left, right = sorted(((low-start)/delta, (high-start)/delta))
            lo, hi = max(lo, left), min(hi, right)
            if lo > hi:
                return False
    return True


class Router:
    def __init__(self, width, height, obstacles):
        self.cols, self.rows = math.floor(width/STEP)+1, math.floor(height/STEP)+1
        self.obstacles = obstacles
        self.blocked = bytearray(self.cols*self.rows)
        # A lane may carry several arrows in one direction, but never both.
        # Entries index the smaller cell of a horizontal/vertical grid link.
        self.flow = [bytearray(self.cols*self.rows), bytearray(self.cols*self.rows)]
        # A link used on the way into a node is unavailable on the way
        # out, even when both paths run in the same compass direction.
        self.inputs = defaultdict(lambda: (set(), set()))
        self.outputs = defaultdict(lambda: (set(), set()))
        for _, (x0, y0, x1, y1) in obstacles:
            for row in range(max(0, math.ceil(y0/STEP)), min(self.rows-1, math.floor(y1/STEP))+1):
                first = max(0, math.ceil(x0/STEP))
                last = min(self.cols-1, math.floor(x1/STEP))
                if last >= first:
                    offset = row*self.cols + first
                    self.blocked[offset:offset+last-first+1] = b'\1'*(last-first+1)

    def point(self, cell):
        return (cell % self.cols*STEP, cell//self.cols*STEP)

    def forbidden(self, source, target):
        return tuple(self.inputs[source][axis] | self.outputs[target][axis]
                     for axis in (0, 1))

    def permits(self, start, end, forbidden):
        axis = 0 if abs(end-start) == 1 else 1
        reverse = 2 if end > start else 1
        cell = min(start, end)
        return self.flow[axis][cell] != reverse and cell not in forbidden[axis]

    def links(self, points):
        """Grid links covered by a route, including partial port-stub links."""
        for a,b in zip(points,points[1:]):
            axis = 0 if abs(a[1]-b[1]) < 1e-6 else 1
            fixed = a[1-axis]/STEP
            if abs(fixed-round(fixed)) > 1e-6:
                continue  # An off-grid vertical port cannot coincide with a grid lane.
            low,high = sorted((a[axis]/STEP,b[axis]/STEP))
            direction = 1 if b[axis] > a[axis] else 2
            for variable in range(math.floor(low+1e-7),math.ceil(high-1e-7)):
                cell = round(fixed)*self.cols+variable if axis == 0 else variable*self.cols+round(fixed)
                yield axis,cell,direction

    def can_reserve(self, points):
        return all(self.flow[axis][cell] in (0,direction)
                   for axis,cell,direction in self.links(points))

    def reserve(self, points, source=None, target=None):
        """Reserve directed links, including stubs at both ends of a dependency."""
        assert self.can_reserve(points), 'Opposing reserved routing lanes'
        for axis,cell,direction in self.links(points):
            if source is not None and target is not None:
                assert cell not in self.inputs[source][axis] and cell not in self.outputs[target][axis], (
                    f'Input and output share a routing lane on {source} -> {target}')
                self.outputs[source][axis].add(cell)
                self.inputs[target][axis].add(cell)
            self.flow[axis][cell] = direction

    def clear_stub(self, points, own):
        for key, rect in self.obstacles:
            if key != own and any(intersects(a, b, rect) for a, b in zip(points, points[1:])):
                return False
        return True

    def port(self, key, bounds, south, peers=()):
        x0, y0, x1, y1 = bounds
        tip = ((x0+x1)/2, y1 if south else y0)
        dy = 1 if south else -1
        # The anchor lies outside the inflated box, not merely outside the
        # ellipse. Outward rounding keeps the full stub in its routing lane.
        py = tip[1]+dy*(CLEARANCE+STEP)
        row = math.ceil(py/STEP) if south else math.floor(py/STEP)
        # Prefer the nearest grid column: close, aligned nodes then connect
        # without tiny loops caused by forcing their ports onto opposite sides.
        # If facing stubs oppose, try the other column or a clear adjacent row.
        columns = list(dict.fromkeys((round(tip[0]/STEP),math.floor(tip[0]/STEP),math.ceil(tip[0]/STEP))))
        # A port belongs to every edge in its fan. Allow the next
        # row if a second fan would mix input and output at a peer.
        conflicts = [self.forbidden(key, p) if south else self.forbidden(p, key)
                     for p in peers]
        for candidate_row in (row,row-dy,row+dy,row+2*dy,row+3*dy):
            for col in columns:
                if not (0 <= col < self.cols and 0 <= candidate_row < self.rows):
                    continue
                cell = candidate_row*self.cols+col
                anchor = self.point(cell)
                if dy*(anchor[1]-tip[1]) <= CLEARANCE:
                    continue
                stub = compact([tip,(tip[0],anchor[1]),anchor])
                directed = stub if south else stub[::-1]
                if (not self.blocked[cell] and self.clear_stub(stub,key) and
                        self.can_reserve(directed) and
                        all(cell_id not in busy[axis] for axis, cell_id, _ in self.links(directed)
                            for busy in conflicts)):
                    return cell,stub,(0,dy)
        raise AssertionError(f'No unobstructed {"bottom exit" if south else "top entrance"} on {key}')

    def search(self, start, end, source=None, target=None):
        forbidden = self.forbidden(source, target)
        if start == end:
            return [self.point(start)]
        # Try both simple elbows before searching the grid.
        sx, sy = start % self.cols, start//self.cols
        tx, ty = end % self.cols, end//self.cols
        for mx, my in ((sx,ty), (tx,sy)):
            cells = []
            x, y = sx, sy
            for ex, ey in ((mx,my), (tx,ty)):
                while (x,y) != (ex,ey):
                    cells.append(y*self.cols+x)
                    x += (ex > x)-(ex < x)
                    y += (ey > y)-(ey < y)
            cells.append(end)
            if (not any(self.blocked[cell] for cell in cells) and
                    all(self.permits(a,b,forbidden) for a,b in zip(cells,cells[1:]))):
                return compact([self.point(start), (mx*STEP,my*STEP), self.point(end)])
        # Axis is part of the state: avoid unnecessary bends without sacrificing
        # clearance. Weighted Manhattan chooses a short deterministic route in
        # open regions instead of exhaustively visiting a large empty rectangle.
        def distance(cell):
            return abs(cell % self.cols-tx) + abs(cell//self.cols-ty)
        best, parent, queue = {}, {}, []
        for axis in (0,1):
            state = start*2+axis
            best[state] = 0.
            heapq.heappush(queue, (1.15*distance(start), 0., state))
        expansions = 0
        while queue:
            _, negative_cost, state = heapq.heappop(queue)
            cost = -negative_cost
            if cost > best.get(state, math.inf)+1e-8:
                continue
            cell, axis = divmod(state,2)
            if cell == end:
                path = [self.point(cell)]
                while state in parent:
                    state = parent[state]
                    path.append(self.point(state//2))
                return compact(path[::-1])
            expansions += 1
            if expansions > 350000:
                return None
            x, y = cell % self.cols, cell//self.cols
            for dx, dy, next_axis in ((1,0,0),(-1,0,0),(0,1,1),(0,-1,1)):
                if not (0 <= x+dx < self.cols and 0 <= y+dy < self.rows):
                    continue
                neighbor = cell+dy*self.cols+dx
                if self.blocked[neighbor]:
                    continue
                if not self.permits(cell,neighbor,forbidden):
                    continue
                next_state = neighbor*2+next_axis
                next_cost = cost+1+(0.6 if axis != next_axis else 0)
                if next_cost+1e-8 >= best.get(next_state, math.inf):
                    continue
                best[next_state], parent[next_state] = next_cost, state
                heapq.heappush(queue, (next_cost+1.15*distance(neighbor), -next_cost, next_state))
        return None


def route_edges(graph, areas, width, height):
    panel_of = {key: p['id'] for a in areas for p in a['panels'] for key in p['nodeIds']}
    nodes, obstacles = {}, []
    # Coordinates are screen coordinates until serialization. Graphviz's root
    # group is translated by height; all node shapes have no local transforms.
    for group in graph:
        if group.get('class') != 'node':
            continue
        assert not group.get('transform'), 'Unexpected transformed node'
        key = group.find(NS+'title').text
        ellipse = group.find('.//'+NS+'ellipse')
        if ellipse is not None:
            cx, cy, rx, ry = (float(ellipse.get(k)) for k in ('cx','cy','rx','ry'))
            bounds = (cx-rx,cy+height-ry,cx+rx,cy+height+ry)
        else:
            polygon = group.find('.//'+NS+'polygon')
            points = [tuple(map(float,p.split(','))) for p in polygon.get('points').split()]
            bounds = (min(p[0] for p in points), min(p[1] for p in points)+height,
                      max(p[0] for p in points), max(p[1] for p in points)+height)
        nodes[key] = bounds
        x0,y0,x1,y1 = bounds
        obstacles.append((key,(x0-CLEARANCE,y0-CLEARANCE,x1+CLEARANCE,y1+CLEARANCE)))
    # Read the saved header geometry, so route-only updates also work on the
    # frozen graph without regenerating or shifting any node, panel or area.
    for group in graph:
        role = group.get('class')
        if role not in ('proof-area','proof-panel'):
            continue
        text, rect = group.find(NS+'text'), group.find(NS+'rect')
        x,y = float(text.get('x')),float(text.get('y'))+height
        area = role == 'proof-area'
        label_width = min(float(rect.get('width'))-(56 if area else 36),
                          len(text.text)*float(text.get('font-size'))*.62)
        obstacles.append(('@'+group.get('id'),
                          (x-4,y-(42 if area else 19),x+label_width+4,y+(12 if area else 7))))
    router = Router(width,height,obstacles)
    exits, entrances = {}, {}
    edges = [group for group in graph if group.get('class') == 'edge']
    parents, children = defaultdict(list), defaultdict(list)
    for group in edges:
        source, target = group.find(NS+'title').text.split('->')
        parents[target].append(source)
        children[source].append(target)
    # Reserve both ports for every dependency before routing any middle.
    for group in edges:
        source, target = group.find(NS+'title').text.split('->')
        if source not in exits:
            exits[source] = router.port(source, nodes[source], True, children[source])
            for child in children[source]:
                router.reserve(exits[source][1], source, child)
        if target not in entrances:
            entrances[target] = router.port(target, nodes[target], False, parents[target])
            for parent in parents[target]:
                router.reserve(entrances[target][1][::-1], parent, target)
    routed, bends, cross_panel = 0, 0, 0
    for group in edges:
        source, target = group.find(NS+'title').text.split('->')
        start, end = exits[source], entrances[target]
        middle = router.search(start[0], end[0], source, target)
        assert middle is not None, f'No obstacle-free route: {source} -> {target}'
        router.reserve(middle, source, target)
        path = compact(start[1]+middle+end[1][::-1])
        tip = path[-1]
        # Cardinal outward direction at target; arrow points inward.
        dx,dy = end[2]
        base = (tip[0]+dx*HEAD_LENGTH,tip[1]+dy*HEAD_LENGTH)
        triangle = [(base[0]-dy*HEAD_HEIGHT/2,base[1]+dx*HEAD_HEIGHT/2),tip,
                    (base[0]+dy*HEAD_HEIGHT/2,base[1]-dx*HEAD_HEIGHT/2)]
        shape = group.find(NS+'path')
        shape.set('d',path_d(path,y_offset=-height))
        shape.set('stroke-linejoin','round')
        arrow = group.find(NS+'polygon')
        assert arrow is not None, 'Dependency arrowhead missing'
        arrow.set('points', ' '.join(f'{x:.3f},{y-height:.3f}' for x,y in triangle))
        group.attrib.pop('transform',None)
        group.set('opacity','.72' if panel_of[source] == panel_of[target] else '.28')
        group.set('data-obstacle-routed','true')
        group.set('data-arrow-geometry',STYLE)
        group.set('data-direction-separated','true')
        routed += 1
        cross_panel += panel_of[source] != panel_of[target]
        bends += len(path)-2
    return {'edges':routed, 'cross_panel_edges':cross_panel, 'bends':bends,
            'grid_step':STEP, 'clearance':CLEARANCE, 'geometry':STYLE, 'corner_trim':CORNER_TRIM}
