"""The snark atlas's shared quadratic bend geometry, in offline Python.

Port of prepareAtlasPath/atlasPathCommands in uis/atlas-shared/atlas-shared.mjs.
Balanced quadratic ramps blend neighboring turns, including overlapping bend
windows, and preserve a straight final arrowhead approach. The same saved SVG
path is consumed by the blueprint's SVG and Canvas renderers.
"""

STYLE = 'atlas-quadratic-v1'
CORNER_TRIM = 6
HEAD_LENGTH = 8
HEAD_HEIGHT = 5


def path_commands(points):
    """Return M/L/Q commands using the shared atlas's exact ramp construction."""
    if not points:
        return []
    offsets, turns = [0.], []
    final_leg = len(points)-1
    while final_leg > 0 and points[final_leg-1] == points[final_leg]:
        final_leg -= 1
    initial = previous = None
    for i, (a, b) in enumerate(zip(points, points[1:]), 1):
        length = abs(b[0]-a[0])+abs(b[1]-a[1])
        offset = offsets[-1]
        if not length:
            offsets.append(offset)
            continue
        span = length
        if i == final_leg and initial is not None and length < HEAD_LENGTH+CORNER_TRIM:
            lead = min(HEAD_LENGTH,length*.8)
            span = length*CORNER_TRIM/(length-lead)
        offsets.append(offset+span)
        leg = ((b[0]-a[0])/span,(b[1]-a[1])/span)
        if initial is None:
            initial = leg
        if previous is not None and previous != leg:
            turns.append((offset,CORNER_TRIM,leg[0]-previous[0],leg[1]-previous[1]))
        previous = leg
    if initial is None:
        return []
    length = offsets[-1]
    turns = [(offset,min(trim,offset,length-offset),dx,dy) for offset,trim,dx,dy in turns]
    knots = sorted({k for offset,trim,_,_ in turns for k in (offset-trim,offset+trim)})

    def at(distance):
        x,y = points[0][0]+initial[0]*distance, points[0][1]+initial[1]*distance
        for offset,trim,dx,dy in turns:
            delta = distance-offset
            if delta <= -trim:
                continue
            ramp = delta if delta >= trim else trim*((delta+trim)/(2*trim))**2
            x,y = x+dx*ramp,y+dy*ramp
        return points[-1] if distance == length else (x,y)

    start, offset = at(0), 0.
    commands = [('M',start,None)]
    for end in [k for k in knots if 0 < k < length]+[length]:
        point = at(end)
        middle = at((offset+end)/2)
        dx,dy = middle[0]-(start[0]+point[0])/2, middle[1]-(start[1]+point[1])/2
        if abs(dx)+abs(dy) < 1e-9:
            commands.append(('L',point,None))
        else:
            commands.append(('Q',point,(middle[0]+dx,middle[1]+dy)))
        start,offset = point,end
    return commands


def path_d(points, y_offset=0):
    def position(point):
        return f'{point[0]:.6f},{point[1]+y_offset:.6f}'
    return ' '.join(kind+(position(control)+' ' if control is not None else '')+position(end)
                    for kind,end,control in path_commands(points))
