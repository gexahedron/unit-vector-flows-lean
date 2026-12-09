module

public import JainFirst.StripBubble3Analytic
public import JainFirst.StripBubble4Native
public import JainFirst.StripBubble4Rescaling
public import JainFirst.StripBubble4ClosedEdge
public import JainFirst.StripBubble4Plane
public import JainFirst.StripBubble4Terminal
public import JainFirst.StripBubble4Triangle
public import JainFirst.StripBubble4Sphere
public import JainFirst.StripBubble4Blowup
public import JainFirst.StripBubble4Gradient
public import JainFirst.StripBubble4Stopping

/-!
# Native half-plane bubbles and closed-edge convergence

Actual native derivative blow-up at a closed edge constructs a nonconstant
`J₀` disc or sphere with bounded area. Disc footprints are compact, shrink and
carry the full disc area. Joint source and target coefficient estimates give
same-sequence higher convergence at either closed edge, requiring the fixed
structure only at the boundary slice. Below `2π`, all native triangle strips
in the budget have a uniform embedded gradient bound near each edge point.

Contained full-mass footprints give actual residual-region steps. The triangle
sphere and disc gaps give an explicit weighted finite stopping bound. General residual
concentration, scale separation and common-subsequence assembly are not claimed
by the relational stopping theorem.
-/
