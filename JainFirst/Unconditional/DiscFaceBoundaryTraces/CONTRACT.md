# Exact boundary traces of the retained disc-face tubes

## Original action

This contribution owns only `collar-coverage--disc-slice-boundary-traces`.
The contract is the action present at main commit
`1b600651636d01100578d5cb33d41c2c0622703d`:

> On one uniform positive fibre neighbourhood of the retained W, inverse
> tube coordinates of points on either original brane belong exactly to
> the corresponding retained trace plane at that boundary point, uniformly
> over the complete face carrier and sufficiently small scales.

The retained family is the original `RetainedJointOriginalDiscW P δ`.
Its actual native tubes, source planes, physical maps, datum, weight, disc
representatives and the ordinary and local-S carriers stay fixed.
The only recorded prerequisite is
`nonlinear-estimates--disc-uniform-frames`.

## Required mathematical statement

For every supplied retained W with its existing uniform frame control,
choose one positive fibre radius before the ordinary stage (including the
empty stage), face, attaching node, positive disc scale and boundary point.
On that radius the literal tube map takes a fibre vector into the original
brane if and only if the vector belongs to the literal retained trace
plane. State the resulting inverse-coordinate implication explicitly.
The ordinary and local-S conclusions must share one radius.

A proof of only the forward implication is insufficient. A radius chosen
separately after the attaching node or scale is also insufficient. A new
section family or a different boundary chart cannot discharge this action.

## Proof strategy

Use the already established uniform bounds in both directions for the
physical fibre maps. The image of a trace-plane closed ball is compact.
Inside a sufficiently small connected neighbourhood of the original brane,
the inverse bound excludes the sphere boundary of that ball. The boundary
inverse function theorem then makes this image relatively open as well as
closed. It contains the tube centre, so it contains the connected brane
neighbourhood. Original full-fibre injectivity identifies its preimage with
the supplied fibre vector. Uniform local connectedness of the finitely many
original compact branes makes the neighbourhood independent of faces,
nodes, scales and boundary points.

## Relation to the manuscript

This supplies a boundary-chart prerequisite of the minimal-disc gluing
used in the finite boundary calculation at equation `eq:pair-square` in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. It does not itself
construct a corrected strip, a disc collar, a compactification or the
curved differential identity. The manuscript's boundary-adapted tubular
charts are compatible with this converse; no manuscript change is presently
indicated by this action. The separately reported building-root encoding
defect is outside this contribution and is not an input to its proof.

## Acceptance

Keep the original action Open until the full retained-family statement,
strict fresh implementation and consumer compilation, exhaustive actual
origin and standard-three recursive axiom audit, and independent original
contract and executed-evidence reviews pass. The contribution manifest will
name every implementation and audit root. Checkpoint reuse accelerates the
build and does not establish mathematical acceptance.
