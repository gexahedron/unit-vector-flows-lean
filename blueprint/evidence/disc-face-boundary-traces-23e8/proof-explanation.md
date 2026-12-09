# Mathematical explanation: exact boundary traces of the retained disc-face tubes

## The statement on the same retained family

This contribution proves the mathematical statement recorded by the action
`collar-coverage--disc-slice-boundary-traces`. Its principal declaration is
`JainFirst.Unconditional.DiscFaceBoundaryTraces.exists_joint_boundary_coordinates`
in `JainFirst/Unconditional/DiscFaceBoundaryTraces/Main.lean`:

```lean
(W : RetainedJointOriginalDiscW P δ)
(U : RetainedJointOriginalUniformFrames W) :
∃ r > (0 : ℝ), r < W.radius ∧
  OrdinaryBoundaryCoordinatesAt W r ∧ TrineBoundaryCoordinatesAt W r
```

Here `W` is supplied by the caller and remains fixed. For an ordinary row,
the native section is literally
`(W.ordinaryMeasured stage c node ε hε).native`; for a local-S row it is
literally `(W.trineMeasured x faceSide b node ε hε).native`. Write this
section as `N`, its original fibre map at a boundary point as
`f(v) = N.tube.tube ((s, if side then 1 else 0), v)`, its original plane as
`Q = N.chart.planes side s`, and the corresponding original brane support
as `S`. The conclusion supplies both

\[
\|v\|<r \quad\Longrightarrow\quad
\bigl(f(v)\in S\;\Longleftrightarrow\;v\in Q\bigr)
\]

and the stronger ambient inverse statement

\[
y\in S,\quad d(y,f(0))<r
\quad\Longrightarrow\quad
\exists!\,v\in B(0,N.\mathrm{tube}.\mathrm{radius}),\ f(v)=y,
\qquad v\in Q.
\]

The precise uniqueness domain is the **full original tube ball**. These
two conclusions are the fields `trace_iff` and `inverse` of
`ExactBoundaryCoordinates` in `SpatialBoundary.lean`. The proof retains
the original tube, plane, frame, physical representatives, datum, and
weight; it does not select a replacement family.

The single radius is chosen **before** every ordinary stage, face,
attaching node, positive disc scale, boundary side, and longitudinal
coordinate, and before the corresponding local-S choices. The ordinary
brane is `mixedStageBoundaryBrane G φ stage side`, definitionally the
original vertex brane on the lower side and `nativeStageBrane stage` on
the upper side. The local-S brane is `trineArcBrane side`. These literal
maps and branes are expanded in the independent statement
`retained_joint_boundary_original_contract` in `Consumer.lean`.

## Why the radius is uniform

The existing packet `U` provides fixed numbers `R = U.radius > 0` and
`L = U.bound > 0`, with `R < W.radius`. Its `ordinaryInverse` and
`trineInverse` fields imply, for each actual fibre map and every
`v ∈ ball 0 R`,

\[
d(f(v),f(0))\le L\|v\|,
\qquad
\|v\|\le L\,d(f(v),f(0)).
\]

The generic theorem `exists_uniform_plane_image_radius` in
`CompactPlaneImage.lean` chooses an ambient radius using only the fixed
brane's uniform local connectedness, a plane-ball radius `a > 0`, and
`L`. Its quantifiers place this radius before both `f` and `Q`.

For `y` on the brane sufficiently close to `f(0)`, uniform local
connectedness supplies a connected subset `C` of the brane containing
both points. Its diameter is at most `(a / 2) / (L + 1)`. Let

\[
K=Q\cap\overline{B}(0,a),\qquad A=C\cap f(K).
\]

The finite-dimensional closed plane ball `K` is compact. Continuity of
the actual fibre map on this ball makes `f(K)` compact and hence closed,
so `A` is closed relative to `C`. If `f(v) ∈ C` with `v ∈ K`, the inverse
bound and the diameter estimate give `‖v‖ ≤ a/2 < a`. Thus every such
representative lies strictly inside the plane ball. The deliberately
smaller diameter handles the non-strict bound supplied by the local
connectedness theorem.

At each interior representative, the image of the open plane ball is a
neighbourhood in the brane. Consequently `A` is also relatively open in
`C`. It contains `f(0)`, and connectedness gives `A = C`. In particular,
`y` has an actual preimage in `Q ∩ ball 0 a`. No inverse reader or reverse
boundary implication is assumed in this argument.

`exists_uniform_fibre_trace_radii`, in the same file, applies this with
`a = R/2`. The upper bound turns a sufficiently small coefficient vector
into a point inside the uniform ambient neighbourhood. The original
fibre-map injectivity then identifies that vector with the plane-valued
preimage just obtained. This proves the reverse direction of the trace
equivalence; the existing brane-preserving property supplies the forward
direction.

## Why the original plane image is relatively open

`exists_uniform_spatial_boundary_radii` in `SpatialBoundary.lean`
discharges the relative-openness premise for the actual `SpatialStripTube`.
The tube is smooth, its recorded `tube_frame` and `tube_frame_symm` prove
injectivity of the actual fibre derivative, the retained plane maps into
the original brane, and their dimensions agree. It applies the existing
theorem `JainFirst.Floer.V4.spatialFiberBoundary_image_mem_nhdsWithin` from
`JainFirst/Floer/V4/PairExistence/SpatialFiberBoundaryOpen.lean`.
That theorem lifts the plane restriction through the smooth brane
embedding and uses the finite-dimensional local inverse theorem on the
brane carrier. This is the established geometric input to the new
compact-image argument.

`exists_ordinary_boundary_coordinates` in `Ordinary.lean` checks these
premises against the literal original rows using the
`mixedStageCompatibleCoreSpatialPlanes` and
`mixedStageCompatibleCoreSpatialCompactTube` identities.
`exists_trine_boundary_coordinates` in `Trine.lean` does the same with
`trineSpatialPlanes` and `trineSpatialCompactTube`. The uniform local
connectedness comes from the actual compact embedded branes: the existing
`mixedStageBoundaryBrane_support_uniformlyLocallyConnected` and the new
`trineBoundary_support_uniformlyLocallyConnected`.

The ordinary minimum ranges only over the finite set of pairs
`(stage : Finset E, side : Bool)`, while the local-S minimum ranges over
the two boundary sides. The joint theorem takes the minimum of these two
positive radii. There is no minimum over nodes, scales, or longitudinal
coordinates, and no compactness assertion about those parameter sets.
Their uniformity already follows from the common `R`, `L` and the generic
quantifier order.

Every `Finset E` is included, so the empty stage is included literally,
without a nonemptiness hypothesis. Each application requires only
`hε : 0 < ε`. The conclusion therefore holds for **all positive scales**,
which contains the action's sufficiently-small-positive-scale range.

## Existing inverse readers and explicit prerequisites

Suppose any supplied function `read` satisfies
`read y ∈ ball 0 N.tube.radius` and `f (read y) = y` at a nearby brane
point. The proved ambient inverse clause gives a plane-valued `v` in that
same original ball. Original full-radius injectivity forces `read y = v`,
so `read y ∈ Q`. No continuity or boundary property of `read` is needed.
`retained_joint_boundary_original_contract` in `Consumer.lean` states and
derives this consequence separately for both original families.

The primary theorem consumes the already established uniform-frame
packet `U`. The wrapper
`exists_joint_boundary_coordinates_of_physical_domains` in `Main.lean`
constructs such a packet for the same supplied `W` using the existing
`RetainedJointOriginalDiscW.exists_joint_original_uniform_frames` from
`JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWUniformFrames.lean`.
Its explicit hypotheses are `StageWeight G φ P δ`, `0 < εL`,
`εL < Real.pi`, and `W.PhysicalDomains`. The new boundary-trace result is
proved from those existing geometric inputs; it is not an assumption
that the desired boundary coordinates already exist.

## Manuscript scope and remaining work

`blueprint/math-references.json` places this exact action under
`collar-coverage--disc-coverage`, at `sec:intersection`, equation
`eq:pair-square`, in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. The manuscript
identifies the ends of the one-dimensional strip moduli space as broken
strips and Maslov-two discs on either boundary. Boundary-compatible
inverse coordinates are a prerequisite for proving coverage of those
disc ends by the retained gluing charts. The result also agrees with the
manuscript's later use of boundary-adapted tubular coordinates. This
action reveals no manuscript mismatch requiring a paper change.

The theorem establishes this pointwise boundary-coordinate prerequisite.
The downstream construction and coverage of disc collars still require
their own analytic arguments: control of the physical map relative to
the preglue, normalization, realization and norm bounds in the retained
weighted section space, nonlinear correction and uniqueness, and the
appropriate convergence and compactification statements. Their status
belongs to their separate actions. This contribution does not by itself
prove the curved differential identity or the full Jain conjecture. The
separately reported building-root encoding repair is outside this proof
and is not one of its assumptions.

This explanation records mathematical content and scope. Final executed
artifact acceptance, declaration counts, and recursive-axiom evidence
are recorded by the separate build and independent evidence review.
