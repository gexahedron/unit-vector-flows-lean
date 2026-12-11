# The composition preglue is an existing chart-splice application

## Scope and verdict

Reviewed against the recovered 43-open source tree published in PR #310
(`955a0083379ff33fa7b0405ab27ae731784b13f3`). The proposed additional
retirement is exactly
`continuation-homotopies--composition-preglue`.

**Mathematical verdict: the complete construction follows from the existing
selected endpoint geometry and generic chart-splice results.** It does not
require a new frame, Fredholm, norm, or moving-boundary theorem. This is a
reviewed proof-plan deduction, not a claim that a new specialized Lean
application has been compiled. The error, uniform-frame, inverse,
nonlinear, equation-continuity, physical-limit, class, and uniqueness
constructions keep their original independent obligations.

## Existing implementation and attribution

The original composition-preglue implementation belongs to issue #243
and draft PR #246. Its four-module PR head is
`63059797f4d0c3bce619ba41c3ae927948f96889`; its fuller seven-module
native application is preserved at
`d07d5c89c1fbaf5c796f7d0443dc8e4fffc725c4` on
`codex/composition-native-acceptance-9bf8`. That application already
implements the same native pair construction and derives the complete
finite carrier from the surviving original analytic inputs. The earlier
independent source review in that PR agrees with the construction below.

The live GitHub run 48587374105 was inspected on 11 December 2026:
attempt 1, exact source `d07d5c89`, completed with **failure** on
10 December. This proposal does not claim that its exhaustive Audit or
fresh acceptance passed, does not promote that implementation, and does
not replace the pending review with a compiler claim. The proof-plan
deduction below relies only on accepted generic sources already present
on `main`. The peer's source, ownership and pending executable acceptance
remain preserved. No new implementation of this same adapter is added.

The companion `composition-preglue-source-bindings.json` contains the exact
original action record and file hashes. Preserve the original action and
all its assumptions in the archive if this proposal is accepted. Pass its
existing prerequisites through to its surviving consumers.

## Original quantifiers and witnesses

Fix the original graph, edge, incidence enumeration and trace radius. At
each proper stage, including the empty stage, keep exactly the selected
cylindrical datum
`A = retainedData hQ W p s b`, its original endpoint branes, and the two
selected moving comparison members `K1`, `K2`. Keep the original relative
family `H_(tau,c*)` and its already selected parameter `c*`.

Let `(u1,u2)` be one of the original finite collection of index-zero
composition pairs, with common full intermediate chord `z`. The first
component occupies the left comparison window and the second the right.
They have no translation symmetry. The translates in the formula below
are the prescribed placements at those windows, not a change of
representatives or a new phase normalization.

The target action asks only for the smooth physical preglue with the
original full outer chords, both actual boundary conditions, and the
literal exterior formulas. Its finite-family threshold precedes the pair
and the neck. It does not assert that this map solves the equation or
satisfies any uniform residual estimate.

## 1. The actual matched chord and one boundary chart

`retainedData_hamiltonian_zero` in
`JainFirst/Unconditional/CylindricalAlignedMembers/Readback.lean` states
that the Hamiltonian of this exact `A` is identically zero. Consequently
`Native.Gluing.chord_constant_of_zeroHamiltonian` identifies the full
intermediate chord with its value `z_* = z(chordStart)`. This is a theorem
about the original full chord, not a replacement of it by endpoint data.

The exact outgoing or incoming lower brane and the upper trace brane are
Lagrangian and transverse at `z_*`. The actual transversality theorems
`retained_outgoing_tangent_isCompl` and
`retained_incoming_tangent_isCompl` are used in
`ContinuationBreakingPreglue/ClassesMoving.lean`, specifically
`nonempty_movingCoordinates` and `nonempty_movingCollarCoordinates`.
The incoming theorem has the original `edge notin s` hypothesis; it
therefore includes exactly the proper stages required here, including
the empty stage.

For complete clarity about the chart, use the construction already given
in `ContinuationBreakingPreglue/EndCoordinates.lean`:
`nonempty_zeroHCoordinates` takes the original chord's two boundary
points, applies `ContinuationWeight.exists_zeroHEndRateWitness` to the
actual transverse branes, and uses that witness's chart. Its fields
`hx`, `hcenter`, `hside0`, `hside1` give a smooth chart `psi` centered at
`z_*` that maps the two local boundary submanifolds to linear subspaces.
Here `hside0` and `hside1` denote the source's fields `hside₀` and
`hside₁`. The chart is selected once from the original end and chord.

If the chord-flow interface is used, instantiate the explicit
`zeroHCoordinatesOfChart`, whose forward and backward flows are both
the identity. Do not infer identity flow merely from an opaque choice
of a `ChordFlowCoordinates` record. Equivalently, use the chart directly;
no flow change of variables is then needed in the formula below.

The chart need not contain the whole of either continuation strip. Only
their two ends on a buffered compact neck must lie in its domain.

## 2. The literal map and smoothness at the seams

Write `u_i(s,t)` for `stripMap u_i.map (s,t)`, and let `beta` be the
existing `TauCeti.Floer.pregluingCutoff`. It equals one for `s <= -1`
and zero for `s >= 1`. Define

\[
U_{b,\tau}(s,t)=
\begin{cases}
u_1(s+\tau,t),&s\le -1,\\
\psi^{-1}\bigl(\beta(s)\psi(u_1(s+\tau,t))+
\beta(-s)\psi(u_2(s-\tau,t))\bigr),&-1<s<1,\\
u_2(s-\tau,t),&1\le s.
\end{cases}
\]

This is literally `StripGluing.chartPreglue`, with the original
components, common chart and parameter `tau`.
`chartPreglue_left` and `chartPreglue_right` establish the two exterior
identities without any equation or estimate hypothesis.

Both components are smooth on the closed strip by their original
`ContinuationStrip.smooth` fields. Their continuous compactified maps
and full matching chord faces give the two uniform end limits on
`[0,1]`; the chord is the same constant `z_*` by step 1.

Apply `StripGluing.eventually_commonChart_preglue_mem_target` and
`StripGluing.eventually_contMDiffOn_chartPreglue`, in
`JainFirst/StripGluingSmooth.lean`. The first gives source and target
membership on the buffered strip `[-2,2] x [0,1]` for every sufficiently
large `tau`. The second gives smoothness on the entire closed strip,
including the seams `s = -1` and `s = 1`. These theorems require only
the common chart, smoothness and actual end convergence. They do not
assume that either component solves one common autonomous equation on
its whole domain.

In particular, no convexity of the chart domain and no unproved
partition-of-unity identity for the two cutoffs is needed. The existing
target-membership theorem bounds the two terms in a small ball inside
the chart target.

## 3. The actual moving boundary

The original lower-track identities are in
`JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean`:

* `lowerTrack_left` agrees with the first comparison track at
  source coordinate `s + tau` whenever `s <= tau`.
* `lowerTrack_right` agrees with the second comparison track at
  `s - tau` whenever `1 - tau <= s`.
* `lowerTrack_middle` equals the original intermediate brane on
  `[1 - tau,tau]`.

Take `tau >= 3` in addition to the chart threshold. Then the entire
buffer `[-2,2]` lies in the autonomous middle. On `s <= -1`, the
first exterior formula and `u1.atLower` give exactly the `H_tau`
lower-track condition, using `lowerTrack_left`. On `s >= 1`, the
second formula and `u2.atLower` give the same condition using
`lowerTrack_right`.

On the neck `[-1,1]`, both shifted boundary values lie in the same
intermediate brane: `s+tau >= 1` is in the positive exact collar
of `K1`, and `s-tau <= 0` is in the negative exact collar of `K2`.
They therefore lie in the same linear boundary plane after applying
`psi`. The combination in the formula lies in this plane. The already
proved `ContinuationBreakingPreglue.chartPreglue_neck_mem` is exactly
this argument and needs boundary membership only on the neck. It
does not demand one fixed boundary for the entire moving strip.
`lowerTrack_middle` identifies this brane with the actual `H_tau`
track at the same physical source coordinate.

The first comparison's positive lower end equals the opposite
comparison's negative lower end. This is the literal equality obtained
from `movingBoundaryClock_chordFinish` and
`movingBoundaryClock_chordStart` after switching the Boolean direction:
both clocks equal 1 in the forward-first round trip, and both equal 0
in the reverse-first round trip. Thus the shared intermediate brane
used above is the original one in both directions.

The upper brane is fixed throughout. Apply the same neck lemma to
its chart plane and use the original upper boundary memberships on
the exterior. This proves both full boundary conditions, including
the seams.

The relative parameter `c*` occurs in the Hamiltonian of
`NativeRelativeContinuationMoving.translatedData`. The lower track
is `lowerTrack ... forward tau` and has no `c*` argument. The exact
formula `translatedData_eq_perturbHamiltonian` and its residual
identity show where the relative addition enters; it does not
require changing the physical preglue or either component. No
identification of `H_(tau,c*)` with its two unperturbed selected
members on their windows is claimed.

## 4. Original full outer chords and native compactification

For each fixed `tau`, form the two continuous compactified translates
`a = compactStripShift tau u1.map` and
`b = compactStripShift (-tau) u2.map`. This construction acts on
continuous maps, so it does not assert that a translated continuation
strip still solves its original nonautonomous equation.

`compactStripShift` fixes the two length endpoints. The exterior
identities thus preserve the original full outer chord maps, at
every transverse parameter `t`, and the two corresponding uniform
limits.

Apply `ContinuationBreakingPreglue.continuous_compactifyStrip` to
the smooth physical map, with `a` on `s <= -1` and `b` on
`s >= 1`. The resulting continuous compactified map has literal
strip readback by `compactifyStrip_stripParameter`, and has its
full outer faces by `compactifyStrip_start` and
`compactifyStrip_finish`. The compactified boundary memberships
follow from step 3 at finite length coordinates and the original
chord boundary memberships at the two ends.

These operations retain the exact map required by the original
construction. They do not create a completed correction, a new
solution, or a new homotopy class.

## 5. Quantifiers and surviving work

For one pair the preceding generic results give an eventual neck
threshold. The original composition carrier is finite by the
retained fixed-index compactness/counting prerequisites. Choose
one chart for each matched chord, take the maximum of the finite
set of thresholds and 3, and call it `tau0`. In the empty-carrier
case use 3. This yields

\[
\exists\tau_0\ge3\ \forall b\ \forall\tau\ge\tau_0,
\quad\text{all the original preglue conclusions hold.}
\]

No maximum over an unbounded family of graphs, stages or solution
components is taken. For each fixed graph there are finitely many
relevant stages and chord fibres, so the same finite maximum may
include those original finite carriers when their shared convention
requires it. No weight, endpoint, selected member, homotopy parameter,
coefficient or component representative is reselected.

The original `composition-preglue` dependencies are deliberately
retained by substitution. In particular this argument does not
retire fixed-index energy, continuation class conservation, either
index attachment, or bubble exclusion merely because the pointwise
splice itself does not use all of them. They also supply the
original finite-carrier premise.

## External check and exclusions

The external audit is recorded separately in
`external-pregluing-review.md`. The latest inspected TauCeti revision
adds useful unweighted Euclidean `Lp` estimates, but their autonomous
equation and coordinate hypotheses do not directly close the
project's actual weighted residual action. No dependency upgrade is
needed for the construction deduction above.

The term *pregluing* and the separation between the approximate map,
the inverse estimate and the nonlinear correction follow the
standard exposition in Salamon, *Lectures on Floer homology*,
Section 3.3. That source supplies terminology and context; the
same-map and moving-track verification above is supplied by the
actual project declarations, not by an analogy with a periodic
cylinder theorem.
