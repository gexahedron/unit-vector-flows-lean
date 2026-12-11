# Candidate deduction: the original homotopy equation passage

Status: **PASS after independent original-contract review.** This is a
mathematical proof-plan deduction from accepted sources, with no newly
compiled varying-family Lean application claimed. The complete independent
review is `equation-passage-independent-review.md`; its JSON records the
original-contract comparison and donor checks. This deduction is separate
from the accepted construction-only composition-preglue checkpoint.

Action under review: `continuation-homotopies--parameter-equation-passage`.
Baseline: `955a0083379ff33fa7b0405ab27ae731784b13f3`, with the same source
tree for the donors below. The full original action is bound separately.

## The exact conclusion and its limits

Retain the selected relative family `H_(τ,c*)`, the complete endpoint
chords, original tracks and compact confinement set. Let `(τ_n,u_n)` be
the original energy-bounded native sequence, let `a_n` be the supplied
shifts, and let `Z` be its supplied finite concentration set. Assume the
shifted data converge smoothly locally, including their actual boundary
slices, as in the original action. Away from `Z`, assume the originally
specified local small-energy property.

The proposed deduction supplies a single locally uniformly convergent
subsequence of `u_n(s+a_n,t)` on the punctured closed strip. Each such
locally uniform limit is smooth up to both actual boundary lines, solves
the limiting equation with the limiting tracks, and is the limit in every
canonical chart derivative on the same extracted subsequence. It preserves
the prescribed shifts: a finite offset is removed only when reading a
limit as a solution of the original unshifted datum.

It supplies no complete end-chord attachment, bubble removal, total energy
identity, class identity, chain index identity, compactified-square
convergence or topology of the global moduli space. Those are different
original actions and remain unchanged.

## 1. One small-energy constant with a strict margin

`ContinuationHomotopySmallEnergy.retained_homotopy_small_energy`
in `SelectedGradient.lean`
supplies `δ_SE > 0` and `C ≥ 0`, uniformly for the original family and all
closed-strip points, for the mass condition `r² + E(B_r) < δ_SE`.
At the initial choice of the common concentration threshold, take

`ħ = δ_SE / 2`.

The small-energy statement also holds at this smaller threshold. This
single value is published to every concentration and equation-passage
consumer; it is not changed for a solution, shift, neck, point or
subsequence. Retain the stronger underlying estimate at `δ_SE` as well.
The Sobolev weight `δ` is unrelated and remains unchanged.

If the original equation-passage premise gives eventually `E(B_r) < ħ`,
choose one smaller radius with square less than `δ_SE/2`. Positivity of
the original density and inclusion in the given disk give the required
strict mass bound. Applying the same estimate at points of a smaller
concentric disk bounds the embedded derivative uniformly there. Native
maximum-norm squares can be taken inside the given Euclidean disk; this
changes only fixed radius factors and does not change the concentration
set or its energy hypothesis.

This margin is necessary: an assumption `E_n(B_r) < δ_SE` with no uniform
gap would not by itself imply `r² + E_n(B_r) < δ_SE`. The deduction uses
the permitted initial existential threshold choice, rather than adding
a stronger local-energy assumption to the original action.

## 2. Value convergence requires no fixed-datum wrapper

Apply the gradient estimate to the actual shifted physical maps. A
horizontal translation preserves the closed strip, its convex local
windows and the original local energy by the elementary translation
change of variables. Compact confinement is unchanged.

The embedded maps are eventually locally Lipschitz away from `Z`.
Every early member is continuous, so the existing generic theorem

`ContinuationEndWindowPassage.exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz`

in `ContinuationEndWindowPassage/CompactValues.lean` applies directly.
Its arguments are arbitrary maps into a compact metric target; it does
not require a fixed continuation datum. Apply it to the fixed ambient
isometric embedding, then read the limit in its compact physical image.
It returns one strict subsequence on the entire punctured closed strip.
No additional subsequence is taken separately at either boundary or for
individual derivative orders.

The old theorem `HamiltonianImageContinuationChartCompactness.exists_continuationChart_subseq_off_finset`
is not used for this application: its single interior chart and fixed
datum would leave the original moving-boundary conclusion unmet.

## 3. Exhaust the actual shifted-data regimes

Refine the extracted sequence once so that `τ_n` converges in `[0,∞]`.
Further extended-real subsequences of the finitely many offsets give one
of the following regimes. These choices preserve all original local
energy and value-convergence statements.

| Parameter regime | Exact finite-member reading on each bounded source window | Limiting reading |
| --- | --- | --- |
| `τ_n → T < ∞`, `a_n → a ∈ ℝ` | `translatedMovingSmoothFamily` at parameter `τ_n`, source coordinate `(s+a_n,t)` | `H_(T,c*)` at `(s+a,t)` |
| `τ_n → T < ∞`, `a_n → -∞` or `+∞` | Eventually the exact negative or positive outer autonomous collar | The original outer autonomous datum and its original outer lower brane |
| `τ_n → ∞`, `l_n=a_n+τ_n → l ∈ ℝ` | `affineSmoothFamily K₁ b₁ c*.1` at `p_n=exp(-τ_n)`, source `(s+l_n,t)` | The original selected `K₁` at `(s+l,t)` |
| `τ_n → ∞`, `r_n=a_n-τ_n → r ∈ ℝ` | `affineSmoothFamily K₂ b₂ c*.2` at `p_n=exp(-τ_n)`, source `(s+r_n,t)` | The original selected `K₂` at `(s+r,t)` |
| `τ_n → ∞`, no bounded window offset | Eventually one exact exterior collar or the exact middle collar on every bounded source window | The corresponding original autonomous datum with its actual lower brane |

For the last row, `l_n-r_n=2τ_n → ∞`. After choosing extended-real limits,
the possibilities are `l_n → -∞` (left exterior), `r_n → +∞` (right
exterior), or `l_n → +∞` and `r_n → -∞` (middle). These exhaust the
cases where neither offset has a finite limit.

The finite-neck family is exactly
`TranslatedSmoothFamily.lean`'s `translatedMovingSmoothFamily_data`.
For the two finite comparison-window readings,
`TranslatedParameters.lean`'s `translatedData_left_affineMember` and
`translatedData_right_affineMember` retain the actual finite multiplier
`relativeScale τ_n`. They do not replace the perturbed finite member by
its limit prematurely. The multiplier tends to zero, so the limiting
member is exactly the originally selected `K₁` or `K₂`.

The exterior and middle identities are
`NativeRelativeContinuationMoving.translatedData_exact_tails`,
`translatedData_exact_middle`, and the corresponding `lowerTrack_left`,
`lowerTrack_right`, `lowerTrack_middle` and clock-tail identities. Thus
the table concerns actual two-boundary data, not only Hamiltonian values.

Only a subsequence conclusion is asserted. If the supplied shifted data
have a named smooth limit, its restrictions agree with these exact
readings by uniqueness of the prescribed local limit.

## 4. Freeze the one real parameter into a fixed target structure

Consider one of the finite-parameter rows. Let `D_p` denote the actual
smooth family there, and let `κ(p,z)` be its actual lower-boundary clock
tapered by `1-t`. Use `translatedClockExtended forward 0` in the finite
homotopy row and `affineClockExtended forward` (or its reverse) for a
comparison-window row. Their joint smoothness and exact lower/upper
values are proved in `TranslatedTracks.lean`.

Write `G_p` for `parameterGauge W κ hκ p`, and define the straightened
source graph

`g_n(z) = G_(p_n)^(-1) (z+(b_n,0), v_n(z))`,

where `v_n(z)=u_n(z+(a_n,0))` is the supplied shifted physical map and
`b_n` is the bounded offset in the table. The gauge preserves the source
coordinate. `RawGraph.lean`'s `parameterStraightenedGraph_equation` and
the horizontal-translation chain rule say that `g_n` is holomorphic for
`parameterGaugedStructure ... p_n` on every window where the table's
exact reading holds.

Now use the already constructed fixed structure

`Jhat = frozenFamilyStructure (gaugedGraphFamily W κ hκ hf D)`

on the product of an auxiliary complex line with the source-graph target,
and the maps

`ghat_n(z) = ((p_n,0), g_n(z))`.

`CompactFamilyStructure.lean`'s `frozenFamilyLift_holomorphic` proves their
holomorphicity for this one fixed structure. The parameter coordinate is
constant in the source; it contributes no derivative or physical-energy
term. The bounded shift is already carried in the graph's source
coordinate. It is not a second perturbation parameter, and no family
depending on `log p` at `p=0` is introduced.

At the lower boundary the straightened graph has the original fixed
outgoing lower support, by `parameterStraightenedGraph_lower` and
`planarGaugeMotion_lower_image`. At the upper boundary the taper is zero,
and `parameterStraightenedGraph_upper` keeps the original fixed upper
support. Their source factors are the horizontal lines at heights zero
and one. The new parameter factor is the real axis at both boundaries.
Applying `graphProductLabel_isLagrangian` twice gives the actual closed
product Lagrangian embeddings. These are precisely the product-label
constructions already used in `CompactFamilyGradient.lean`.

For the original selected data these physical labels require no new
embedding or closedness assumptions. `SelectedGradient.lean` constructs
the outgoing lower embedding with `lowerBrane_isLagrangian`, the upper
embedding with `upperBrane_isLagrangian`, and closed images with their
`isProperMap` theorems; it proves the exact lower-support identity using
`originalMovedLower_eq_finalLower`. Reuse these same original branes and
the same buffered window, rather than a replacement graph label.

## 5. Compact tame neighborhoods and all physical jets

Fix a compact source window away from `Z` with a slightly larger bounded
window around it. The parameters and offsets lie in fixed compact sets,
and the physical image lies in the retained compact confinement set.
`parameterGraphCarrier_isCompact` gives a compact graph carrier. Together
with the parameter factor it contains all sufficiently late `ghat_n` and
their value limit.

Because `p_n` and `b_n` converge and the original physical maps converge
locally uniformly, the tuples `(p_n,z+(b_n,0),v_n(z))` converge locally
uniformly. The inverse gauge is jointly smooth and hence uniformly
continuous on their compact carrier. Its composition therefore gives
locally uniform convergence of the same frozen graph maps. The parameter
and source-coordinate limits are their literal prescribed values; no
rate of parameter convergence or new map-limit selection is assumed.

`GaugeFamily.lean`'s `parameterGaugedStructure_horizontal` and
`parameterGaugedStructure_vertical_tame` supply the exact triangular
graph conditions. `UniformTame.lean`'s `exists_uniform_graph_taming`
chooses one graph-area coefficient on this compact carrier.
`frozenFamilyStructure_tame_at` then gives tameness of `Jhat` there.
The open tame locus supplies an actual open neighborhood with a tame
restriction. No globally tame noncompact graph target is assumed.

The physical embedded gradient bound from Section 1 gives a graph
gradient bound by the chain rule on the same compact parameter/source/
target set. The inverse gauge has the explicit ambient formula

`(p,z,y) ↦ (p,z,shear(-κ(p,z),y))`.

`FamilyReadback.lean`'s `parameterAmbientReadback_smooth`, applied with
`-κ`, proves its physical part is smooth on the full linear ambient;
retain the source coordinates by products. Its derivative is bounded on
the compact set. The generic
`ContinuationCentralSmallEnergy.exists_uniform_embedding_readback_derivative`
then bounds the composed derivative by `C(1+B)`. The derivative of the
constant parameter vanishes and the derivative of `z+(b_n,0)` is the
identity. This is a smooth-map estimate on a compact set, not a new
elliptic or weighted estimate. The fixed-datum wrappers
`moving_graph_compact_gradient` and `embedded_graph_compact_gradient`
are not applied to the varying native sequence.

The product of the original ambient isometry with the two coordinate
identities is again an isometric smooth immersion. All inputs of
`ContinuationCentralEquationPassage.open_graph_window_smooth_readback`
are therefore supplied on the open tame neighborhood. Its fixed smooth
physical readout is

`P(p,g) = (G_(p.re)(g)).2`.

Joint smoothness is `GaugeFamily.lean`'s `parameterGauge_jointSmooth`.
By the literal inverse identity, `P(ghat_n(z))=v_n(z)` for the original
shifted physical map. The theorem supplies every canonical physical chart
jet, including the within derivatives at both edges. In comparison-window
regimes the exact equations need hold only eventually on each bounded
window: drop the finite initial segment for that local application.
The convergence conclusion is unaffected, and no new subsequence is
chosen at that step.

In the autonomous rows use the constant family with the constant actual
collar clock. The same product construction applies, or the already
proved autonomous closed-strip passage can be used directly.

Local conclusions on overlapping windows concern the same physical
limit and the same sequence, so they give smoothness and locally uniform
convergence of each derivative on the full punctured closed strip.
`RealJets.lean`'s `real_strip_jets_of_complex` transports the generic
theorem's complex-source derivatives back to the original real source.

## 6. Pass the original equation and both boundary conditions

The converging first jets and the smooth local coefficient convergence
give convergence of the actual Floer residual in a chart. The target
Hamiltonian vector field depends smoothly on the first target derivative
of the Hamiltonian and the fixed nondegenerate form. Each original
residual is zero; its limit is zero. This uses the same tangent-bundle
limit calculation as
`ContinuationCentralEquationPassage.continuation_equation_of_pointwise_first_jet`,
with the parameter included as a converging source coordinate; it does
not apply that fixed-datum wrapper to varying strips. Alternatively pass
the fixed homogeneous graph equation and read it by the same smooth
gauge. No PDE estimate beyond Section 5 is needed.

The closed product labels retain the graph's limiting boundary values.
The same physical readout returns exactly the limiting original lower
track and the fixed upper brane. Equivalently, the supplied local smooth
boundary charts and their closed zero section pass the trace conditions
to the physical limit. Smoothness up to the edges has already been
proved, so the equation has the required closed-strip interpretation.

For a finite offset `b`, the physical limit solves the datum at `s+b`.
If it is later read as an unshifted solution, use the literal map
`w(s,t)=v(s-b,t)`. This is the original recentering, not a claim that
translation preserves a nonautonomous continuation solution space.

## 7. Every locally uniform limit, not just a favorable subsubsequence

The value extraction initially returns one subsequence. The extended-real
classification may refine it, as permitted by the original action, and
the graph argument upgrades that one retained subsequence itself.

For any other supplied locally uniformly convergent subsequence with the
prescribed data limit, the same classification applies to every further
subsequence. It yields a subsubsequence with smooth convergence to its
same value limit. First one such subsubsequence proves the limit smooth
and its equation and boundary conditions. If a fixed chart derivative
failed to converge locally uniformly, choose a compact local window,
an error tolerance and a failure subsequence; the classification and
graph argument then produce a convergent subsubsequence of those same
failing terms, a contradiction. This is the metric subsequence
criterion. No uniqueness theorem for nonlinear Floer solutions and no
global unbroken convergence are assumed.

## Integration requirements after independent review

The independent review confirms the initial shared-threshold order, all
shifted-data regimes, the product Lagrangian labels on the exact retained
family, and the one smooth forward physical readout on the frozen graph
target. Use the generic `open_graph_window_smooth_readback`, whose two
labels are arbitrary supplied Lagrangian embeddings. The more specialized
`tame_graph_window_smooth_readback` has its outer graph lines at heights
zero and one; applying that specialized wrapper to the auxiliary
parameter, which is real at both boundaries, would have the wrong labels.
The donor-source hashes and full original contract remain unchanged.
Retirement must pass all four original prerequisites directly to the
surviving consumers and leave every energy, class, index and global
convergence obligation open.
