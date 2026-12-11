# Independent review of homotopy equation passage

**Verdict: the proposed deduction supplies the full original contract.**
I found no remaining independent analytic obligation after checking the
exact existing graph theorems, the actual translated family and tracks,
and the additional elementary applications described below. This verdict
is a mathematical proof-plan review, not a claim that a new Lean wrapper
for the entire varying-family statement has been compiled.

Reviewed action: `continuation-homotopies--parameter-equation-passage`.
Review checkout: `e944db40eacc33e9045969e09037df7787f953b5`.
The companion JSON binds the original action and the source files inspected
for this review. No active manuscript, blueprint action or earlier evidence
was edited by this reviewer.

## The original quantifiers are preserved

The deduction retains every native sequence of the selected
`H_(τ,c*)`, the supplied shifts along which the full data converge, the
fixed complete endpoint chords, bounded original energy, the compact
confinement window, and the supplied finite set of concentration points.
The target conclusion remains local uniform convergence off that set on
the **closed** strip, smoothness up to both boundary lines, the prescribed
limiting equation and tracks, and convergence in every original chart
derivative. It neither attaches complete ends to the limits nor identifies
their energy, class or index.

The proof applies to every locally uniformly converging subsequence, not
only to one especially favorable choice. It does not assert convergence
of the initial sequence before extraction.

## 1. The energy threshold needs an initial strict margin

The proved `retained_homotopy_small_energy` estimates the derivative under
the mass condition `r² + E(B_r) < δ_SE`. The original equation-passage
premise controls energy alone. The shared concentration threshold must
therefore be chosen **initially** as `ħ = δ_SE/2`, retaining the estimate at
the stronger value `δ_SE`. On a smaller disc, choose a fixed positive radius
whose square is less than `δ_SE/2`. Positivity of the original density then
gives the strict mass inequality for all sufficiently late members.

This is permitted by the original small-energy action: its threshold is
existential. Source search found no named selected threshold or existing
`Classical.choose` consumer of `retained_homotopy_small_energy`; the only
current occurrences are its theorem and audit. The same chosen `ħ` must be
used by all later consumers. This is not permission to shrink a threshold
after a sequence or its concentration set has been selected. In particular,
`E_n(B_r) < δ_SE` without a uniform gap would not justify the argument.

Apply the estimate at all points of a smaller concentric disc to obtain a
common local derivative bound. Horizontal translations and the recorded
fixed norm conversion preserve the original energy and embedded derivative
interpretations. Finitely many earlier terms can be absorbed on compact
windows by their smoothness. The Sobolev weight is a different constant.

## 2. Value extraction uses the genuinely generic donor

The theorem
`exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz`
in `ContinuationEndWindowPassage/CompactValues.lean` accepts arbitrary
maps and the given punctured closed source. Its hypotheses follow from
the preceding local bound and the original compact confinement. Use the
fixed ambient isometry and read its compact image back in the physical
target. This supplies one subsequence on the entire punctured closed strip.

The old fixed-datum interior-chart compactness theorem is insufficient for
this application and is not being reused with a false varying-datum type.

## 3. The classification exhausts all original shifted sequences

Pass to extended-real subsequences of the nonnegative neck parameters and
the finitely many offsets. On each bounded source window the cases are:

| Parameter and shift limit | Exact finite-member family | Source coordinate in its graph |
| --- | --- | --- |
| `τ_n → T < ∞`, `a_n → a` | `translatedMovingSmoothFamily` at `τ_n` | `(s+a_n,t)` |
| `τ_n → T < ∞`, `a_n → ±∞` | Eventually the appropriate exact exterior autonomous datum | The unchanged local source, with the appropriate fixed collar |
| `τ_n → ∞`, `a_n+τ_n → l` | Left `affineSmoothFamily` at `relativeScale τ_n` | `(s+a_n+τ_n,t)` |
| `τ_n → ∞`, `a_n−τ_n → r` | Right `affineSmoothFamily` at `relativeScale τ_n` | `(s+a_n−τ_n,t)` |
| `τ_n → ∞`, both offsets escape | Eventually the exact left exterior, right exterior, or middle autonomous datum | The unchanged local source, with its actual collar |

For the last row put `l_n=a_n+τ_n` and `r_n=a_n−τ_n`. Since
`l_n−r_n=2τ_n`, the possibilities are `l_n→−∞`, `r_n→+∞`, or
`l_n→+∞` and `r_n→−∞`. These exhaust the cases with neither offset
finite. The finite-neck cases include `T=0` without division by `T`.

The finite homotopy family is jointly smooth for real parameters. The
infinite-window family is exactly affine in `p_n=relativeScale τ_n`, which
equals `exp(−τ_n)` eventually and tends to zero. At `p=0` it is the original
selected comparison datum. Thus no smooth extension through `log p`, no
unproved arbitrary family extension, and no premature replacement of the
perturbed finite member by its limit is required.

The exact data identities are accompanied by `lowerTrack_left`,
`lowerTrack_right`, `lowerTrack_middle` and the clock-tail identities.
They describe the full original boundary tracks. The given data-convergence
hypothesis identifies the named limit with these local readings. Any finite
offset is removed only when subsequently reading a map as a native strip of
the unshifted datum.

## 4. One real frozen parameter, with the shift kept in the source graph

For a finite-parameter case let `D_p` be its actual family and `G_p` the
actual boundary-straightening gauge. If `v_n(z)=u_n(z+(a_n,0))` is the
original shifted map, form

`g_n(z)=G_(p_n)^(-1)(z+(b_n,0),v_n(z))`,

`ĝ_n(z)=((p_n,0),g_n(z))`.

Here `b_n` is the bounded source offset from the table. The gauge preserves
the source coordinate, so the existing exact graph equation followed by
the horizontal-translation chain rule applies. The fixed structure is
`frozenFamilyStructure (gaugedGraphFamily ...)`.

Only the real parameter is frozen. Putting the shift in the imaginary
coordinate of the auxiliary complex line would invalidate the real-axis
boundary labels. Keeping it in the already present source-graph coordinate
avoids that error and requires no second parameter construction.

The lower graph label is its original fixed lower support times the source
line at height zero; the upper label is the unchanged upper support times
the source line at height one. The additional parameter factor is the
real axis at **both** boundaries. The two successive product Lagrangian
and closed-range constructions already occur in
`CompactFamilyGradient.lean`. The constant parameter contributes zero
source derivative and zero area.

## 5. All fixed-graph regularity hypotheses are available

The bounded parameter and source offsets and the original compact physical
image give a compact graph carrier via `parameterGraphCarrier_isCompact`.
The triangular and vertical-taming properties are proved in
`GaugeFamily.lean`. `exists_uniform_graph_taming` supplies one horizontal
area coefficient on this carrier, and `frozenFamilyStructure_tame_at`
gives positivity for the frozen target. Restrict to its open tame locus.
No global tameness assumption on a noncompact graph target is introduced.

The physical local derivative bound yields a graph derivative bound using
the existing ambient shear with clock `−κ`.
`parameterAmbientReadback_smooth` proves this formula smooth in the real
parameter, source and full linear physical ambient. The generic
`exists_uniform_embedding_readback_derivative` bounds its derivative on
the compact carrier. The parameter derivative is zero and the translated
source derivative is the identity, giving a bound of the form `C(1+B)`.
This uses the generic derivative theorem directly; the fixed-datum
`embedded_graph_compact_gradient` and `moving_graph_compact_gradient`
wrappers are not applied to the varying native sequence.

The product of the original ambient isometry with the two coordinate
identities is again an isometric smooth immersion. The graph values
converge by joint continuity of the inverse gauge on the same compact
carrier. Locally eventual exact affine or autonomous equations are enough:
remove a finite prefix for each bounded-window application.

Use `open_graph_window_smooth_readback`, whose target and two closed
Lagrangian embeddings are generic. The more specialized
`tame_graph_window_smooth_readback` cannot simply be applied with the
auxiliary factor as its source block, because it places that factor at
height one on the upper edge. The open-window theorem allows the actual
real-axis product label at both edges.

For the required original physical jets the fixed readout is

`P((p,q),g)=(G_p(g)).2`.

It is the **forward** gauge, with joint smoothness supplied by
`parameterGauge_jointSmooth`. `parameterStraightenedGraph_recover` gives
`P(ĝ_n)=v_n` exactly. The inverse readout used in energy comparison would
be the wrong direction here. The generic theorem already provides all
within-chart derivatives at both edges; `real_strip_jets_of_complex`
returns their original real-source interpretation. No new higher
regularity or physical-readback theorem is needed.

## 6. The limiting equation and the full sequence of jets

First chart jets imply convergence in the actual tangent bundle by
`tendsto_tangent_of_chart_derivatives`. Together with the prescribed smooth
coefficient convergence, continuity of the Hamiltonian-vector-field
operation gives convergence of the original residual. Equivalently, pass
the homogeneous equation for the one fixed graph structure and use the
gauge identity. This is the ordinary continuous first-derivative limit
calculation; the fixed-native-datum wrapper is not asserted to accept a
varying datum. Closed product labels give both limiting traces, and smooth
closed-strip regularity gives their required boundary interpretation.

Finally, suppose any of the prescribed locally uniform limits is given.
One classified further subsequence proves that limit smooth and identifies
its equation and boundary conditions. If one chart derivative of the
given value-convergent subsequence failed to converge locally uniformly,
choose a compact local test window, a positive error tolerance and a
failure subsequence. Classifying it and applying the same graph theorem
would yield a smoothly convergent subsubsequence of those failing terms,
with the same value limit. This contradiction proves convergence of each
chart derivative along the entire given value-convergent subsequence.
No uniqueness of nonlinear solutions is used.

## Retirement boundary

The primary review's full argument, including the initial threshold choice
and the final subsequence criterion, therefore justifies removing this
independent action. A migration must preserve its four original
prerequisites at every surviving consumer and archive its full record.
Concentration extraction, end attachment, energy conservation, class and
index identities, global broken convergence and topology remain separate.
The deduction reduces the independent mathematical work; it does not
claim zero Lean application work or a newly compiled exact wrapper.
