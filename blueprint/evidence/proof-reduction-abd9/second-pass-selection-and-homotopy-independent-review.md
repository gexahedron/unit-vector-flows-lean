# Independent supplement: homotopy finiteness and one relative selection

Reviewed 10 December 2026. The immutable first-pass baseline is
ae82658f0ab95d0c5e68f2b638720e9759d4b026, tree
9443b8414394bed789ce8ee05c210161eba2dfc6, with 137 Open actions.
This supplement leaves the first-pass evidence and the independent
four-candidate second-pass review unchanged. It accepts two further
direct consequences at their original consumers. No Lean source is changed
and no new compilation or native-construction acceptance is claimed.

## Decisions and dependency preservation

**Accept continuation-homotopies--homotopy-count-finiteness** by applying
regular index-zero isolation to the same state-plus-neck section and
combining it with the original full single-level compactness statements.
Retain its exact two prerequisites:

- continuation-homotopies--index-minus-one-single-level;
- continuation-homotopies--parameter-unbroken-convergence.

Its three original consumers are parameter-convergence-topology,
end-breaking-preglue-error and end-breaking-uniform-inverse, all in
continuation-homotopies.

**Accept continuation-analysis--parameter-regularity** as one global
application of the existing residual-selection theorems. Retain all seven
original prerequisites:

- continuation-analysis--parameter-data;
- continuation-analysis--parameter-sections;
- continuation-analysis--parameter-fredholm;
- continuation-analysis--universal-onto;
- continuation-analysis--parameter-universal-onto;
- continuation-analysis--parameter-chart-cover;
- continuation-analysis--identity-face-regularity.

Its six original consumers are parameter-fixed-index-energy,
end-breaking-preglue, end-breaking-uniform-inverse and composition-preglue-error
in continuation-homotopies, and index-zero-single-level and index-one-level-control
in continuation-maps.

Neither removed ID is the target of an existing conditionalOn or witnesses
pointer on the immutable baseline. The unchanged downstream prose referring
to the one selected relative parameter continues to bind that one witness.
A navigation alias alone does not establish witness equality: the
mathematical construction below performs the selection once, before all
consumers, and passes that same value and its certificate to each consumer.

An independent six-candidate substitution simulation, including the four
in second-pass-independent-review.md, gives 762 -> 756 active actions and
137 -> 131 Open, with 615 proved and 10 conditional unchanged. Every
surviving prerequisite closure is exactly its original closure minus the
six removed IDs; all surviving nodes are reachable from target, with no
missing prerequisites or cycles. These are simulation counts. The actual
live-main publication must also retain concurrent peer promotions; no such
promotion is credited to this contribution.

## 1. Finiteness of the full index-minus-one homotopy fibre

The original fibre consists of all pairs (tau,u) with tau > 0, u an original
H_tau solution between the fixed complete chords, and its fixed-tau state
index equal to -1 at the original weight. The selected relative parameter
c* is fixed throughout. The actual homotopy family, moving tracks and
comparison members are unchanged.

### Full sequential compactness is already the original input

The original parameter-fixed-index-energy supplies a bound for any
sequence in this full fibre. The original parameter-ordered-levels supplies
a strict subsequence and a limit chain. The retained
index-minus-one-single-level statement explicitly says that every such
chain is a single native H_tau-infinity solution, still of fixed-tau
index -1, with tau-infinity strictly positive and finite, and with no bubbles.
Thus neither zero neck nor infinite neck occurs for a limit in this case.

The original parameter-unbroken-convergence theorem then gives convergence
of the same parameters and uniform convergence of the same unshifted maps
on the full compactified square. The already pinned compact-open/uniform
convergence theorem converts this to product convergence of parameter and
native map. The original parameter-sections and parameter-chart-cover
contracts retain their actual native zero correspondences in this topology.
Their construction remains Open and is not supplied by this retirement.

### Isolation uses the state-plus-neck operator

At a point with tau > 0, restrict its existing native chart to a positive-neck
neighbourhood and to the same fixed relative parameter c*. The original
chart-cover statement uses an open domain in X_j times the relative
parameter space, where X_j is the retained state space times the real
geometric neck. It preserves the literal map, tau and c.

The original parameter-sections supplies smoothness of this same section;
parameter-fredholm supplies the actual Fredholm state-plus-neck derivative;
parameter-regularity supplies its surjectivity. The already accepted
moving_geometricDerivative_index theorem, after the unchanged actual
state/index attachment, gives its index as -1 + 1 = 0. It keeps c* fixed.
The actual state, full relative section, moving frame and geometric
parameter column are the ones retained by those original inputs.
No autonomous translation parameter or independently chosen derivative
is substituted.

The pinned TauCeti theorem not_accPt_levelSet_of_index_eq_zero applies
to that Fredholm, onto, index-zero derivative. The same exact native
zero-chart correspondence transfers isolation to the pairs (tau,u).
Equivalently, use its continuous inverse along a converging sequence:
the fixed-c* source pairs converge, and isolation makes them eventually
equal. Exact parameter and map readback identifies the original pairs.

If the full fibre were infinite, an injective sequence would have a
convergent strict subsequence by the preceding compactness inputs.
Isolation forces it eventually to equal its limit, a contradiction.
This proves the original finite count without a global chart, energy
cutoff, new H topology adapter, or boundary chart at tau = 0.

The original ancestor closure was checked to retain parameter-sections,
parameter-chart-cover, parameter-fredholm, parameter-regularity, the actual
index attachment, fixed-index energy and ordered extraction. If the
regularity selection itself is retired as below, its full seven inputs
and the same global selected witness replace it.

## 2. Select one relative parameter for every required chart

### Exact generic theorem

JainFirst.residual_isRegularParameterOn_of_fredholm, in
JainFirst/ParametricTransversality.lean, allows Banach state, parameter
and target spaces. It requires second countability of X times P and,
only at solutions in a specified subset U:

- smoothness to order k;
- Fredholmness of the partial derivative in X;
- surjectivity of the full derivative in X and P;
- the pointwise finite index-order bound.

It concludes that IsRegularParameterOn f U 0 p holds for a residual set
of p in P. The set U need not be a product or the whole domain. The
parameter space need not be finite-dimensional.

For each original chart j, take X_j to be its retained weighted state
space times the geometric real line, and take P to be the one actual
relative parameter space HilbertParameters times HilbertParameters.
The original translatedData definition uses exactly this P for its two
relative directions. The selected comparison parameters bplus and bminus
remain fixed.

The seven retained inputs provide the same joint smooth section and
two-way native zero correspondence, its actual fixed-c state-plus-neck
Fredholm derivative, and full surjectivity including the relative
directions at every positive-neck solution. The zero correspondence
ensures that every section zero in the selected chart domain is among
those native solutions. Use k = infinity: the theorem's pointwise
index-order inequality is automatic for each integer index, so no uniform
index bound is introduced.

JainFirst.fderiv_fixedParameter identifies the partial block appearing
in IsRegularParameterOn with the actual derivative at fixed c. The
original chart statement already groups state and tau together as X_j;
there is no removal of the geometric parameter or reselection of a frame.

### Completeness, countability and the Baire step

The retained weighted sources and targets are Banach completions; adjoining
the real neck preserves completeness. The original parameter-chart-cover
explicitly supplies separability of these retained state charts and a
countable cover of all required positive-neck native zeros. Normed
separable spaces are second countable, and products preserve this property.

HilbertParameters is the existing lp space of real sequences on natural
numbers with exponent two. Its completeness is the pinned lp.completeSpace
instance. The existing separableSpace_hilbertParameters and
secondCountableTopology_hilbertParameters declarations give its exact
topology; their products give the common parameter-space instances.
The complete metric parameter space is Baire, as used by the existing
dense_residual_forall proof. No additional separability or Baire hypothesis
is imposed on a native producer.

Each chart may have a different state space, target and zero domain.
Their predicates still concern the same P. The exact theorem
JainFirst.dense_residual_forall accepts a countable family of arbitrary
predicates on this common P, so it intersects all chart conditions at once.

For a locally defined section, choose any total function agreeing on its
existing open chart domain. Its values outside that domain have no role
in the theorem's hypotheses. The pinned
IsOpen.isRegularParameterOn_congr explicitly records dependence only on
the original function on that open domain. Local derivative and smoothness
therefore agree at all relevant points without a smooth-extension theorem.

### One witness before every consumer

Take the countable intersection across the original charts, stages and
full chord pairs once. Intersect its dense set with the preassigned
positive-radius open ball about zero in the actual common P.
Choose one c* there. Retain this same c*, its ball membership and the
simultaneous regularity certificate at the original family scope.
Every downstream H_tau means H_tau,c* with this exact value.
No consumer performs a further parameter choice.

The open-ball choice lies in the already allowed closed ball of the same
radius, so the original all-neck curvature allowance remains valid.
The original parameter-data ensures preservation of the fixed comparison
and identity faces for all allowed parameters.

The generic residual argument is used only for positive neck. At zero
neck, the separate original identity-face-regularity input gives
surjectivity of the actual state block, which immediately makes its
state-plus-neck extension onto. The original relative boundary charts
remain in parameter-sections. There is no assertion of an ordinary open
chart contained in a half-line at zero, nor any new genericity condition
at an infinite-neck broken configuration.

## Independently checked source identities

| Source | SHA-256 |
| --- | --- |
| JainFirst/ParametricTransversality.lean | 46c99686fd35cbecdd6feacafe5c731c8ae62f0d02f50d73a20eb54d6348b952 |
| JainFirst/Analysis/SeparableHilbertParameters.lean | fb067104c807c82180ebf46eb06e8bdf44a8fa9079449d809ae0d6f2f589b21f |
| JainFirst/Analysis/SmoothHilbertParameterBall.lean | 54f9ee311313189d5dbbae45e3e8c33949a54a60ea96370ff90e23c44a98ef11 |
| JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean | 4d5a1c0101b8fa5848c64ca3eb8174686c685a45600561273f96b72e18027f51 |
| JainFirst/Pairwise/NativeRelativeContinuationSectionMoving.lean | e0a70767218dcf844f83b3ccb5a194511313cd0dca095a8f79c441e7fecf7c25 |
| TauCeti Analysis/Fredholm/LevelSet/Basic.lean | 7f1cb73182b96228414ff34ba0462bab79d607adb9a8a870f187a6211d24a187 |
| TauCeti Analysis/Fredholm/LevelSet/GlobalParametric.lean | d0069357bf72b5661d2002aa6d836cf67cc20c70f1f4c647503c78594f7df9e9 |
| Mathlib Analysis/Normed/Lp/lpSpace.lean | 9b70cf14c195df1c446a0e1000417126dc30d3b900d7408b79d922e20b657343 |

The transversality and relative-section/family hashes match their active
source-audit entries. Both Hilbert helper hashes match the accepted
native-coherent-broken-collars-4f7368f19dd0.project-sources.json inventory,
and SeparableHilbertParameters is a public import of the accepted original
continuation regularity globalisation source. The TauCeti files were
byte-compared with pin aa3cfad1274c06cff25f2b58848498b3c3f68d0f;
Mathlib remains at fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

These two retirements keep every actual native family, chart, operator
attachment, surjectivity construction and compactness producer at its
original scope. Only their already available general consequences are
applied directly, with the global selection made once.
