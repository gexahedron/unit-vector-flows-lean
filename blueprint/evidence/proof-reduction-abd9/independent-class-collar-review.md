# Independent review of disc and continuation reductions

Reviewed against `b8a70fa9593ce6608692b0c32701b776537c02a9` on 10 December
2026. The active baseline is `blueprint/milestones.json`, with 155 Open
actions. Archived catalogue records are not additional active obligations.
The 14 retirements already merged in PR #225 and the two disc retirements
reserved by the concurrent session are not credited here.

This is an independent mathematical and source-contract review. Current
source bytes were compared with the accepted evidence where indicated. No
fresh Lean compilation is claimed. This report makes no graph changes.

## Decisions

| Original Open action | Decision | Existing inputs which must remain |
| --- | --- | --- |
| `collar-coverage--disc-recovery-smoothing` | Retire the separate assembly | Original coherent correction and native recovery; actual measured value bound; original uniform physical fibre bound; centre residual |
| `collar-coverage--disc-native-continuity` | Retire the separate assembly | Same coherent correction, retained positive-scale frame family and native recovery |
| `collar-coverage--disc-class-addition` | Retire the separate assembly | Original smoothing estimate, or its unchanged upstream inputs after its retirement; published ordinary/trine class-surgery theorems |
| `collar-coverage--disc-collar` | Retire the **punctured collar** assembly only | Same-map local fullness, continuity and injectivity in the original quotient, with original class and index attachment |
| `continuation-homotopies--parameter-boundary-parity` | Retire at its weighted-boundary consumer | Actual compact one-manifold, interior weight constancy, and all existing collar class and boundary-term identifications |
| `continuation-homotopies--negative-bubble-remainder` | Retire the separate contradiction | Numerical negative index of the actual remainder and regularity of that same operator |
| `continuation-analysis--parameter-index` | Retire the operator-index assembly | Actual relative section and state-block Fredholm attachment, plus the separate geometric index attachment |
| `continuation-homotopies--composition-total-energy` | Retire the separate gluing-energy estimate | General same-family extraction and energy conservation, actual recovered index zero, and convergence in the two canonical comparison windows |
| `face-pregluing--disc-corrections` | Retire the native-strip record assembly | Original coherent zero family, closed-strip smooth recovery, original physical equation and original finite energy |
| `pair-square` | Retire the square-zero rewrite | The same ordinary native curved identity and the proved same-family full potential cancellation |
| `pair-square--local-height-zero` | Retire the square-zero rewrite | The same local-height curved identity, original inverse incident units and all original potential hypotheses |
| `continuation-homotopies--parameter-compactification` | Retire the compactness assembly | The unchanged metrizable convergence topology and H-limit uniqueness, complete same-family extraction, classification, energy and class conservation, and finite added carrier |
| `vertex-model` | Retire the same-data coefficient specialization | The original selected native matrix, conditional `vertex-zero`, same-field local involution and the prescribed inverse incident units |
| `joint--base-zero` | Retire the same-count product specialization | Original product Hamiltonian/structure, selected local zero sums, complete native carriers and canonical native exponent |

These are eliminations of repeated consequences. They do not promote the
retained geometric producers to Proved or combine independent unfinished
producers into a newly enlarged action. The strong
`NativeEndGluingAcceptance` interface is **not supplied** by this review.

## 1. Smoothing in the original compactified-map metric

The missing bridge named by `disc-recovery-smoothing` is already available
in the exact retained family. The record
`DiscNonlinear.RetainedJointOriginalUniformFrames W` in
`JainFirst/Unconditional/DiscNonlinear/RetainedJointOriginalDiscWUniformFrames.lean`
has `ordinaryInverse` and `trineInverse` fields. Despite the historical
name, each field includes a **forward** Lipschitz bound on the actual
nonlinear fibre map. Both input vectors must lie in the same positive
physical ball. The estimates quantify over every face, every node and
every positive scale, and use the original W throughout.

The exact underlying predicates are `OrdinaryPhysicalFibreInverseAt` in
`RetainedJointOriginalDiscWOrdinaryUniformFramePacket.lean` and
`RetainedJointOriginalDiscW.TrinePhysicalFibreDifferenceBound` in
`CompletedTrineFaceWAmbientBiLipschitzLiteral.lean`. They compare the actual
tube values through the original ambient inclusions. The existing
`sphereProductInclusion_isometry` and `trineSpatialInclusion_isometry`
convert this comparison to the native target metric without any additional
comparison constant.

Write B for the uniform physical fibre bound, C for the actual measured
value bound, M for the retained correction constant and x_epsilon for the
same chosen zero. The already proved
`RetainedJointOriginalDiscW.exists_actual_uniform_measured_value_bound`
controls the specified `readValue`, in the norm of the **measured** source:

```text
norm(readValue x_epsilon z) <= C * norm(x_epsilon)
norm(x_epsilon) <= 2 * M * norm(F_epsilon(0)).
```

The existing centre-residual result makes the last norm tend to zero for
each fixed node. Therefore, after decreasing the scale, the bound
`C * norm(x_epsilon) < uniformFrames.radius` holds at every point z. This
supplies the open-ball hypotheses for the forward estimate with vectors
0 and `readValue x_epsilon z`. Being in the original correction ball alone
would not have supplied this smaller physical-ball hypothesis; the
eventual inequality is the required and sufficient step.

The resulting estimate on the whole finite closed strip is

```text
dist(g_epsilon(z), preglue_epsilon(z))
  <= 2 * B * C * M * norm(F_epsilon(0)).
```

All readbacks concern the same maps.
`ConformalRetainedDiscSection.map_centre` identifies the zero map with the
published preglue. Its definitions of `map` and `readValue`, the retained
`map_eq`, and `SpatialStripTube.stripMap_eq_tube` identify the other tube
value with the literal recovered map. At either infinite end,
`ConformalRetainedDiscSection.map_ends` gives the original full chord for
both maps, so the distance is zero there. These identities extend the
estimate to every point of the original compactified square. A different
disc representative or a dense-set extension theorem is unnecessary.

Choose the node assignment first, as the original correction action
requires. For each face take a threshold below the correction threshold
which both enters the physical ball and makes the displayed bound less
than the requested r. The complete finite carrier permits a common
positive minimum if the consumer requests it. No estimate uniform over
unbounded nodes is used, no new zero is selected, and no unweighted source
norm is substituted.

## 2. Continuity of the actual compactified maps

`DiscScaleFrames.DiscScaleFrameFamily.map_continuous`, in
`JainFirst/Unconditional/DiscScaleFrames/LocalChart.lean`, states precisely
that a continuous family of source states under the retained local source
identifications, lying in the original regions, has continuous literal
compactified maps. Its target is `C(ChordInterval × ChordInterval, M)`.
It uses the actual jointly continuous compact tube and the actual
transported physical values, so it includes both infinite ends.

`ordinaryFrames` and `trineFrames` in `DiscScaleFrames/Main.lean` instantiate
that packet for the same W. `ordinaryFrames_source_eq` and
`trineFrames_source_eq` state equality with the source maps retained before
the equation and correction constructions. The ordinary stage is
arbitrary, including the empty stage. The trine version uses the already
selected `0 < epsilon_L < pi` datum and the same positive weight.

The still-Open coherent-correction action already requires continuity
under exactly these local identifications, and membership of its original
coordinate region. Apply `map_continuous` locally to that family, and use
locality of continuity. Restrict its parameter to `(0, epsilon_C]`; the
upper endpoint uses the relative topology of this interval. No continuity
at the singular scale zero is inferred. The theorem does not require the
chosen correction to belong to the auxiliary fixed ball constructed by
`exists_local_window`: its explicit `hRegion` is sufficient. There is
therefore no additional ball-membership or frame-selection obligation.

## 3. Exact disc class addition

The following existing theorems have the original consumer's class
convention:

| Source under `JainFirst/Unconditional/DiscClassSurgery/` | Theorem | Scope |
| --- | --- | --- |
| `Ordinary.lean` | `exists_ordinaryLowerSmoothing_class_nhd` | Every ordinary stage, original lower face and full chord |
| `Ordinary.lean` | `exists_ordinaryUpperSmoothing_class_nhd` | Every ordinary stage, original upper face and full chord |
| `Trine.lean` | `exists_trineSmoothing_class_nhd` | Both sides of the original trine datum |
| `Trine.lean` | `exists_trineSmoothing_closedClass_nhd` | Same trine conclusion with stationary zero already removed |

For a fixed original face and node, the first three theorems provide
epsilon_1 > 0 and r > 0 such that every original strip with those full
ends, at smaller scale and within pointwise distance r of the literal
preglue on the compactified square, has class equal to stationary class
plus the original boundary-labelled disc class. This is exactly
`IsOrdinaryDiscFaceSmoothing` or `IsTrineDiscFaceSmoothing`. There is no
nonempty-stage hypothesis, replacement regularity assumption, or
unmentioned new coefficient evaluation.

Apply the retained smoothing consequence at this r. Restrict to the
minimum of its threshold, epsilon_1 and the original correction threshold.
`chordStationaryStrip_polygonClass_zero` removes the stationary term.
The ordinary and trine finite-carrier theorems in
`JainFirst/Unconditional/DiscResidual/Faces.lean` then give the single
positive threshold for the complete carrier. The trine carrier finiteness
uses the prescribed nondegenerate height range already in the datum; the
class-surgery implication itself does not add that hypothesis.

The one possible serious mismatch would be using a newly chosen disc
representative, node, scale or tube. The existing recovery and smoothing
contracts explicitly prohibit that substitution. Under those unchanged
contracts, the derivation requires no remaining geometric adapter.

## 4. Punctured collar and the stronger interface

The original current node `disc-collar` requires a homeomorphism from a
positive-scale interval onto an open subset of the original native
quotient. Its sole prerequisite is `disc-local-fullness`, whose unchanged
dependency closure includes continuity, injectivity, the original class
and index, and the common threshold restrictions.

At a point of the image of an open parameter set, local fullness supplies
a neighbourhood inside that image. Hence the same recovery curve is an
open map. Mathlib's
`IsOpenEmbedding.of_continuous_injective_isOpenMap` combines this fact with
its original continuity and injectivity. `IsEmbedding.toHomeomorph`
then supplies the homeomorphism onto its literal range. No Hausdorff or
compactness theorem is needed for this implication.

`JainFirst/Analysis/NativeCurveLocalFullness.lean` already exposes the
corresponding local-coordinate engine (`isOpenMap_of_realCoordinates` and
`isOpenEmbedding_of_realCoordinates`). The record `FaceCollars` in
`JainFirst/Unconditional/Gluing/CollarAssembly.lean` has precisely five
fields: radius, radius positivity, image, openness of that image, and a
homeomorphism `Ioo 0 radius ≃ₜ image`. The construction above fills them
without extra geometric data. Existing ordinary and trine coherent-collar
modules use the same packaging pattern.

This does **not** fill
`JainFirst/NativeInterface/V2/Gluing.lean`'s
`NativeEndGluingAcceptance`. That stronger interface includes original
native configurations and Sobolev realizations, both frame realizations,
coverage of every fully convergent sequence, an equivalence between
parameter convergence to zero and `FullConverges`, and uniform first-jet
comparisons on the collar. An open embedding of the positive-scale curve
proves none of these additional statements. The current graph explicitly
retains full convergence, coverage, compatibility and physical realization
as separate actions. Retire only the narrowed punctured-collar assembly,
and preserve those actions and their same-data assumptions.

## 5. Independent continuation checks

### Weighted boundary parity

`NativeCylindricalWeightedBoundary.weight_sum_eq_zero` is generic in a
compact Hausdorff one-manifold with boundary, an injective finite
enumeration of its entire geometric boundary, and a continuous discrete
weight valued in a characteristic-two commutative ring. Its proof uses
parity on clopen weight fibres. It has no cylindrical-geometry or
particular-index premise.

Interior local constancy alone is not the whole `Continuous w` hypothesis.
The companion `continuous_of_interior_and_boundary_sequences` also needs
the eventual boundary value along every approaching interior sequence.
The actual collar class-addition and coverage inputs already required by
the sole consumer `continuation-homotopies--weighted-boundary` provide
that eventual value and its identification with the composition,
identity and end-breaking terms. Keep all those inputs, together with
`parameter-boundary-topology` and `parameter-weight-constancy`, and apply
the generic parity theorem there. No new continuous-weight geometric
producer is being hidden.

### Negative-index bubble remainders

`JainFirst.Floer.SplitProduct.regular_index_nonneg` proves
`0 <= D.index` from surjectivity of an arbitrary continuous linear map D.
The retained numerical action already produces a negative index for the
actual remainder. The regularity actions supply surjectivity for that
same operator: the fixed-K state derivative, or the selected H_tau
state-plus-geometric-parameter derivative. The two inequalities
contradict each other. Preserve all three original prerequisites at
every consumer. Extraction, class attachment, index loss and same-family
regularity remain separate work; no autonomous-translation subtraction
or compactification assumption enters this contradiction.

### Parameter index

The accepted `moving_geometricDerivative_index` and
`compact_geometricDerivative_index` in
`NativeRelativeContinuationSectionMoving.lean` and
`NativeRelativeContinuationSectionCompact.lean` concern the literal
relative section, with the original perturbation fixed and its geometric
neck variable retained. They prove the full derivative index is the
unchanged state index plus one. The moving theorem differentiates the
actual geometric gauge and its horizontal terms. A zero or redundant
parameter column does not invalidate finite-dimensional stabilization.

Both theorems have an explicit `hL` that the original frozen-state
operator is Fredholm. Do **not** treat the sentence "the full derivative
is Fredholm" as if it alone supplied that argument. The current original
`parameter-fredholm` contract also requires attachment to the exact full
continuation state block and depends on the state-Fredholm construction;
its required H_tau attachment remains unfinished upstream. The original
`parameter-sections` contract retains all native readouts and coefficient
domains. The separate `actual-index-attachment` retains the geometric
Maslov interpretation of this same H_tau state block. Thus the proposals
do not remove or hide that attachment.

For a full chart, including a half-line boundary chart at neck zero,
the tangent parameter dimension is one. For the identity **face
restriction**, freeze the parameter: `moving_section_realizes` and
`compact_section_realizes` already identify the frozen section derivative
with the same L, giving a dimension-zero increment. Confusing these two
indices would be incorrect. With these distinctions and the original
upstream obligations retained, the separate numerical index action is
redundant.

### Composition energy from the general compactness theorem

The original `parameter-ordered-levels` contract explicitly extracts the
two **canonically recentered comparison-window** levels when the neck
tends to infinity. It retains these levels even if their maps are
stationary. `parameter-equation-passage` also requires recentering bounded
offsets from a window by that same offset before naming the limit as a
native K_1 or K_2 strip. Thus this proposal does not import an unproved
matching of arbitrary autonomous centres.

For a fixed original composition pair, the retained
`composition-recovered-index` gives actual state index zero for every
sufficiently late recovered strip. The original
`parameter-fixed-index-energy` then supplies a common energy bound. Any
sequence of neck parameters tending to infinity, and any subsequence of
it, admits a further ordered extraction. The existing required
`index-zero-boundary-classification` says that at infinite neck its only
levels are a composition pair, with no autonomous level or bubble.

The unchanged `composition-physical-jets` makes the very same two window
readings converge to the originally prescribed u_1 and u_2. The generic
`ContinuationLimitUniqueness.central_map_unique`, applied after each
canonical window reparametrization, identifies the extracted compactified
maps with those maps. Its statement assumes compact local readings, not
an energy limit. `central_full_ends_eq` then identifies their full chords;
`continuation_eq_of_map_eq` identifies the same native strips. One may
equivalently use uniqueness of pointwise limits and compactified-map
extensionality directly.

The unchanged general `parameter-limit-energy` now gives convergence to
`E(u_1) + E(u_2)` on that further subsequence. The subsequence criterion
gives convergence of the original energy sequence, and the real-parameter
sequential criterion gives the asserted neck limit. This retains the real
no-loss-of-energy theorem: it removes a second proof specialized to glued
recoveries. It neither replaces energy convergence by an upper bound nor
infers it from local convergence alone.

The sole consumer, `composition-collar`, already has the recovered index,
physical jets, native finite energy and the general parameter
compactification in its dependency closure. A recursive check of the
baseline graph confirms that the parameter compactification's own cone
contains no composition-correction, composition-collar or
composition-total-energy node. The argument is therefore noncircular and
does not strengthen an upstream producer. The corresponding
end-breaking-energy proposal is not accepted here: matching an extracted
autonomous centre with the chosen gluing centre remains an additional
issue, and the energy-dependent fixed-K uniqueness theorem cannot be used
to assume the energy convergence being sought.

## 6. Further native assembly and square-zero consequences

### Native disc strips

`Floer.Strip` in `JainFirst/Floer/StripCore.lean` has fields for its
continuous compactified map, both full ends, both compactified boundary
edges, closed-strip smoothness, the original pointwise equation and
integrability of the original energy density. There is no additional
Fredholm, quotient, class or Sobolev-comparison field.

Use the literal map of each regional measured zero of the original C.
`ConformalRetainedDiscSection.map_ends` supplies both full chord paths.
`map_original_boundary` supplies the two original brane conditions at
every finite strip coordinate. `RetainedNativeDiscSection.realized`
starts with the exact identities identifying those two brane supports
with the original labels. For an ordinary stage the labels are closed by
`Floer.V4.isClosed_vertexConstraint` and
`NativeStripConvergence.isClosed_edgeStage`, including the empty stage.
The inverse image of either closed label under the continuous edge map
is closed and contains `range stripParameter`; the latter is dense by
`Native.Slice.Block.denseRange_stripParameter`. `closure_minimal` therefore
gives the label condition on the complete compactified edge. This exact
argument already occurs in the checked
`actual_trine_measured_zero_regular`; the trine supports are compact and
closed there.

The unchanged smooth-recovery action supplies the `smooth` field.
`DiscPhysicalEquation.Consumer.original_ordinary_correction_maps_equation`
and the trine counterpart supply the equation in the exact full carrier
and original scale range. `DiscFiniteEnergy.ordinaryFamily_finiteEnergy`
and `trineFamily_finiteEnergy` supply the original `stripDensity`
integrability on that same range. They retain the same measured states,
nodes, datum and tube maps. Their Conditional statuses and original
input hypotheses must remain unchanged.

The resulting `Strip` value has a definitionally prescribed map, so
constructing the family pointwise does not select new solutions. Its
coherence is inherited from C. This closes only the assembly after these
inputs; existence and regularity of C remain unfinished. Replace the
native-strip node by its original prerequisites at every consumer.

### Ordinary and local square zero

`GraphOrdinaryDiscPotential.boundaryPotentials_generic_cancel` is
quantified over the same `OrdinaryStageFamily P`, all stages including the
empty stage, and the original generic circulation. It evaluates the full
native boundary potentials with P's own frozen structures and original
native Maslov maps. The retained Open curved identity already identifies
the square of that same complete native differential with the sum of
these potentials times the identity. Substitution of the proved zero
scalar is the entire additional step. Keep the curved identity and
same-family potential cancellation directly at the two consumers of
`pair-square`.

For the local height datum,
`NativeHeightTrine.selectedBoundaryPotentials_inverse_cancel` uses the
same selected F and a, original two boundary branes and full native
Maslov-two fibres. Its units are exactly `fun i => (f i)^(-1)` under the
original incidence conservation `sum i, f i = 0`. Its proof uses
`inv_inv`; it makes no selection of new coefficients. The local curved
identity remains Open and supplies the same complete four-chord matrix.
Substitution again proves its square is zero. All original potential and
coefficient prerequisites of `pair-square--local-height-zero` must be
preserved at `vertex-zero`.

`vertex-zero` is Conditional on a supplied square-zero hypothesis. Its
status and the exact hypothesis text, "Square zero for the very same
selected height datum, complete native matrix and coefficients", must
remain unchanged. A bookkeeping reference may point to the surviving
local-curvature producer because the already proved potential
cancellation supplies the intervening rewrite. This does not claim the
curvature identity alone logically implies square zero at arbitrary
coefficients, and it does not remove `hSquare` from the Lean endpoint.

### Specialization to the prescribed vertex coefficients

`GenericCirculation.exists_vertex_involution` supplies an automorphism of
the same generic coefficient field fixing the first incident circulation
value and interchanging the other two. `trineSwapIndex` is exactly
`Equiv.swap 1 2` on `Fin 3`. For the already fixed incident units f_i,
`Units.ext` and the three finite cases therefore give

```text
Units.map sigma.toMonoidHom (f_i) = f_(trineSwapIndex i).
```

The prescribed local units are lambda_i = inverse(f_i). Apply `map_inv`
for the monoid homomorphism `Units.map sigma.toMonoidHom` and take inverses
of the preceding equality. The result is exactly the `hSigma` argument of
`NativeTorusWeights.nativeHeightFiniteMatrix_eq_zero`, with no new
coefficient construction. Values on unrelated graph edges need not be
fixed.

The selected varying-vertex-data constructor already retains the native
count implication universally in lambda and sigma for the same selected
F, a and full finite isolated carriers. Its proof uses that same family's
height, antipodal and factor-swap symmetries and actual endpoint parity.
Apply the implication at these inverse incident units and sigma, using
the same-matrix `hSquare` from the still-required local curved identity
and actual potential cancellation. Matrix extensionality, or the direct
matrix theorem, gives the original `vertex-model` conclusion. Keep all
six original prerequisites at its sole consumer `joint--base-zero`.
There is no new source wrapper claimed here and no geometric premise
discharged by the three-case algebra.

### The canonical empty-stage matrix

`GraphCoefficients.nativeBaseCounts_matrixOver_zero` in
`JainFirst/Pairwise/GraphNativeFiniteCount.lean` transfers the full local
inverse-incidence weighted zero sums to the complete native base matrix
over the same coefficient field. Its product-Hamiltonian and
product-structure hypotheses are exactly the already accepted
`joint--base-hamiltonian` and `joint--base-complex-structure` statements
with the local datum fixed to `fun _ => F.data aL` and additive constant
zero. The original `ordinary-stage-class-referee.md` already checks that
exact application, including the reindexing convention.

The definitions in `NativeGraphModuli.lean` and `GraphNativeCount.lean`
show that `canonicalStageCounts` and `nativeBaseCounts` then have the
same datum P(empty), the same complete native chord and isolated-strip
types, and the same `stageIsolatedExponent`. The supplied versus
constructed `Fintype` instances are equal by subsingleton elimination;
the dependent family of endpoint-fibre instances is likewise a
subsingleton. No new quotient equivalence, reweighting, cutoff, or
finite-carrier comparison theorem is required. At the original field,
`StageCounts.matrixOver_eq_matrix` is definitional equality.

The local zero-sum hypothesis is exactly the conclusion of the retained
conditional `vertex-zero` after the inverse-unit specialization above;
the full four-chord enumeration and arbitrary-endpoint count theorem are
already part of its accepted source. Apply the product-transfer theorem,
identify the canonical record as above, and retain every one of the
eleven original prerequisites at the sole consumer `target`, recursively
substituting any other retired nodes. This removes a repeated
specialization, leaving all geometric inputs and the same-family
square-zero premise in place.

## 7. Homotopy compactness assembly

The original parameter-compactification record describes full compactness
of the same low-dimensional H family and expressly leaves manifold
boundary charts downstream. It is not the stronger general V2
`CompactificationAcceptance` record. Its 24 original prerequisites are
preserved at every consumer in the proposed retirement.

Write U for the original native index-zero parametric solutions with
neck at least zero. Add the actual composition and interior end-breaking
configurations F. The original `parameter-convergence-topology` constructs
a metrizable topology on exactly this carrier, extends the original
native topology, requires uniqueness of the represented H-limit, and
identifies convergence with the prescribed parameter limits, canonically
recentered maps, full energy convergence and class attachment. All of
that geometric work remains Open in the unchanged action.

F is finite using exactly the already required data. The accepted
`CylindricalAlignedMembers.retainedData_outgoing_chords_finite` and
`retainedData_incoming_chords_finite` give the full original chord
carriers. The latter's `edge not in s` premise is the original proper-stage
condition, including the empty stage. The original K finite-count action
makes every composition fibre finite, so its union over middle chords is
finite. At each end-breaking face the original H count-finiteness action
makes the entire state-index-minus-one fibre of **pairs (tau,u)** finite.
The accepted `CylindricalEndBlocks.selectedStageRigidFinite_all` covers
every original autonomous index-one quotient, including equal endpoints,
at the same selected tuple. There are finitely many intermediate chords
and two attaching ends. These are already prerequisites of the original
topology construction; no extra finiteness producer is introduced.

For a sequence in U, the fixed-state-index-zero energy bound is uniform
in the neck. Pass to a neck subsequence converging in the compact extended
nonnegative interval. The retained ordered extraction, matching,
index-zero classification, class attachment and full energy conservation
give a limit in U or F. In the unbroken case the retained unbroken-map
convergence supplies the full compactified-map limit. The exact
convergence equivalence of the unchanged topology makes this a convergent
subsequence of points in U union F, with the original confinement window.

For a general sequence in U union F, infinitely many visits to finite F
give a constant subsequence. Otherwise the sequence is eventually in U
and the preceding extraction applies. Hence the exact retained space is
sequentially compact. The pinned Mathlib
`compactSpace_iff_seqCompactSpace` converts this to compactness for its
metrizable topology. No topology is replaced and no additional
H-specific limit uniqueness is inferred from extraction.

This argument does not assert that every listed broken point is
approached by an unbroken solution. The unchanged actual composition and
end-breaking collars provide those sequences in the same topology;
their coverage and the final `parameter-boundary-topology` supply the
manifold boundary and the required density. Their existing order is
preserved. The more ambitious collar-first topology reordering is not
accepted here. Exact source hashes and all eleven consumer rewrites are
in `continuation-compactification-candidate.json`, independently checked
against the original contracts for this review.

## 8. Source provenance

The following SHA-256 values match the current accepted aggregate source
inventory, with direct action receipts for the uniform frames and value
bound. The class-surgery and finite-carrier sources match the existing
disc-face-index and disc-residual acceptance records.

| Source | SHA-256 |
| --- | --- |
| `DiscScaleFrames/LocalChart.lean` | `430e71aa47d314289fbe53fb8092be80dab9f7b728e9bb628ce237331fe43757` |
| `DiscScaleFrames/Main.lean` | `f4c2237029d5e627726b543a29944dadd43f6c6b8f8c75cc214ccdccdb35ba1a` |
| `DiscScaleFrames/PhysicalValues.lean` | `1b2198c72809780f36a99f6c8a0d1b49630c71b46e33bd3b04c0aa1e7e15b0a7` |
| `DiscNonlinear/RetainedJointOriginalDiscWUniformFrames.lean` | `e7a500562baeab5ff28d240abc9ac40d10d9b777c12a3bf6852203e2e072b76f` |
| `DiscNonlinear/RetainedJointOriginalDiscWMeasuredValueControl.lean` | `c2241cbd80a4b8b9006f12b8a57100dbacc0dc9beaeebabcd1c0bdb8a6baf13f` |
| `DiscClassSurgery/Ordinary.lean` | `e71ae1962d0ebfd66fb32a2cc83be6eb7a4d48032cde6adfd444870f9b38bf2d` |
| `DiscClassSurgery/Trine.lean` | `c8e35408bad3b31811b7b3351d6e490593dccaa25fb17abcc8f37c7c29b6fa05` |
| `DiscResidual/Faces.lean` | `9144f9bae75de67124fa8d2d15a19823b86404f80f1b107d37fbc7fc2a58f90d` |
| `Analysis/NativeCurveLocalFullness.lean` | `69f227b948aadd07ebd51cea770978b9ea679ce1a2810be09bbe29b3e203b244` |
| `Gluing/CollarAssembly.lean` | `ccda0621377dfc19fdf7c9329afb6a388d0cd08a84e43ba9cdd5b1d72a304fa9` |
| `DiscPhysicalEquation/Consumer.lean` | `5bed292ecdf0b800b332dadbd859db641d3c7484c7979ca4eab7bbead582eb8b` |
| `DiscFiniteEnergy/Consumer.lean` | `22be5005855550e265d1f2276d9baef776d3111dc8f448e3c27a7affc81a329f` |
| `DiscNonlinear/CompletedTrineFaceWMeasuredZeroRegularity.lean` | `d10e52b075c55867dddc870ccc67db2579749e8337ebaf17624c6a1bd7991e77` |
| `Pairwise/GraphOrdinaryDiscPotential.lean` | `142028fe1d66fcef33aed0859ddc107068669de5cb4102ad7d992a4dec0eb3b1` |
| `Pairwise/NativeHeightTrineBoundaryPotentials.lean` | `46e284208e2c03e83986d49176cf1e5592f4061a86f17f25d3c8a5b40054867b` |

Paths in the table are relative to `JainFirst/Unconditional/` except the
explicit `Analysis/` and `Pairwise/` paths, which are relative to
`JainFirst/`. Continuation
source hashes and accepted run bindings are recorded in the accompanying
`continuation-reduction-review.md`; all four of its listed retirement
candidates were independently checked here, including the exact
energy-free uniqueness source used for the canonical-window argument.
