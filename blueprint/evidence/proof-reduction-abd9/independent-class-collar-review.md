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

## 6. Source provenance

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

Paths in the table are relative to `JainFirst/Unconditional/` except the
explicit `Analysis/` path, which is relative to `JainFirst/`. Continuation
source hashes and accepted run bindings are recorded in the accompanying
`continuation-reduction-review.md`; its three operator/topology candidates
were independently checked here. The composition-total-energy candidate
in that report is outside this review's accepted list.
