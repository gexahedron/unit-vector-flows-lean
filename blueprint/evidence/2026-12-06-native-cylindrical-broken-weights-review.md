# Referee: original selected cylindrical classes and broken weights

**Date:** 6 December 2026. **Lane:** `9171`,
`cross-block-equation--broken-end-weights`.

**Review status:** source and mathematical contract review covers the
compact-controlled homotopy, the two confined finite sewing modules, the
five cylindrical consumers, and the six original-character modules described
below. The author/reviewer table records the independent reviews. The compact
homotopy/retraction and confined sewing modules, their two audits, and the
five common-character construction modules (background, trace, upper,
remaining, and the global labelled evaluation), and the cylindrical neck,
class-conservation, no-concentration and quotient-weight consumers have
passed strict checks: **15 of the 18 new Lean sources are accepted**.
The two retained consumers and the native audit remain pending.
Complete-package compiler receipts, final origin inventories and final source fingerprints
are **pending**. This document does not certify a complete successful build
or authorize a blueprint status change.

| Source family | Author | Independent source/mathematical reviewers |
| --- | --- | --- |
| `CompactControlledSquareHomotopy`, `CompactControlledEmbeddedRetracts` | `action_scout` | `paper_scout`, root |
| `ConfinedFiniteStripSewnClass`, `ConfinedFiniteStripPhysicalSewnClass` | `paper_scout` | `action_scout`; root also read the proof |
| `NativeCylindricalBrokenNecks`, `Classes`, `NoConcentration`, `Weights`, `Retained` | root | `paper_scout`, `action_scout` |
| `NativeCylindricalBrokenCharactersTrace`, `CharactersUpper`, `Characters` | `paper_scout` | `action_scout`, root |
| `NativeCylindricalBrokenCharactersBackground`, `CharactersRemaining` | `action_scout` | `paper_scout`; root also read the background construction |
| `NativeCylindricalBrokenCharactersRetained` | root | `paper_scout`, `action_scout` |

The upstream rigid-lane proof in
`Pairwise/NativeCylindricalRigidNecks.lean`, published in
[PR #15](https://github.com/gexahedron/unit-vector-flows-lean/pull/15) and
read from refreshed main `5b22be6`, is an inherited prerequisite, not a proof contribution of this
package. The integration uses its `confined_compact_slice_width` and
`confined_exterior_neck_close` directly. The root removed the overlapping
draft proofs after refreshing main; `paper_scout` and `action_scout` reviewed
the replacement and preservation of the actual cut and chord witnesses.

## Result and original action

The new proof addresses a real geometric gap between a finite broken limit
and the class of its original cylindrical sequence. The ambient cylinder is
noncompact. The proof uses one compact image region, derives estimates on
the whole physical necks, and constructs a relative homotopy fixing the two
complete exterior chord paths. It then identifies the signed integral
labelled class of every sufficiently late member of the **original supplied
sequence** with the sum of the classes of its **original selected profiles**.
It does not assume the desired class or weight identity.

Writing those profiles as `v₀, …, v_N`, the geometric conclusion is

\[
  [u_n]=\sum_{i=0}^{N}[v_i]
  \qquad\text{for all sufficiently large }n
\]

in the original integral `PolygonClass`, which retains the open end data.
For two selected profiles, the final original-character specialization is

\[
  \operatorname{wt}_f(\llbracket u_n\rrbracket)
  =\operatorname{wt}_f(\llbracket v_0\rrbracket)
   \operatorname{wt}_f(\llbracket v_1\rrbracket),
\]

again eventually on the original sequence. Here the brackets denote the
actual translation-quotient points, and the same original circulation `f`
and common labelled evaluation occur in all three factors. The exact
remaining analytic and profile hypotheses are listed below.

The current action in `blueprint/milestones.json` says:

> The actual labelled weight on every cross-block broken end equals the
> product of its two component weights.

Its assumption note additionally fixes the actual zero-Hamiltonian
cylindrical datum, full ordered chords, selected physical family, and
original upper and lower characters. The existing compact-stage
`NativeGraphFiniteSelectedBreakWeights.lean` is supporting evidence for this
action, not its cylindrical application. The new contribution supplies that
missing noncompact selected-cylinder class argument, constructs a common
evaluation with the original upper and lower characters, and supplies its
named quotient-weight consumer on the literal retained member. A full claim
about every boundary point still needs its attachment to the actual
compactified boundary, as distinguished below. All contributions receive
compiler credit only after their actual checks succeed.

## Exact source coverage

All paths in this table are under `JainFirst/`.

| Source | Mathematical contribution reviewed |
| --- | --- |
| `Floer/CompactControlledSquareHomotopy.lean` | Uniform closeness on one compact image set gives a homotopy in the original target, preserving both original closed labels and every complete longitudinal column on which the maps agree. No compactness of the target is assumed. |
| `Floer/CompactControlledEmbeddedRetracts.lean` | Constructs the required target and label neighborhood retractions from the literal smooth ambient and brane embeddings. The ambient embedding is retained by an explicit equality. |
| `Floer/ConfinedFiniteStripSewnClass.lean` | `Strip.exists_pos_polygonClass_eq_sum_of_close_sewn_clocks_on_compact` proves the exact integral class sum by synchronous finite path sewing, the relative homotopy, longitudinal reparametrization, and signed-square subdivision. |
| `Floer/ConfinedFiniteStripPhysicalSewnClass.lean` | `Strip.eventually_polygonClass_eq_sum_of_finite_physical_necks_on_compact` derives the close clocks from growing physical body windows and uniform control on the complete exterior and internal necks. |
| `Pairwise/NativeCylindricalBrokenNecks.lean` | Applies the upstream rigid-lane compactified-width and complete exterior-neck estimates to the original finite cuts. Proves `connected_neck_close` and the internal-neck part of `selected_finite_neck_close` using compact lower-label images, closed upper labels and discrete intersections, retaining the same original full chord on each interval. |
| `Pairwise/NativeCylindricalBrokenClasses.lean` | `exists_selected_finite_class_subsequence` applies the actual confined moving cuts and endpoint matching. `selected_finite_polygonClass` upgrades the result to eventual equality on the original sequence by a bad-subsequence contradiction that retains all profile witnesses. |
| `Pairwise/NativeCylindricalBrokenNoConcentration.lean` | Excludes concentration on each original selected profile by applying the existing full-index-two exclusion to its actual longitudinally shifted sequence with the same selected physical family and weight. |
| `Pairwise/NativeCylindricalBrokenWeights.lean` | Constructs retractions using the literal cylindrical ambient inclusion; derives energy bounds and empty concentration from the same analytic selection; obtains multiplicativity for any one fixed additive evaluation and multiplicative character, including a two-profile statement on actual translation-quotient points. |
| `Pairwise/NativeCylindricalBrokenRetained.lean` | `retained_crossIncoming_polygonClass` and `retained_crossIncoming_two_level_weight` instantiate the geometric hypotheses at the actual `retainedData hQ W p s b`, its original embeddings and its buffered confinement window. |
| `Pairwise/NativeCylindricalBrokenCharactersBackground.lean` | Realizes the specified integral relative character through the actual relative universal-coefficient section, proves its lift equation from ambient first-homology vanishing and the exact absolute restriction, and proves that vanishing for the literal noncompact cylindrical target. No relative-first-homology premise is inserted. |
| `Pairwise/NativeCylindricalBrokenCharactersTrace.lean` | Proves on every absolute class that the original trace half-Maslov character is twice the sum of the two original sphere degrees, using the actual incoming slice/projection homotopy and hemisphere normalization. |
| `Pairwise/NativeCylindricalBrokenCharactersUpper.lean` | Assembles the selected trace character and every original remaining-stage component, proves their common full-dart graph background, and constructs the actual upper relative lift. |
| `Pairwise/NativeCylindricalBrokenCharactersRemaining.lean` | Eliminates the auxiliary selected-pair fill by exact equality of actual maps of pairs. On every relative class the remaining characters are the original diagonal or four pole degrees in their untouched coordinates. |
| `Pairwise/NativeCylindricalBrokenCharacters.lean` | Pulls back the original moved lower-cylinder lift, constructs one common labelled evaluation independent of the test-curve profile, proves its original disc and absolute restrictions, and defines the original negative exponent and circulation weight. |
| `Pairwise/NativeCylindricalBrokenCharactersRetained.lean` | Specializes to the literal original-height time-one map and its homotopy, the actual retained member, the same full selected profiles and the original circulation. The final exponent and quotient-weight theorems have no arbitrary evaluation parameter. |

The finite sewing interface has `N + 1` profiles. It covers every nonempty
finite chain, including a single profile. It does not construct an empty
chain or supply an empty/stationary extraction alternative.

## Witness and geometric checks

The source strip and the sewn profile square both take values in the same
compact set used to choose the homotopy tolerance. For the selected-profile
consumer this set is enlarged once to the union of the original confinement
set and the finitely many compact ranges of the filled profile squares.
The enlargement is compact. It does not replace the target manifold or its
labels. The homotopy is allowed to leave this compact set while remaining
inside the original manifold and its prescribed boundary labels.

The square homotopy fixes an agreed column as a full path, not just its two
corner values. At the two exterior columns this fixes the original
parametrized Hamiltonian chords. The two labels remain distinct even where
their geometric supports intersect. The signed-square reparametrization
and subdivision identities use the original orientation and the original
integral mapping-cone class.

The profile order and physical cuts are obtained on one further strict
subsequence. The existing moving-cut theorem gives the required separation
of every adjacent pair of cuts for every index of that subsequence. The
proof applies the upstream rigid-lane estimates to the entire left exterior
tail and the entire right exterior tail, and derives uniform estimates on
each complete internal neck. Convergence
of a single slice alone is not used as a substitute for these estimates.
The matching theorem identifies full chords. The local sewing strip is
constructed by copying the original profile's map, lower and upper sides,
smoothness, equation and finite-energy fields, and transporting only its
two endpoint proofs along those derived full-chord equalities. Its
`polygonClass` is definitionally the original profile class; the final
readback is `rfl`.

The subsequent contradiction argument starts with an arbitrary subsequence
on which class equality fails. `ConfinedSelectedStripProfile.subsequence`
copies the same input chord, output chord, filled strip and concentration
set. It composes only the convergence and mass estimates. Applying the
geometric result to a further subsequence therefore contradicts failure of
the very same class identity. The final theorem concerns all sufficiently
late indices of the supplied sequence, not merely an independently chosen
sequence or a newly selected collection of limits.

The actual retained application uses
`NativeCylindricalAdmissible.bufferedWindow W`. Its compact region is
`commonWindow (bufferedWindow W)` times the two selected sphere factors and
all remaining sphere factors. Existing retained-family confinement places
every incoming strip there, including strips joining the two incoming
components. Properness of the original lower and upper embeddings supplies
closedness of their ranges. Their existing Lagrangian theorems and the
original retained finite-chord theorem discharge the other geometric
hypotheses. The condition `edge ∉ s` is explicit in the incoming application.
No new geometric certificate is assumed by this retained consumer.

## Exact analytic hypotheses remaining

The retained application fixes one
`MixedStageCobordismRelativeUniformFamilySelection` for the actual datum,
original embeddings and selected window. It retains the same `δ`, frames,
tubes and full physical derivatives. It explicitly consumes:

1. `RelativeChainEnergyIndex`: the energy defect between every actual strip
   and every matched chain with the same exterior chords is π times the
   difference of their selected full indices.
2. `ProfileBubbleMass`: concentration of an actual full-index-two sequence
   yields a matched chain with the same exterior chords whose total energy
   plus `2π` is at most the energy of the first source strip.
3. `AllStripsRegular δ`: `0 < δ < η`, and every actual strip of the same datum
   has an onto selected physical derivative at that weight.

These are propositions about the same retained selection, not invitations
to choose a new regular family or shrink an already retained weight.

A read-only comparison with refreshed upstream `25c6a09` identifies a
concrete route to discharge regularity during the initial selection.
`Aligned.retainedStationaryActualRegularity` and
`NativeCylindricalRetainedDiagonal.retainedDiagonalTransfer` provide
uniform caps; the diagonal transfer additionally consumes regularity of
the original compact ends. `Aligned.retainedCrossActualRegularity` supplies
actual cross-strip regularity on a residual set of the original perturbation
parameter. The retained diagonal datum agrees with `retainedData` by
`retainedEndFamily_data`, so these interfaces use the same literal data and
brane embeddings. The strip-class partition and
`Conjugacy.levelRegular_of_actualStripStateRegular` can transfer the three
classes to `AllStripsRegular` for the same selected physical family and
the same weight. That upstream assembly must include the stationary and
diagonal caps **before** choosing the weight, select a parameter with regular
ends, and retain the member parameter in the cross-regular residual set.
The current joint-cap assembly does not yet include both additional caps;
finite, nondegenerate end chords alone do not assert end regularity. This
package quantifies over already supplied parameters and weight, so it
retains `AllStripsRegular` explicitly. No parameter is reselected, no retained
weight is shrunk, and none of the three analytic premises is removed here.

`RelativeChainEnergyIndex` supplies the source energy bound. It also proves
the invariance of the selected full index under the actual longitudinal
shifts. Thus the no-concentration proof applies the existing index-two
theorem to an actual index-two shifted sequence. It never substitutes an
index-one source for the index-two hypothesis of `ProfileBubbleMass`.

The final theorem also takes the original sequence of full-index-two
strips, a positive profile cost, the supplied selected profiles, ordered
centers that separate to infinity, and the residual local-window mass
estimate away from every center. Empty concentration is derived, not
assumed at this level. These hypotheses do not assert integral class
conservation or the desired weight equality.

For two selected profiles, their nonstationarity follows from essentiality
and empty concentration. Source nonstationarity follows from the literal
`CrossIncomingEnds` condition and its distinct full chords. Both factors in
the weight equality are consequently the actual `stripPoint` quotient
points of those same profiles. The theorem does not prove that every
compactified boundary point has exactly two profiles, nor that each
component has full index one. Those are separate boundary/extraction and
index-attachment obligations.

There is a precise **unimplemented downstream handoff** for that index
attachment. In `Unconditional/CrossBlock/Energy/PairArea.lean`, `pairArea`
is a linear map on exactly these original Bool-labelled classes and
`strip_energy_eq_pairArea` reads back the physical energy. Its tangent
transversality input is already available for the literal retained member
from `retained_incoming_tangent_isCompl`, as used in
`NativeCylindricalRigidAligned`. Applying that existing area map to the class
sum gives energy conservation; matching the original full ends and applying
`RelativeChainEnergyIndex` then gives total chain index two. Regularity and
nonstationarity give positive level indices, and the existing
`StripCompactness.index_two_components` gives one index-two level or two
index-one levels when there are no bubble components. An actual boundary
attachment must still establish at least two essential levels. The existing
`NativeCylindricalRigidProfiles.chainIndex_le_source_of_energy_le` already
provides a one-sided index budget sufficient for the two-level numerical
conclusion once those levels are supplied; the new class theorem is not
necessary for that older route. This report records a handoff, not a new
energy or index theorem or a status claim for another lane.

## Comparison with the manuscript

The reviewed manuscript is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, revision R45.
The labelled evaluation discussion near lines 630–712 fixes one evaluation
on degree-two mapping-cone chains modulo boundaries, retains the complete
parametrized strip ends, and derives sewing and reparametrization identities.
The common-window and lower-cylinder discussion near lines 1217–1249
requires these constructions in the noncompact cylinder with one fixed
lower coefficient label.

The new geometric proof follows those requirements: its target is the
literal cylinder, it uses common compact image control, and it obtains
class equality before evaluating any character. In particular, it does
not replace an open-ended labelled class by an absolute or ordinary
relative homology class, and it does not infer a limiting class identity
from an already known algebraic multiplication rule.

The endpoint names require the existing indexing convention to be kept
explicit. `Strip input output` lists the positive end first and the
negative end second: `atInput` is at compactified parameter one and
`atOutput` at zero. R45 writes a strip from its negative end to its positive
end and places its weight in the positive-end row and negative-end column.
`Pairwise/TrineHeightFiniteDifferentialConvention.lean` already records this
endpoint reindexing as matrix transposition, without reversing the strip,
its oriented class or its coefficient. The new class and weight laws retain
the native endpoint order throughout. They do not claim a matrix boundary
attachment, and no strip or weight reversal has been used to hide a
convention change.

I found no contradiction between this proof and the paper requiring a
manuscript correction. The manuscript's short statement that a Maslov-two
bubble leaves an index-zero strip is implemented by the existing formal
finite principal-chain energy/index argument, rather than by assuming a
single principal strip in advance. This is a more explicit realization of
the exclusion step; the present review does not identify a mathematical
counterexample to the manuscript wording.

## Original coefficient attachment and remaining boundary scope

The intermediate weight theorem quantifies over one fixed linear evaluation
`PolygonClass (TopCat.of Target) (stripLabels L₀ L₁) →ₗ[ℤ] Z`
and one fixed multiplicative character. The class theorem is strong enough
for every such specialization. The final original-character consumer instead
uses the explicitly constructed `movingExponent` and `movingWeight`; its
theorem has no arbitrary evaluation parameter. The following existing
constructions supply distinct parts of that assembly:

| Existing construction | Actual domain and role |
| --- | --- |
| `GraphTrace.cylindricalTraceWeight` | The geometric half-Maslov character on the relative second homology of the complete selected-edge trace. |
| `GraphCoefficients.cylinderBrane`, `imageCylinderBrane` | The original or transported lower cylinder lift, pulled back by the literal projection to the graph vertex condition. |
| `nativeTraceEndPolygonDegrees`, `nativeTraceEndImagePolygonDegrees` | One labelled evaluation for the compact full-dart **end** family, with its original stage or transported upper characters. |
| `NativeCylindricalDiagonal.Fibre.restrictedEvaluation` | Restricts a supplied common cylindrical evaluation to an actual compact end fibre and proves the correct disc and absolute naturality. It does not construct that global evaluation. |

The new assembly proves the trace half-Maslov absolute restriction,
assembles the complete upper integral edge character using the original
remaining-stage characters, pulls back the original lower cylinder lift by
the exact full-dart coordinate map, and proves that these lifts have the
same original graph background. `PolygonClass.evaluate` then chooses one
mixed evaluation. The universal-coefficient helper assumes an absolute
restriction only as a generic input; the actual upper construction proves
that equality, in every original integer edge component.

For the remaining components an auxiliary point fills the omitted selected
pair only to use the existing full-stage API. `CharactersRemaining` proves
that composing with every original remaining diagonal or pole pair map
removes that fill as an exact equality of maps of pairs. Consequently the
full relative character, including classes with nonzero boundary, is the
original character in the untouched coordinates. An agreement restricted
to absolute classes would not suffice for this conclusion.

The lower lift is the pullback of the existing `imageCylinderBrane`, not a
new lift selected from its character. Its label is the whole plane times
the original moved vertex condition. The common evaluation is fixed before
the test-curve profile `σ`. Each actual moving lower boundary is included
in that same label by the ambient identity map, yielding `movingEvaluation`.
Its upper-disc and absolute restrictions are proved directly, and the
general disc readback retains the original lower primitive through the
actual pair inclusion.

The final retained application sets the lower homeomorphism to
`chordTimeOneHomeomorph` of the same original base `originalHeightData` and
uses its actual `chordTimeOneHomotopic` certificate. Thus its support is
exactly `originalMovedLower`. `movingExponent` is the negative of that
fixed restricted evaluation, and `movingWeight` is the monomial
`∏ e, f e ^ (-movingEvaluation c e)` with the original circulation `f`.
This matches R45's `λ_e = f_e⁻¹` and `q_e = λ_e²`; the trace factor uses
the original half-Maslov exponent and each absolute sphere has the original
doubled degree.

This construction fixes one permitted common mixed normalization realizing
the **original relative and sphere characters**. It does not assert literal
equality with independently chosen older compact end evaluations such as
`nativeTraceEndImagePolygonDegrees`. The manuscript explicitly chooses end
normalizations by restriction, and allows diagonal conjugacy between
independent choices. Existing `Fibre.restrictedEvaluation` provides the
first route; a comparison with an independent end normalization must use
the established endpoint-gauge route. The universal-evaluation version of
the new weight theorem also proves the same product for any already fixed
common evaluation. None of these facts silently identifies two independent
normalization choices.

After the coefficient specialization, identifying all required
compactified boundary points with the supplied two-profile breakings
requires the original boundary carrier, its collars/convergence and its
index classification. Neither this package nor the cited character laws
construct that boundary. The weighted boundary parity and the final
cross-block equation `d_U a + a d_W = 0` are not conclusions of this package.

## Blueprint recommendation

`AGENTS.md` requires one mathematical action per node, precise hypotheses,
and preservation of selected witnesses. It explicitly forbids closing an
unmet geometric construction with a narrower implication. On the reviewed
scope, keep `cross-block-equation--broken-end-weights` open and record this
package as substantial supporting evidence. The original coefficient
construction has passed strict checks; the actual retained selected-sequence
consumers still require their pending checks. Even after those checks, the boundary
attachment is a separate unmet obligation.

A separate action for **original retained cylindrical selected class
conservation** is justified if it is included as a genuine prerequisite of
the chosen proof. Its statement should be exactly the eventual original
class sum of `retained_crossIncoming_polygonClass`, conditional on the
three same-selection analytic propositions, the supplied selected profiles,
ordered separating centers and residual mass estimate. Its geometric
confinement, closed labels, finite chords, energy bound and empty
concentration should not be listed as new assumptions, because the retained
consumer constructs or derives them. This is a paper-specific cylindrical
attachment, not a new node for a generic homotopy or homomorphism rule.
Its status could be `Conditional` only after the actual strict validation
and origin audits succeed. This is a recommendation for a future structural
refinement, not a change made by this package. The current frozen graph
requires separately authorized structural refreezing; this session preserves
its node set and records supporting evidence on the existing action. No
metadata or layout change is made by this report.

## Verification to complete

The final evidence must bind the exact changed sources, pinned Lean and
Lake configuration, current direct-import artifacts and successful strict
outputs. The three exhaustive audits must enumerate the actual originating
implementation declarations, including private and generated declarations,
and recursively allow only `propext`, `Classical.choice` and `Quot.sound`.
The completed source fingerprints and actual audit counts will be recorded
after the corresponding builds, not inferred from source inspection.

