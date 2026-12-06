# Referee: original selected cylindrical classes and broken weights

**Date:** 6 December 2026. **Lane:** `9171`,
`cross-block-equation--broken-end-weights`.

**Review status:** all **18 new Lean sources** have passed strict checks:
15 implementation modules and three exhaustive audits. Independent source
and mathematical reviews cover the compact-controlled homotopies, confined
finite sewing, five cylindrical consumers and six original-character
modules described below. The audits enumerate **335 actual-origin
declarations**, including **182 private declarations**, and check **89
explicit exported heads**, with only the three standard axioms in the
recursive union. The final current-artifact closure postflight also passed:
all 1,520 project modules in the explicitly described verification environment
have current strict receipts, with no source, configuration, import or
output mismatch. The verification section records its exact scope.
The original broad broken-end action remains open for its unmet boundary
attachment.

| Source family | Author | Independent source/mathematical reviewers |
| --- | --- | --- |
| `CompactControlledSquareHomotopy`, `CompactControlledEmbeddedRetracts` | `action_scout` | `paper_scout`, root |
| `ConfinedFiniteStripSewnClass`, `ConfinedFiniteStripPhysicalSewnClass` | `paper_scout` | `action_scout`; root also read the proof |
| `NativeCylindricalBrokenNecks`, `Classes`, `NoConcentration`, `Weights`, `Retained` | root | `paper_scout`, `action_scout` |
| `NativeCylindricalBrokenCharactersTrace`, `CharactersUpper`, `Characters` | `paper_scout` | `action_scout`, root |
| `NativeCylindricalBrokenCharactersBackground`, `CharactersRemaining` | `action_scout` | `paper_scout`; root also read the background construction |
| `NativeCylindricalBrokenCharactersRetained` | root | `paper_scout`, `action_scout` |

The audit programs also received separate independent mechanical reviews:
`paper_scout` checked the compact and native audits authored by
`action_scout`; `action_scout` checked the confined sewing audit authored by
`paper_scout`. Final accepted-source reviews are bound to the source hashes
listed below.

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
compactified boundary, as distinguished below. The successful strict
source checks and their exact scope are recorded in the verification section.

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

## Exact analytic inputs and their current status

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

A read-only comparison with refreshed upstream `719ab20` records completed
regularity progress by Quadradot and the aligned-regularity lane. In
`NativeCylindricalSelectedAllStripRegularity`,
`exists_completeAllStripPickingCap` combines the end/diagonal cap with the
stationary/cross cap **before** any weight or parameter is chosen.
`select_originalPacket_and_regularCylindricalMembers` calls the original
packet selector once, retains its weight, selects one regular end parameter
`pStar`, constructs the actual certified selection windows `S`, and selects
one member parameter `bStar s` per stage. At each required incoming stage it
intersects the outgoing and incoming residual sets before choosing that
parameter, so both profiles use the same member. The theorem consumes the
original `EndCollar`, `CollarEscapes`, generic-axis and positive-packet-size
hypotheses, and permits prescribed nonempty open parameter sets. These
consumers specialize to the original product reference structure and
`manuscriptUpper`.

The interface with the present proof is exact. If `hAll` is the selector's
final conclusion and `he : edge ∉ s`, then `(hAll s).2 he` is precisely the
incoming `AllStripsRegular` needed here, with `p = pStar`,
`b = bStar s`, `selection = S.inSelect s he (bStar s)`, the corresponding
`S.inRadius` and `S.inLimit`, and the same retained `δ`. The outgoing
counterpart is `(hAll s).1` at that same `bStar s`. No frame, tube, strip,
profile, parameter or weight is replaced. Thus this regularity input is
already available from upstream for the selected manuscript instance; it
is not an additional open analytic gap in that application. The
energy-index and bubble-mass inputs, supplied profile/order/complement-mass
data and actual boundary attachment remain explicit in this package.

This upstream all-strip selection is credited to its own completed lane,
not to the new broken-weight proofs. Our generic retained consumer is more
general in its reference and upper structures and quantifies over already
supplied parameters and weight, so its Lean API still takes all three
analytic propositions. It does not assert regularity for arbitrary
parameters, shrink an already retained weight or reselect a supplied
member. No upstream implementation is duplicated or promoted by this report.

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
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, revision R45,
including the selected-comparison correction merged from upstream
`7fbca3568661301acba89839e61e4260128845fc`. Its current SHA-256 is
`9e1d137e40788577cf94349de9b970f2993d8bb96be147d10f05afaa45709453`.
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

This lane's fixed zero-Hamiltonian strip proof requires no further
manuscript correction. The manuscript's short statement that a Maslov-two
bubble leaves an index-zero strip is implemented by the existing formal
finite principal-chain energy/index argument, rather than by assuming a
single principal strip in advance. This is a more explicit realization of
the exclusion step; the present review does not identify a mathematical
counterexample to the manuscript wording.

The upstream selected-comparison lane did correct the separate comparison
paragraph near lines 1323–1353. Its earlier energy-equals-area assertion
needed a curvature allowance once auxiliary Hamiltonian perturbations are
introduced. We preserve that correction and the regenerated PDF; they are
upstream work, not a manuscript change authored by this package. The
new paragraph keeps the original entire almost complex structure, both
endpoint equations and the original test curves, while allowing an interior
source perturbation supported in one enlarged compact target window. This
matches `NativeCylindricalSelectedComparison.exists_retained_families`
and `retained_family_curvature_bound_on_ball`: for the same retained member,
they construct both comparison directions and bound the absolute curvature
on a fixed bounded auxiliary-parameter ball. The ordinary zero-Hamiltonian
strip still uses the tight `window (WB.C + 2) WB.H`; the auxiliary comparison
uses `window (WB.C + 3) (WB.H + 1)`. Our class and weight statements apply to
the former original strip datum and do not silently become statements about
the perturbed continuation equation. The comparison family also does not
change our coefficient normalization or supply the missing compactified
boundary attachment.

The signs in the corrected paragraph agree with the manuscript's declared
convention. It uses `ι_XH ω = -dH`, whereas TauCeti's
`SmoothTwoForm.IsNondegenerate.eval₂_hamiltonianVectorField` states
`ω(X_K, v) = dK(v)`. Thus the same vector field and equation use
`K_native = -H_paper`. The native
`ContinuationStrip.density_eq_area_add_derivative_sub_curvature` and
`ContinuationStrip.energy_eq_of_area_limit` have a minus-curvature term;
the corresponding paper identity has a plus-curvature term. The absolute
curvature allowance is unchanged by this scalar translation. This is a
source-convention check, not a new compiled translation theorem. The
upstream [comparison evidence](selected-cylindrical-comparisons.md) and
[independent referee](selected-cylindrical-comparisons.referee.md) record the
same distinction. A uniform total allowance as the two transition regions
separate remains explicit in the corrected manuscript. The fixed-family
curvature theorem alone does not construct that long-neck homotopy, its
regularity, its compactification or its boundary count.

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
construction and actual retained selected-sequence consumers have passed
strict checks. The boundary attachment remains a separate unmet obligation.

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
The relevant source checks and origin audits have now passed. A future
`Conditional` status would describe the explicit analytic and profile
inputs, with regularity available upstream at the selected manuscript
witness. This is a recommendation for a future structural
refinement, not a change made by this package. Adding that node would require
a structural blueprint revision and a new freeze; this session preserves
its node set and records supporting evidence on the existing action. No
metadata or layout change is made by this report.

## Verification

All 18 new sources passed the pinned `leanprover/lean4:v4.36.0` compiler
with `-DwarningAsError=true`, one compiler thread and the shared limit of
two concurrent compiler processes. Each successful receipt records
`exit_code = 0`, `inputs_unchanged = true`, matching source/configuration
and direct-import bindings before and after the check, and hashes for all
six output parts: `.olean`, `.olean.private`, `.olean.server`, `.ilean`,
`.ir` and `.ir.sig`. All 18 current source hashes have been independently
compared with both accepted receipt snapshots.

The three audit logs give the following actual results. The native audit
also distinguishes 34 required definition/abbreviation heads and 50
required theorem heads; with the other audits this is 34 definitions and
55 theorems among the 89 required exported heads.

| Audit | Implementation origins | Actual-origin declarations | Private declarations | Required exported heads |
| --- | ---: | ---: | ---: | ---: |
| `CompactControlledAudit` | 2 | 25 | 22 | 3 |
| `ConfinedFiniteStripAudit` | 2 | 10 | 8 | 2 |
| `NativeCylindricalBrokenAudit` | 11 | 300 | 152 | 84 |
| **Total** | **15** | **335** | **182** | **89** |

“Private” is the exact `isPrivateName` count, not a combined count of
private and generated declarations. Every generated declaration belonging
to an implementation origin is included in the complete inventory,
regardless of its visibility. The 89 heads are the required named public
APIs; additional generated nonprivate declarations are also included in
the total of 335. Each required head is checked for its actual
origin, public visibility and theorem/definition kind; each implementation
is both a direct public import and a direct import-all of its audit.
Every inventoried declaration is recursively restricted to
`propext`, `Classical.choice` and `Quot.sound`, and the actual union in all
three logs is exactly those three axioms. The mechanical review also
checked the pinned `Lean.collectAxioms` implementation: it switches to
the private checked-kernel environment, the same map used by the inventory.
Private names cannot silently disappear through public-view lookup.

The final current-artifact closure postflight passed. Its inventory comes
from an actual Lean `Environment.header.moduleNames`: the helper uses
module-system `import all` for the three compiled audit roots and explicitly
imports 28 private project source-compilation inputs listed in the closure
file. Ordinary exported imports, and even the three audit import-all
declarations alone, do not expose all private source-compilation ancestors.
The recorded environment therefore includes those declared inputs; it is
not a synthetic union represented as the closure of three ordinary imports.

That environment contains 10,154 modules, including exactly 1,520 project
modules with fresh strict receipts matching their current sources,
configuration, direct-import parts and outputs. All 4,293 recorded project
import edges are present. All 9,120 project artifact parts, and all 60,924
parts across the complete environment, are present; all 18 owned roots and
their 108 parts match the accepted checks. The exporter reports no missing
sources, missing parts or postflight mismatches. The independent report
check reconciled the inventory with the actual-environment module list and
recomputed its module, edge and artifact-part counts. Mathlib and TauCeti
artifacts were restored from official caches for the exact pinned revisions;
this evidence does not claim their fresh source compilation.

The [high-level certificate](native-cylindrical-broken-weights.json),
[verification summary](native-cylindrical-broken-weights/summary.json),
[exact module closure](native-cylindrical-broken-weights/exact-module-closure.json),
[compressed import inventory](native-cylindrical-broken-weights/exact-import-inventory.jsonl.gz)
and [18 raw strict receipts and logs](native-cylindrical-broken-weights/owned-strict-checks/)
record the machine-readable scope. These checks cover this contribution
and the listed dependency closure, not every unrelated module in the
repository. Kernel acceptance preserves the explicit mathematical inputs;
it does not assert that every conditional input has already been
constructed by this package.

| Final evidence file | SHA-256 |
| --- | --- |
| `summary.json` | `b9f86554d9e39f4e58be6e71379dbf538ee352587c4e75e0ba2831407f129fc4` |
| `exact-module-closure.json` | `e474a91944e73af30a7df35428b83dc2771773b8ce7dcf26d6ec9847f4bbc165` |
| `exact-import-inventory.jsonl.gz` | `a98c813941ea0d96ee3c81cd7a1f1313f1ff947de717550dda2780424b555944` |

### Pinned compiler and configuration

| Input | SHA-256 |
| --- | --- |
| Lean executable | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| `lake-manifest.json` | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |

### Frozen accepted source fingerprints

The author/reviewer table and all final accepted-source reviews above
refer to these exact bytes. The high-level certificate binds this final
report separately, avoiding a circular hash reference.

| Source | SHA-256 |
| --- | --- |
| `JainFirst/Floer/CompactControlledAudit.lean` | `7432178439c34bf1f8be32e2150fed20dcfeb251d07a0d2ca4e0d87a7a1e8e0a` |
| `JainFirst/Floer/CompactControlledEmbeddedRetracts.lean` | `36d21c4f229f7d7f6f3e83f48c835d6c5d14d08022f93fdc22e9a5db3825dfab` |
| `JainFirst/Floer/CompactControlledSquareHomotopy.lean` | `93d0de8bc9fd47b1179ef840bdebc9acf0f839fadcd0a8e38cfbe8490feeb3ff` |
| `JainFirst/Floer/ConfinedFiniteStripAudit.lean` | `35e0749029c6ab7b927674c181c8942481ef7b0b5afbeb425dffde12cf916064` |
| `JainFirst/Floer/ConfinedFiniteStripPhysicalSewnClass.lean` | `4220036d9530423dda739290d7333ffb6e0e856bf3c116c108f408ba8ea031ac` |
| `JainFirst/Floer/ConfinedFiniteStripSewnClass.lean` | `acc7ef863c69fb2c8399214697b2b0e6790921be026a7885eee1f85845de9b56` |
| `JainFirst/Pairwise/NativeCylindricalBrokenAudit.lean` | `9cd74664362137738b7ac51731f41d08db2337b7a6bbf11a6dd85a719d5bc878` |
| `JainFirst/Pairwise/NativeCylindricalBrokenCharacters.lean` | `ad3515b7d02fbc7c460c67d2eb1160b7f5f35c25d50443cb9720d13777f6f98c` |
| `JainFirst/Pairwise/NativeCylindricalBrokenCharactersBackground.lean` | `7d0a739353f98b2177c3ee1c28ad63b2a8162d551104f523dc214276a5304504` |
| `JainFirst/Pairwise/NativeCylindricalBrokenCharactersRemaining.lean` | `02f22ee17df20c80def7edaa1de3d84463269dab614bcd4893ea9259c9f51278` |
| `JainFirst/Pairwise/NativeCylindricalBrokenCharactersRetained.lean` | `a9c2e83546ca604694e9508b637fc916e1b7a707d568f39b487560f66774b192` |
| `JainFirst/Pairwise/NativeCylindricalBrokenCharactersTrace.lean` | `c79722aa3879a80bf67c17c9870c0ba346ccd009e0fcb946fbf2038ae5d619a5` |
| `JainFirst/Pairwise/NativeCylindricalBrokenCharactersUpper.lean` | `711f5255799296b77139a822c0d16f0c806bf25c8c949f7883e02f0098d0271a` |
| `JainFirst/Pairwise/NativeCylindricalBrokenClasses.lean` | `607b89418e697841821c85d5a18892fce166621d155aa435d50d35b9669fd8a7` |
| `JainFirst/Pairwise/NativeCylindricalBrokenNecks.lean` | `33a926513ce6faed9375dffcb5f0231873f02f1a58a5ab80dbbae6a100fe6933` |
| `JainFirst/Pairwise/NativeCylindricalBrokenNoConcentration.lean` | `6455833c6b20d8bd6acfcf19488ca2052f429ccc51d3a22326b1e5e126ad5e6a` |
| `JainFirst/Pairwise/NativeCylindricalBrokenRetained.lean` | `f60d87c3b230d4af408ef5648e2807b541ed350333f4c9823008033bb80755f1` |
| `JainFirst/Pairwise/NativeCylindricalBrokenWeights.lean` | `4a3b435971cca2e05935b217f81ab3b0256bfa74bbc7261b1eae619eca11aa1c` |
