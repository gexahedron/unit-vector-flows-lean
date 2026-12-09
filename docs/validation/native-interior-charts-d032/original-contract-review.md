# Independent original-contract and manuscript review

## Result and scope

**Source-level result: the existing `NativeInteriorCharts` construction covers the
complete original statement of
`ordinary-low-dimensional-compactification--boundary-interior-charts`.** It
identifies the native full-index-two stratum in both directions, for every
proper ordinary stage, the empty stage, and the same retained local-S datum.
It uses the original class and quotient topologies. No additional mathematical
assumption or manuscript amendment is indicated by this review.

This finding is not compiler or artifact acceptance. Fresh checking of every
implementation and audit root, exhaustive actual-origin axiom/type auditing,
and independent inspection of the resulting executable evidence remain
necessary. The action must remain Open until those requirements are met. The
separately owned common local compactness-selection action remains an explicit
prerequisite; this review does not discharge or remove it.

Reviewer: session `d032` subagent `math_scout`. The reviewer authored this report
and no mathematical implementation, consumer, or audit module. The reviewed
existing implementations are credited to the released native interior-chart
contribution already present in the repository. The new session does not claim
authorship of those proofs.

Source baseline: `b7e3f4be580b0e0d5ffbffddb8a4495224da2ecd`.
Original action record: `blueprint/milestones.json`, canonical JSON SHA256
`ed53744e2f6d5df3749ebd57b5ee3efc2c55b46d7af2da9810156478ec20df7b`
(UTF-8, sorted keys, separators `(',', ':')`, `ensure_ascii=False`).
Manuscript: `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256
`f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.

## Original obligation

The recorded action asks that, for every required retained datum Q and integral
class B, the retained unary quotient identification carry exactly the class-B
nonstationary strips with original full derivative index two onto
`D_Q.OneDimensionalPolygons` of class B, with its original subspace topology.
It expressly requires both directions and local class constancy. Equality of
indices within a class is insufficient. Proper stages must use
`selectedSection`, the empty stage the shared retained product derivative,
and local S the certified native derivative at the common retained weight.

The source proves these stronger, topological statements. The argument does
not define the one-dimensional stratum by index and then identify it by
unfolding that definition: `FloerGeometry.OneDimensionalPolygons` in
`JainFirst/Floer/PolygonGluing.lean` remains the original neighborhood-based
predicate, namely a neighborhood in the original class fibre homeomorphic to
an open subset of the real line.

## Exact native geometry, classes, and retained witnesses

The ordinary realization is literally
`NativeRetainedUnaryGeometry.Stage.geometry G φ P s`, with labels
`mixedStageLabels G`, designated pair `none, some s`, and pair datum
`P.data s`. This includes `s = ∅`. The local realization is literally
`NativeRetainedUnaryGeometry.Trine.geometry F aL`, with labels
`stripLabels globalTrine globalEquators` and pair datum `F.data aL`.
These are the realizations already accepted by the native-geometry prerequisite,
not replacements introduced by this action.

For the ordinary stages the full class is transported through the explicit
`mixedStagePairClassMap G s`; the globally labelled native class must not be
silently equated to an untransported two-label strip class. At local S the
two-label class is already the native geometry's class. The corresponding
`Stage.class_transport` and `Trine.class_transport` theorems record these facts.

The family parameters `P`, `F`, `aL`, the original positive weight `δ`, every
complete input/output chord, and the supplied base product choices remain
arguments throughout. `retainedSelectedInteriorHomeomorphisms` combines the
ordinary and local conclusions on this same supplied data. It does not call a
packet selector or choose a replacement weight or regular member.

The ordinary theorem assumes `AllStripsRegular G φ P hw`, the original local
packet at the same `δ`, and the existing base-model cap with `δ < cap`.
`Qbase` supplies the exact `RetainedBaseProductChoice` at each base strip;
its stored derivative and center appear in the conclusion. These are the
original upstream inputs of the retained setting. Local S uses the same
`OriginalLocalPacket` and derives the needed decay and regularity from that
packet. It introduces no additional small-weight or class-index calibration
premise.

## The mathematical steps

### Class fibres are genuinely open

`ClassOpen.exists_close_native_full_class_eq` constructs a fixed-end labelled
homotopy between sufficiently close original compactified strip maps using
neighborhood retracts for the actual two embedded boundary branes. The full
input and output chord paths remain fixed along the homotopy. The signed
square-class theorem gives equality of the original integral classes.

`ClassOpen.unaryQuotient_moduliClass_eq_stripClass` reads the original native
moduli class on each original nonstationary representative. Then
`isOpen_nativeQuotient_class_fibre` descends the close-map argument through
the actual quotient map `stripPoint` with its existing quotient topology.
`StageClass.isOpen_stage_native_class_subspace` applies it to every ordinary
stage, including the empty stage. The local analogue is
`isOpen_retained_trine_native_class_subspace`.

This supplies local constancy in the actual chart. Class openness is proved,
not passed as an unproved additional assumption in the final retained-family
theorems.

### Full index two is equivalent to an interval neighborhood

`LocalDimension.localOpenModel_real_iff_finrank_eq_one` proves the topological
dimension test. The reverse implication uses invariance of dimension on a
common nonempty open neighborhood, so an arbitrary interval neighborhood
forces the actual model dimension to be one. The forward implication uses an
actual finite-dimensional linear homeomorphism with the real line.

`OpenChart.localOpenModel_of_actual_chart_composite` restricts the composite
of the genuine quotient chart and regular-zero chart to the original open
class fibre. `ChartIndex.localIntervalAt_zero_iff_full_index_two` obtains the
regular zero coordinates from the realized sliced chart. Surjectivity makes
the sliced Fredholm index equal to the finite kernel dimension, while the
actual phase slice lowers the full index by one. Consequently local interval
dimension is equivalent to full index two. This establishes both directions,
not just an index-based upper bound or a nonisolation argument.

### Proper stages retain the literal selected derivative

`proper_stage_localInterval_iff_selected_full_index_two` obtains the native
quotient chart from `selectedMember_nativeQuotientCharts` on the same
`selectedSection G φ P hw hs u`. Its center is the original physical strip,
and `HasFDerivAt.fderiv` identifies the chart derivative with that literal
selected linearization. There is no independent Fredholm witness or index
normalization.

`proper_stage_class_interval_iff_index_two` applies this test to every native
class-fibre point and every available representative. The final
`properStageFullIndexTwoClassHomeomorph` has precisely the original global
class fibre and original native one-dimensional polygon stratum as its
domain and codomain.

### Empty stage retains the shared product derivative

The empty stage is not omitted. `BaseRankUpper` bounds the actual completed
physical kernel by the full index of the supplied retained product chart.
It retains each original local factor, treats stationary factors by the
actual invertible constant model, and retains the actual moving factors'
indices. `BaseForwardPhysicalCore` supplies the dense-core physical derivative
comparison. `BaseRank.baseExterior_full_index_eq_retained_product` proves
the opposite comparison through an injective kernel map and combines the
two inequalities. The conclusion is equality with
`(fderiv ℝ Q.chart.sectionMap Q.center).index` for the supplied Q.

`base_stage_localInterval_iff_retained_full_index_two` constructs a realized
native quotient slice at the original strip, derives onto-ness from the
original packet and base cap, and uses that established rank equality to
read the original retained product index. It does not assume index two,
nonisolation, or surjectivity of an unrelated replacement operator.
`baseStageFullIndexTwoClassHomeomorph` then gives both directions on the
original class fibre and both original subspace topologies.

### Local S retains the certified native operator and original weight

`retained_trine_realizedChart_of_actualIndex` starts from the actual original
spatial Fredholm section at the supplied `δ` and a certified transport of
the same physical strip. It retains the full end paths and boundary planes.
The original packet supplies the needed regularity and end decay; the
construction needs no smaller retained weight.

`retained_trine_localInterval_iff_actualIndex_two` proves the two-way
dimension test for that certified actual index. The subsequent
`retained_trine_representative_localInterval_iff_index_two` derives existence
of an actual certified transport and index from the packet. Its existential
`RetainedTrineActualFullIndexTwo` is not an arbitrary index assignment:
the preceding equivalence works for every supplied certified spatial
index at the same weight. The final local-S theorem is
`retainedTrineFullIndexTwoClassHomeomorph`.

### The topological map is the original quotient identification

`StratumTransport.classwiseLocalIntervalHomeomorph` restricts the given
homeomorphism first to the actual class fibre and then to the corresponding
interval/index predicate. It uses `Homeomorph.subtype` with the original
subtype topologies. The proper, base, and local-S homeomorphisms are obtained
from exactly the accepted `Stage.quotientHomeomorph` or
`Trine.quotientHomeomorph`. No topology is replaced or declared by fiat.
The existing local-S theorem
`retainedTrineFullIndexTwoClassHomeomorph_apply_original` records the literal
underlying map. Equivalent explicit proper/base readbacks would improve the
consumer interface, but the existing definitions already have those
underlying maps.

## Theorem-to-contract map

| Original obligation | Existing implementation |
| --- | --- |
| Original integral class, locally constant in native topology | `exists_close_native_full_class_eq`, `unaryQuotient_moduliClass_eq_stripClass`, `isOpen_nativeQuotient_class_fibre` |
| Actual interval neighborhood iff full derivative index two | `localIntervalAt_zero_iff_full_index_two` |
| Proper stages on the original selected section | `proper_stage_localInterval_iff_selected_full_index_two`, `properStageFullIndexTwoClassHomeomorph` |
| Empty stage on the retained shared product | `baseExterior_full_index_eq_retained_product`, `base_stage_localInterval_iff_retained_full_index_two`, `baseStageFullIndexTwoClassHomeomorph` |
| Same local-S datum and certified actual native index at δ | `retained_trine_localInterval_iff_actualIndex_two`, `retainedTrineFullIndexTwoClassHomeomorph` |
| One retained family, original classes and subspace topologies | `retainedOrdinaryInteriorHomeomorphisms`, `retainedSelectedInteriorHomeomorphisms` |

## Manuscript correspondence

The manuscript's ordinary Floer discussion in §3 describes rigid strips as
nonstationary full-index-one strips modulo longitudinal translation, and
uses the one-dimensional moduli of full-index-two strips for the boundary
identity. Its isolated-orbit criterion, labelled
`lem:isolated-forward-slice`, explicitly uses surjectivity of the phase-sliced
derivative and the index drop by one. The reviewed construction proves the
corresponding interval-neighborhood case and its converse in the actual
native topology.

This is a faithful formal expansion of that dimension/quotient step. It does
not claim the compactification, full boundary classification, coherent collar
coverage, weighted boundary identity, or the conjecture. No change to the
manuscript is needed for this action.

## Prerequisites and publication constraints

At the pinned baseline, six original prerequisites are Formalized:

1. `ordinary-low-dimensional-compactification--native-geometry`;
2. `mixed-regularity--native-quotient-coverage`;
3. `mixed-regularity--base-native-quotient-coverage`;
4. `varying-vertex-data--native-quotient-coverage`;
5. `local-index-gluing--proper-stage`;
6. `local-index-gluing--base-stage`.

The seventh,
`ordinary-low-dimensional-compactification--trine-compactness-selection`,
is Open and owned separately. The reviewed theorem works on the supplied
original packet; it does not prove that outstanding common initial
compactness selection. All seven original arrows, the original action
statement and assumptions, and every peer record must be preserved.
Acceptance of this supplied-packet implication must not be reported as an
unconditional completion of the separate selection construction.

An ordinary status/evidence update must preserve the frozen node positions,
layout files, and blueprint header, and rebuild the actual
`blueprint/index.html` using the ordinary builder. This review does not
authorize relayout or neighboring status changes.

## Executable acceptance still required

The source inventory consists of 17 pre-existing implementation origins. The
full axiom audit must enumerate all actual-origin declarations, including
private/generated declarations and the named local instances
`bo4BridgeFour`, `baseLocalFullnessExponent`, and
`baseLocalFullnessManifold`. It must check every required public head with
its complete type and actual origin. Fresh compiler checks must treat
warnings as errors and retain the exact source/import/output/log hashes.
Existing `#guard_msgs` axioms at file bottoms do not replace that exhaustive
audit.

The new consumer and audit are outside the 17-origin baseline. The consumer
is separately reviewed below. Final acceptance must refer to every exact
checked source and the actual final evidence. A cache hit or source review
alone is insufficient to promote the action.

## Independent review of the new literal consumer

Reviewed source: `JainFirst/Unconditional/NativeInteriorCharts/ConsumerD032.lean`,
SHA256 `a2201fb2b4fffe6a20e040026a83530f03a901cdc2c01a1f7ff9706eea3cd226`.
This consumer was authored by the root agent, independently of this reviewer.
It adds six public theorem heads and no new structures, selectors, topologies,
class definitions, derivative definitions, or mathematical hypotheses.

`stripPoint_mem_stage_native_class_subspace` identifies membership in the
original stage class fibre with
`mixedStagePairClassMap G s u.val.polygonClass = B`. The inclusion into the
global stage labels is explicit and correct. The proof uses the accepted
unary class readback and the accepted stage class transport for the exact
same strip representative. It applies to all stages, including the empty
stage, without selecting a new datum or changing the physical map.

The four proper/base readback lemmas expose both directions of the existing
homeomorphisms. The forward map is literally the inverse of the original
polygon-to-strip unary identification; the inverse map is literally that
identification itself. The two original subtype restrictions are forgotten
only in stating the underlying-map equalities. Their source and target
retain the original class and index predicates and their actual subspace
topologies. The proper-stage lemmas retain `hw`, `hs`, and `hRegular`. The
base-stage lemmas retain the caller's `productChoice`, original packet,
base cap and original weight. None of these inputs is reconstructed.

`retainedTrineFullIndexTwoClassHomeomorph_symm_apply_original` adds the
inverse local-S readback, complementing the existing forward theorem. It
keeps `F`, `aL`, the complete ordered chord paths, original labelled class,
and the same original packet.

All five map equalities are definitional (`rfl`) because the inherited
homeomorphisms already restrict the correct original map. The added class
membership theorem exposes the nontrivial pre-existing class transport in
a direct consumer statement. The consumer therefore improves the explicit
readback contract without weakening the original geometric statement or
replacing its proof by a tautological new definition.

**Consumer source-level verdict: accepted for mathematical scope and paper
correspondence.** No source-level correction is requested. Its exact source
must be the eighteenth implementation origin in the exhaustive audit and
must pass fresh strict compilation with the inherited seventeen origins.
This verdict does not assert that compilation or final evidence review has
already succeeded.

## Independent audit-source and base-bridge checks

The reviewer also read `AuditD032.lean` at SHA256
`b3a8bd7c57d7874b874b49755152d40586a05e640ce5fc8738c01ea27a9a7733`
and `audit-inventory-d032.json` at SHA256
`450498fc7f8af9d88f15ae5a2035876d7c0d40de0263a55599225cf67bb8c782`.
The 18 implementation-file hashes match the actual reviewed files. The
inventory has 48 distinct required public heads: 28 theorems, 18 definitions,
one inductive declaration and its constructor. All six consumer theorems
are explicitly included as the eighteenth origin. Eighteen public defining
bodies are required, including the three strata, class predicates,
homeomorphisms, combined retained application, and named local instances.

The audit checks actual module ownership, public export visibility,
declaration kind, and closed elaborated types. It separately enumerates all
actual-origin declarations from the full imported environment, including
private/generated declarations, and rejects any recursively used axiom
outside `propext`, `Classical.choice`, and `Quot.sound`. It records complete
public type and selected definition-body renderings and rejects finite-budget
ellipsis. The source and inventory are suitable for the intended exhaustive
audit. These are checks of audit source and static inventory consistency;
the actual compiled audit transcript is still required.

A closer examination of the empty-stage dependency bridge found no hidden
isolation or rank-one assumption. Although `BaseRankUpper` imports the older
single-moving-factor rank module, it uses
`exists_originalBaseKernelInjection_to_activeFactors`, which allows all
nonstationary vertex factors, including several or none. It sums their
original retained indices. The old `baseExterior_ker_finrank_le_one` theorem
and its isolation hypothesis are not used in that all-index conclusion.
The auxiliary zero-weight stationary model only proves that a stationary
factor's weighted value readout vanishes; it does not change the weight of
the physical operator or the moving factors.

The general dense-core transfer used here is supported by a proved norm
bound for the joint derivative/value map: Fredholmness and onto-ness give a
bounded right inverse, finite-dimensionality controls the kernel through
the injective value readout, and consequently the joint map has closed
range. Core transport extends into that closed range and then yields the
required injective kernel maps. No unproved Sobolev equivalence, uniform
first-derivative frame bound, or operator conjugacy is assumed at this step.

## Status recommendation after executable acceptance

While the original `trine-compactness-selection` prerequisite remains Open,
the honest publication status for this original action is **Conditional**,
with that sole unfinished selected-packet prerequisite identified by an
explicit `conditionalOn` entry. All seven original dependency arrows remain.

This follows the repository's stated status contract in `blueprint/README.md`
and the executable `validate_action_inputs` guard in `blueprint/build.py`:
a Formalized action may not have an unfinished direct prerequisite.
The current graph at the reviewed baseline has no Formalized exceptions.
The accepted continuation smooth-recovery action is an analogous universal
supplied-data proof whose selected-family application is Conditional on the
family producer. The accepted collared-Maslov and equal-end-area-degree
actions likewise preserve an unfinished selected-family application through
an explicit conditional premise.

For this action the conditional premise should describe the sole common
initial selection of P, F, aL, the original positive δ and the retained base
product choices, satisfying the original local compactness caps while
retaining the original packet's conclusions. The reviewed interior-stratum
theorem applies to that same output. It does not need a further local
compactness cap, shrink a weight, or run the selector again. Thus Conditional
records the outstanding selected-packet application in the unchanged proof
graph; it is not a new unproved analytic assumption in the universal theorem.

If the separately owned selection action is accepted before publication,
its current status and exact output contract should be read again. Once all
seven original prerequisites are Formalized and the full executable evidence
for this action is independently accepted, this status obstacle disappears.
No action statement, hypothesis, or dependency should be edited to bypass
the status guard.


## Actual compiler-kind correction and independent source approval

The earlier static inventory's 28-theorem/18-definition census was provisional
and incorrectly classified three source declarations written as `local instance`
as kernel definitions. Authenticated scoped run `48353446060` stopped at
`baseLocalFullnessManifold` because Lean stores proposition-valued instances as
theorem constants. That failed incremental run never entered the dedicated fresh
phase and supplies zero fresh owned-root receipts. The complete failure evidence
and independent review are preserved in `scoped-failure-48353446060-1/`.

The corrected audit has SHA256
`38b7b4db406f3338ebd52d1f125eeb5c645f7f5f427445cc71aa8c0a73d6aa2e`;
its inventory has SHA256
`84ceff583cf0289be1aeab2c8f48f43c994c3cc55107fba0ecc3d0418f62c243`.
The correct required kernel-kind census is **31 theorems, 15 definitions, one
inductive declaration and one constructor**. The unchanged 18-body contract
list consists of 15 definition bodies and the three explicit proof bodies of
`baseLocalFullnessManifold`, `baseLocalFullnessExponent`, and `bo4BridgeFour`.
Their source syntax remains `local instance`. The pinned Lean elaborator source
`Lean/Elab/PreDefinition/Basic.lean`, SHA256
`44501571eeb51e3104469864f568f7fad02f66a5fea9e1ae94b9500fc249cb74`,
explicitly selects `mkThmDecl` for an instance whose type is a proposition.

The independent reviewer compared the correction directly against the failed
artifact. All 48 names and owners, all 18 origins, all 18 body members and their
orders are preserved. The audit restricts theorem-body access to exactly those
three names and still requires definition bodies for every other member. Type
and body closure, complete rendering and truncation checks remain. The recursive
actual-origin/private/generated Std3 scan is byte-identical. All 18 mathematical
implementation files are byte-identical. No hypothesis, selected witness,
quotient map, class label, prerequisite or paper statement changes.

**Independent source verdict: the narrow audit correction is approved for fresh
execution.** This supersedes the earlier provisional kernel-kind census, not
the original mathematical contract. A successful corrected executable audit
and the full fresh evidence are still required before action acceptance.
