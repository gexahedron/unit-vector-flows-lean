# Actual marked-disc pregluing on the original paper carriers

**Status: the full-carrier source is published for independent review and strict compilation.**
The `face-pregluing` action remains **Open** until the combined five-root run,
executed exhaustive audit and complete contract review are accepted. No
downstream analytic action is closed by this report.

The generic construction has already passed exact-source strict verification
and independent artifact review; it was merged by [PR #46](https://github.com/gexahedron/unit-vector-flows-lean/pull/46)
at `5bbd270d15f4296aaee5da176d3b9e7206e350a2`.
Its accepted mathematical source is
`cf710d3af9bc60c29540c1d7a9389e6eb9c5884b`.
See [generic acceptance](native-disc-face-preglue-accepted.json).

## Five roots and four original input carriers

| Source | Original input and construction | Required public heads |
| --- | --- | ---: |
| [NativeDiscFacePreglueOrdinary.lean](../../JainFirst/Native/NativeDiscFacePreglueOrdinary.lean) | Complete original vertex/stage fibres of the same ordinary family, at every stage including the empty stage | 9: 3 definitions, 6 theorems |
| [NativeDiscFacePreglueTrine.lean](../../JainFirst/Native/NativeDiscFacePreglueTrine.lean) | Literal retained disc, mark, node and principal strip of an actual conserved trine critical configuration | 19: 2 definitions, 17 theorems |
| [NativeDiscFacePreglueFaces.lean](../../JainFirst/Native/NativeDiscFacePreglueFaces.lean) | Complete native stationary-bubble face sum with both original ordered ends | 22: 5 definitions, 17 theorems |
| [NativeDiscFacePreglueTrineFibre.lean](../../JainFirst/Native/NativeDiscFacePreglueTrineFibre.lean) | Complete endpoint fibres of the same selected trine datum, without a critical-configuration premise | 12: 2 definitions, 10 theorems |
| [NativeDiscFacePregluePaperAudit.lean](../../JainFirst/Native/NativeDiscFacePregluePaperAudit.lean) | Exhaustive actual-origin and recursive axiom audit of all four adapters | 4 origins, 62 required public heads |

The 62-head inventory contains twelve definitions and 50 theorems. This is a
source inventory, not an executed compiler result. The accompanying
[JSON record](native-disc-face-preglue-paper.json) gives every required name,
kind and exact source SHA-256.

## Full original ordinary-stage fibres

The input is the existing `OrdinaryStageFamily G φ axes F aL`, an unrestricted
stage `s : Finset E`, an original `mixedStageChord G (P.data s) s`, a physical
side and an element of its complete Maslov-two evaluation fibre. Both
`ordinaryFaceFibre_lower` and `ordinaryFaceFibre_upper` identify this fibre
literally with the existing vertex or stage endpoint fibre. The original
determinant Maslov character acts on the entire relative disc class. The
protected empty stage is included.

The existing `OrdinaryNativePotentials.boundaryStructure_eq_round` identifies
the round product structure with the boundary-frozen structure of this same
`P.data s`. Nondegeneracy follows from the actual product symplectic form.
The generic representative is fixed once for the supplied quotient fibre,
before the node and scale. The original datum supplies the physical flow.

At every positive scale the resulting native-square map is continuous; its
physical strip restriction is the explicit insertion and is smooth on the
closed strip. Both compactified end edges carry the whole original chord.
The lower and upper edges lie on the original branes, including corners.
The inserted representative keeps its full original class and Maslov value
two. No equality with a separately selected representative is asserted.

## The complete native stationary-bubble carrier

The input is the existing
`Floer.V2.StationaryBubbleAt D J μ X Y input output`. It contains the full
sum of the lower and upper original Maslov-two endpoint fibres, together
with the original equality `input = output`. No face-classification theorem,
smaller subclass, preglued map or analytic certificate is an input.

`stationaryBubbleData` and `stationaryBubbleOfData` are identity/construction
bridges for that exact carrier and its literal subtype data. Private `rfl`
proofs establish both round-trip identities. Their definition bodies remain
non-exposed because the original carrier is non-exposed in its owner module.
`stationaryBubbleSide` and `stationaryBubbleDisc` inspect this same original
summand and its previously fixed representative. The two side lemmas prove
the lower and upper Boolean labels. The disc and mark equalities use only
the canonical transport along those label equalities; their values and the
quotient identity retain the same original fibre element.
`stationaryBubblePreglue` uses `D.pairData X Y`; its two summand formulas are
definitionally the generic fibre construction.

The map has the original output chord on the negative end and the original
input chord on the positive end, using precisely the equality already
stored in the input. Both original branes, physical smoothness and finite
strip readback follow for that same map. Outside the fixed insertion region
it is exactly the original chord strip. The original inverse pair flow
reads back the same marked disc, and the rescaled core is exactly that
disc evaluated on the standard Cayley coordinate.

## All selected trine endpoint fibres

`TrineFaceFibre F a x upper` is the complete original Maslov-two endpoint
fibre for any chord of the same selected `F.data a`, on either physical
side. It uses `trineNativeBoundaryMaslov` on the full relative class.
The lower and upper identifications are literal equalities.

`trineHeightBoundaryFreeze_eq_round (F.data a) (F.roundBoundary a) upper`
identifies those complete round fibres with the actual boundary-frozen
fibres of the same datum. No critical sequence or conserved critical
configuration is needed. Nondegeneracy is derived from the actual trine
product symplectic form.

A single representative is fixed before the node and scale. The resulting
map uses the original Hamiltonian flow and preserves physical smoothness,
both full chord ends, both branes and the original inserted class. Its
exterior is exactly the original chord strip; its inverse-flow readback and
rescaled core recover the same fixed marked representative.

## The retained trine critical configuration is used directly

When the original input is a
`TrineHeightCriticalDiscConfiguration u`, the direct adapter retains
`C.disc.val`, mark `1`, side `C.upper`, node `C.profile.point.re` and
`C.profile.principalStrip`. There is no new quotient representative.
The attachment comes from the original marked-node equality; the original
integral class and native Maslov value two are preserved.

Stationarity of that same retained principal strip proves `output = input`.
The resulting map has both original ordered ends. For a physical point
`p` with `1 / 4 ≤ |p.1 - C.profile.point.re|`, its strip map is exactly
the retained principal strip. The original inverse flow recovers the
same disc everywhere on the closed strip. On the valid rescaled core,
with `z.im ≥ 0` and `‖ε * z‖ ≤ 1 / 8`, it recovers exactly
`C.disc.val (standardCayley z)`. The upper insertion coordinate preserves
the holomorphic upper-half-plane orientation.

All disc-class statements concern the inserted original disc. The
relative polygon class of the smoothed square is a separate surgery
calculation.

## Strict verification and independent review

The expanded audit directly publicly imports and directly imports all
declarations from each of the four implementation modules. The explicit
table checks 62 required heads for their actual owner, public visibility
and `ConstantInfo` kind, including both fibre abbreviations as definitions.
An independent inventory covers every declaration originating in these
modules, including private and generated declarations, and recursively
permits only `propext`, `Classical.choice` and `Quot.sound`.

Per-declaration records, four origin summaries and the aggregate summary
must be bound to an accepted strict compiler run and its exact source,
import closure, output artifacts and audit-log hashes. Source review alone
does not provide that acceptance.

The ordinary and retained-trine sources have independent full-contract
reviews. The two added full-carrier adapters have independent root and
sibling reviews. The prior 58-head combined audit passed independent review; the 62-head
inventory adds only the two exact carrier bridges and their two side lemmas.
This repair and its expanded audit await independent source review and a
fresh strict run. The isolated verification helper under `04dd-disc-paper` must
pin the combined immutable source and freshly compile all five roots.
It preserves the authenticated checkpoint's compiler/source/import/output
and recursive replay guards. The earlier three-root run at
`7e422bf6bc05703b8f57d2dc6367355d00a7695f`
([run 47715807500](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47715807500))
failed at the ordinary adapter before either remaining root was reached.
It found ambiguous `Pairwise`/`closedStrip` names and elaboration of an
additive Maslov homomorphism as a function with a dependent domain. The
repair qualifies the original namespaces and explicitly applies that same
original homomorphism. It changes no mathematical statement, input or
required declaration head. Thirty-four prerequisite modules passed and
were exported separately; no paper root was accepted by this attempt.
A new combined five-root run is required.

Source review also simplified the Boolean case split in
`trineNode_sideCoordinate` after the retained boundary-point rewrite.
It removes an unnecessary branch equality from the `simp` arguments and
changes no statement or required public head. This is preventive source
cleanup: the initial run never reached Trine, so no Trine compiler
diagnostic or acceptance is claimed.

The next five-root attempt at
`b3ce68823a326df31d95b6f30b58683eebecc198`
([run 47718972594](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47718972594))
completed the repaired Ordinary strict compilation and then stopped at
Faces. The observed Faces errors concern projection and constructor
elaboration for the non-exposed original `StationaryBubbleAt` definition.
The owner was already imported with `import all`; public declaration
headers still cannot unfold that owner's non-exposed body.

The consumer-only repair uses the two exact data bridges described above,
with two private inverse proofs and two public side lemmas. It preserves
the original face input, all geometric conclusions and all previous public
heads. Only the dependent label equalities gain explicit canonical
transport. The shared owner and the dependency replay policy are unchanged.
No unsafe reducibility option or compiler-warning suppression is used.
The observed Ordinary completion is not acceptance of the combined paper
artifact; Faces and the remaining roots require a new exact-source run.
The action and executed-audit acceptance remain pending.

## Raw construction and downstream obligations

The raw action asks for actual pregluings at the required marked minimal-disc
boundary configurations. The full native carrier, every original ordinary
stage and all selected trine endpoint fibres are now covered in the source;
the direct retained-disc adapter also preserves an already selected
critical configuration. Its acceptance is pending strict compilation,
the executed audit and complete blueprint contract/prerequisite review.

Weighted-section and native-gauge membership, quantitative weighted
residual estimates, smoothing class and energy, nonlinear correction,
coherence needed by corrected families, collars, exhaustion and
full-building convergence remain separate mathematical obligations.
Their statuses are unchanged. They should not be mistaken for additional
premises already supplied by these raw trial maps.
