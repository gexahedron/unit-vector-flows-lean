# Actual marked-disc pregluing on the original paper carriers

**Status: exact-source strict compilation and independent evidence inspection accepted.**

The accepted mathematical source is `a1605d5dd391ea0340fd0f830a7bee8591174c8c`.
The five-root strict run [47730155917](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47730155917), job
`146337430547`, used reviewed helper `e16e4fad4414f3f4d5658ab8aa65749ffc03fa1c`.
Independent success-artifact inspection
[47733749284](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47733749284), job `146348855032`,
checked artifact `16022850984` with SHA-256
`b77d3b03ffbcef23cd61a9c5b4e1c61da4b242f9f2d5f785ad36aa8e66425085` and accepted the source, compiler,
receipt/output and executed audit bindings.

The executed paper audit covers **103 actual originating declarations**, including
15 private declarations, across four implementation modules. Its required table
contains **62 public heads: twelve definitions and 50 theorems**. Every originating
private/generated declaration was checked recursively; only `propext`,
`Classical.choice` and `Quot.sound` occur. The authoritative
[accepted evidence](native-disc-face-preglue-paper-accepted.json) retains the exact
identity, five root receipts, four origin records and successful inspection result.
The [paper record](native-disc-face-preglue-paper.json) retains the mathematical
bindings and historical attempts.

**Blueprint disposition:** The full original-carrier `face-pregluing` contract is established. Blueprint status promotion is recorded separately after this documentation and unchanged proof-source integration.
This record accepts only the raw geometric construction described below.
Downstream analytic actions remain separate.

The generic construction was accepted and merged by
[PR #46](https://github.com/gexahedron/unit-vector-flows-lean/pull/46)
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

The executed 62-head inventory contains twelve definitions and 50 theorems.
The accompanying [JSON record](native-disc-face-preglue-paper.json) binds
every required name, kind and exact source SHA-256 to the accepted run.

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

The audit directly publicly imports and directly imports all declarations
from each of the four implementation modules. Its explicit table checks
all 62 required heads for actual owner, public visibility and
`ConstantInfo` kind, including both fibre abbreviations as definitions.
The actual-origin scan includes every private and generated declaration
and recursively permits only `propext`, `Classical.choice` and `Quot.sound`.

The independent inspector authenticated all 7,372 manifest files and bound
the per-declaration records, four origin summaries and aggregate summary
to the same exact source, import closure, compiler/configuration, 30 output
parts and audit-log hashes. It checked 2,808 project receipt input bindings
and ten recursively reconstructed source certificates. All five owned roots
were freshly compiled with `-DwarningAsError=true`; the four implementation
logs are empty. The audit-log SHA-256 is
`2d25eb791cd953585376180c7d7df06ebfca46b92dfd1402ebb8c2bfba6cd261`.

The inspected closure contains 11,100 modules, including 8,292 inherited
external modules. The inspector does not independently recompile inherited
project or official external foundations. Current-source, input/receipt and
changed-descendant replay guards bind the accepted result; these boundaries
are retained explicitly in the authoritative evidence record.

All four geometric adapters and the final 62-head audit received independent
source/full-contract review. The Faces consumer repair retains the original
non-exposed carrier through exact identity/construction bridges and canonical
Boolean-index transport. Its public equalities use ordinary propositional
proofs. The original owner, all old public heads and mathematical premises
remain unchanged. No unsafe reducibility override or warning suppression
was introduced.

## Historical attempts and resource recovery

The failures below are historical. They are not the current acceptance
disposition. Only the final run and its independently inspected evidence
support the acceptance recorded at the top of this report.

| Run | Immutable source | Observed outcome and response |
| --- | --- | --- |
| [47715807500](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47715807500) | `7e422bf6` | Ordinary stopped on namespace ambiguity and dependent Maslov-function elaboration; 34 prerequisites compiled, no paper root did. The repair qualified the original namespaces and explicitly applied the same homomorphisms. |
| [47718972594](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47718972594) | `b3ce6882` | Ordinary compiled strictly; Faces stopped at the original carrier's module-transparency boundary. Exact consumer data bridges and canonical side-label transport repaired that boundary without changing the original owner. |
| [47721409636](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47721409636) | `9f3a2563` | Ordinary compiled strictly; Faces stopped at six exported definitional-equality registrations. The same six statements received ordinary propositional proof bodies. |
| [47722802733](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47722802733) | `a1605d5d` | 661 fresh modules compiled, including strict Ordinary, Faces and TrineFibre. An inherited prerequisite hit the sole source-bound kernel memory limit; Trine and PaperAudit were not reached. No mathematical source change followed this resource diagnostic. |
| [47730155917](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47730155917) | `a1605d5dd391ea0340fd0f830a7bee8591174c8c` | All five roots compiled freshly with strict warnings; 38 modules compiled in total and all 23 bounded inherited-memory retries succeeded. The complete four-origin audit passed; independently inspected evidence supplies the current acceptance. |

The retained-Trine Boolean proof cleanup was reviewed before its first
compilation; it did not respond to an observed Trine error. It changed
neither the statement nor the required declaration inventory.

Before the final resumed run, inspector
[47729803115](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47729803115),
job `146336321379`, authenticated checkpoint artifact `16020835389`:
26,497 inventoried files, 3,234 successful receipts and 19,404 output parts.
The failed `RoundGraphRelativeRealizedStripChart` module was excluded.
That inspection reported transfer integrity only, with mathematical
acceptance explicitly false.

The resumed helper admitted the exact kernel memory diagnostic only for
the named inherited source. All owned-target exclusions, source/import
snapshots, log hashes, compiler recipes, one-retry limits and strict
success requirements were retained. Every restored module remained subject
to current-source, actual-import, compiler/configuration, six-output and
changed-descendant replay guards. These resource and transport checks did
not replace the final strict result or its independent success inspection.

## Raw construction and downstream obligations

The raw action asks for actual pregluings at the required marked minimal-disc
boundary configurations. The construction covers the full native carrier,
every original ordinary stage and all selected trine endpoint fibres.
The direct retained-disc adapter also preserves an already selected critical
configuration. The blueprint disposition above records the separate complete
contract/prerequisite review for this raw construction.

Weighted-section and native-gauge membership, quantitative weighted
residual estimates, smoothing class and energy, nonlinear correction,
coherence needed by corrected families, collars, exhaustion and
full-building convergence remain separate mathematical obligations.
Their statuses are unchanged. These raw trial maps do not supply those
additional conclusions.
