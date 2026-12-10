# Composition preglue: independent original-contract review

## Scope and status

Reviewer: the session's `paper_audit` subagent, independently of the authors
of the generic splice and native moving-boundary adapter.

Original action: `continuation-homotopies--composition-preglue`, inspected
at main `9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec`. The entire target node
and all four prerequisite node objects were independently fetched again
at main `21ca3137619885117cfc1190e93abbbeec0471dd` and compared after JSON
parsing: every field is unchanged. The target remains Open. The parameter-data,
continuation-regularity, and end-jets prerequisite nodes are Proved; the
complete finite-counts prerequisite remains Open.

This review binds the five exact immutable Git blobs below. It deliberately
does not name a containing commit, because the next integrated checkpoint
will include the review itself. All five source contents were independently
retrieved and reviewed. This is **source-level mathematical acceptance only**.
Four implementation modules now have successful qualified local diagnostics;
the separate exhaustive Audit diagnostic terminated before producing any
audit transcript. Current standard-controller recipe admission, hosted fresh
checks, complete actual types and bodies, and recursive axiom acceptance
remain required before the action is promoted.

## Immutable source review

| Module | Git blob SHA | Source-level finding |
| --- | --- | --- |
| `Generic.lean` | `0f39ec88113450d4bb8c850d68e0d62434c2cf8d` | Accepted for the generic physical-map contract. |
| `Tracks.lean` | `e458459303718dd7d1df54b309fe720cdb4c3e75` | Accepted: all seven original track identities are proved. |
| `Selected.lean` | `8b18948e08a3173d43994f243bafca73e9c96500` | Accepted: actual selected native pair construction and all-stage moving adapter. |
| `Main.lean` | `3d65019b2f7aced3c7d1bbf2e0f983d4b86bd1e1` | Accepted: complete finite-carrier uniform threshold, autonomous middle, and same-map relative residual. |
| `Audit.lean` | `76c49c2d79b84642b062d91344f6bba11ace2f81` | Accepted as source for the required exhaustive audit; no completed executed-audit acceptance yet. |

Generic, Tracks, and Audit are byte-identical to their reviewed versions at
`bff3517ae0c4da4be6740e51a354bf424f948c67`. Generic is also unchanged from
`73f874885a10954436585eee52cbc5dc3c902550`; Tracks differs from that older
version solely by five `omit [Fintype V] in` lines. Removing the unused
vertex-finiteness binder strengthens those track statements without changing
their formulas. Exact comparisons verified these assertions.

The reviewer did not author the four implementation modules. The reviewer
suggested the elementary endpoint simplification used to apply the existing
chord-finiteness theorems; this introduces no new analytic theorem.

### Workspace interruption and preservation

The first review and initial Generic/Tracks sources were recovered from
successful tool-patch history after a workspace interruption. Their immutable
GitHub blobs were subsequently fetched and reviewed directly. This report
applies to the displayed immutable bytes and does not infer equality with
any inaccessible filesystem copy or infer a compiler result from an
interrupted session. Later completed diagnostic results are identified
separately below.

## Original mathematical requirement

For the same selected moving comparison members, a composition pair consists
of two actual continuation solutions with one common complete chord. Their
positions are fixed by the two windows of the retained homotopy. The preglue
must be a continuous compactified-square map, smooth on the physical closed
strip, preserve both complete outer chord paths and both boundary conditions,
and equal the original component maps at the prescribed shifts on the entire
left and right windows. One sufficiently large threshold must work for the
complete finite composition carrier, before a pair is chosen.

In the repository's orientation, `ContinuationStrip K input output` has
`output` at negative infinity and `input` at positive infinity. Consequently
the left component has endpoints `z, x`, the right component has endpoints
`y, z`, and the composed outer endpoints are `y, x`. This convention must not
be reversed by interpreting the constructor argument order as geometric
left-to-right order.

## Elaboration repair scope

Earlier checkpoints failed strict compilation before acceptance. The initial
repairs disambiguated notation and projections: the fixed upper support is
qualified, endpoint paths use `Subtype.val`, and same-file Pairs/Cq/Uq/AllPairs
notation applications were expanded to their identical intended ordinary
applications. These edits did not change the mathematical carrier or target.

A subsequent minimal reproducer, with no project imports, isolated captured
section variables inside local notation used by a later `variable` command.
With `variable (n : Nat)`, notation `Amb := Fin n`, and
`variable (input : Amb)`, Lean 4.36 recovered `Fin sorry` and the strict
declaration-sorry check failed. Replacing only the last type by literal
`Fin n` compiled cleanly. The reviewer independently checked the complete
source/log packet and recomputed its four source/log hashes. The packet is
Git blob `de968234677e36f19f2e5493be9c8447b074e740`; it is a diagnosis,
not project-proof acceptance.

The final Selected repair expands dependent notation only in the section
variable types for Kleft/Kright and x/y. The final Main repair does the same
for Kleft/Kright and both dependent index functions. Every expanded term
retains the original `retainedData hQ W p s b`, buffered window, original
forward/opposite moving tracks, fixed upper brane, and z-to-x/y-to-z native
continuation paths. No mathematical premise, original object, or requested
conclusion is removed or replaced.

The last Main repair parenthesizes six `WB` field projections, replaces
five Prop-valued `letI` declarations by `let` as required by the existing
style check, and spells the false-direction endpoint identity by unfolding
the original moving profile and rewriting the original endpoint clock.
Exact byte comparisons show that these are the only changes from the
previously reviewed Main blob. All theorem statements, hypotheses,
definition carriers, and options are unchanged.

Because the earlier sources did not elaborate cleanly, this review does not
claim equality of two previously accepted compiled types. The successful
four implementation diagnostics resolve the observed elaboration failures;
complete actual-type and recursive-axiom acceptance still requires the
exhaustive Audit and standard hosted validation.

## Generic source findings

The source defines the physical map by the existing chart preglue applied
to the two original maps moved back by the Hamiltonian chord flow, then
flows it forward at the same time. Its common chart is fixed at the common
chord before the neck varies. The retained complete chord-flow coordinate
record avoids any assumption that a single ordinary chart contains the
entire time-dependent chord.

The left formula is exactly `left(s + tau, t)` for `s <= -1`; the right
formula is exactly `right(s - tau, t)` for `s >= 1`. There is no independent
longitudinal phase, representative selection, or correction map. These
shifts are the prescribed placement of the two components, not an added
translation quotient.

The existence theorem derives the chart-domain and smoothness conditions
from the original full chord faces and component smoothness. It does not
assume those conclusions. The buffered chart region is `[-2,2] x [0,1]`,
which contains both seams of the actual splice `[-1,1] x [0,1]`. The original
chart's two boundary planes establish the lower and upper boundary clauses.

The compactification uses the same translated component maps at its ends.
Its complete outer faces are preserved, including all four corner values.
Smoothness is asserted on the physical closed strip; no smooth structure at
the compactified longitudinal ends is assumed or required by this action.

The total `compositionPreglue` definition has a fallback when its raw formula
is not continuous. The eventual theorem proves `continuous_raw` for every
neck in the admitted ray, so the fallback is never used in the asserted
construction. Above the threshold, the map is literally the displayed raw
formula.

The generic boundary contract consists solely of equalities between the
original component tracks and the original homotopy track. It contains no
assertion about the target preglue. The native adapter must prove these
equalities; merely supplying this record as an additional geometric input
would not finish the original action.

## Native source findings

`Tracks.movingCompositionTracks` proves all seven generic track clauses
from the actual round-trip and comparison clocks. Both directions are
quantified. The shared middle brane is the original left comparison's
positive-end brane and the original reverse comparison's negative-end
brane. Both outer compactified endpoint identities are proved. The
threshold requirement is exactly `2 <= tau`, which also places the fixed
splice inside the autonomous middle region.

`Selected.MatchedPair` stores the complete intermediate Hamiltonian chord
of the literal retained datum and the two native solutions of the original
supplied comparison members. It does not substitute a quotient
representative, fixed-index label, or abstract map for a native solution.

`selectedCoordinates` discharges coordinate existence using the same
`hQ` endpoint nondegeneracy certificate, the original zero-Hamiltonian
identity of `retainedData`, and the published moving collar coordinate
constructor. It chooses the chart once for the same complete chord.
There is no new chart-existence premise. The only proper-stage restriction
is `edge notin s`, so the empty stage is included.

`selectedPreglueAt_of_generic` derives the full actual round-trip lower
boundary, fixed original upper brane, complete outer endpoint chord paths,
and exact original component formulas on both complete transition windows.
The stronger exterior formulas remain available through its `generic`
field. `exists_selectedPreglueAt` proves this for each original native
matched pair for every sufficiently large neck.

The native pointwise theorem is mathematically faithful to its stated scope.
No original fixed-state index is computed or inferred.

## Complete-carrier and uniform-threshold findings

The reviewed Main source defines `FullZeroIndexPairs` as the dependent sum
over every full outer chord `x`, every full outer chord `y`, every full
middle chord `z`, and the product of the complete two native zero-index
fibres. It is not a finite sample. `fullZeroIndexPair` forgets only the two
index-equality proofs and retains the identical chord and component maps.

`middleChords_finite` and `outerChords_finite` derive the two complete
chord finiteness statements from the original retained-data theorems,
using only the exact endpoint profile and fixed upper-brane support
identities. Both directions and the empty proper stage are included.
There is no new chord-finiteness hypothesis.

`fullZeroIndexPairs_finite` assumes only the finiteness of the two complete
zero-index continuation fibres, exactly the original finite-counts input,
and assembles the finite dependent sum and product. `exists_uniformSelectedPreglues`
takes an upper bound of the finite range of pointwise thresholds and then
its maximum with two. Thus one threshold precedes every pair in the
complete carrier and every admitted neck. It even works simultaneously
over all full outer endpoint pairs for the displayed selected problem.

The index functions are universally quantified and are not inspected by
the construction. Consequently the theorem applies to the actual retained
state indices at their original weight without modifying that weight or
claiming an index-identification theorem. The supplied finiteness premises
must be instantiated for those actual indices; they are not proved here.

`selectedSplice_exact_middle` states explicitly that the same
`translatedData Kleft.family Kright.family cLeft cRight tau c` is exactly
the original retained datum A on `[-1,1]` for every relative parameter c
and every `2 <= tau`. Its only proof step restricts the existing exact
middle region `[1-tau,tau]` to the fixed splice interval. Thus the original
autonomous-middle clause is directly audit-visible, with no change of datum,
relative parameter, chart, components, or threshold.

`selectedPreglue_relative_residual` applies the existing literal
`translatedData_residual` identity to the very same preglue. The relative
addition changes only the equation's residual by the existing relative
Hamiltonian direction term. The theorem does not replace the two selected
components or assert that the preglue has zero residual.

### Mathematical source conclusion

The four reviewed source modules provide a faithful implementation candidate
for the entire original composition-preglue action, conditional on its
original complete finite-counts input beyond the unchanged retained-data
and original selected-family hypotheses. No missing target property is hidden as an additional
hypothesis, no component or datum is reselected, and no manuscript
amendment is indicated. This conclusion is **source-level acceptance**.
The blueprint action must not be promoted solely on this report; compiler,
expanded-type, exhaustive-origin/axiom, and executable-evidence acceptance
remain required.

## Native adapter acceptance requirements

1. Retain the identical `retainedData`, selected comparison families,
   parameters, full chord paths, and fixed upper brane. Include every proper
   stage, including the empty stage, and both moving directions.
2. Derive the track identities from `lowerTrack_left`, `lowerTrack_right`,
   `lowerTrack_middle`, and the actual endpoint identities. With a fixed
   splice `[-1,1]`, a common threshold at least two places the splice in
   `[1-tau,tau]` and preserves the entire transition windows
   `[-tau,1-tau]` and `[tau,tau+1]`.
3. Construct the chord coordinates from the published original endpoint
   transversality. Do not assume a replacement chart, changed Hamiltonian
   datum, shrunken weight, or newly selected cylindrical member.
4. Prove a single threshold for the complete index-zero composition carrier.
   A pointwise threshold alone does not establish this clause. Universal
   construction for all matched native pairs is stronger than needed; its
   uniform application may use the complete zero locus of the two original
   retained index functions and the original finite-counts premise.
5. Where complete pair finiteness is assembled from individual fibres, use
   the original retained chord finiteness and the two finite index-zero
   fibres. A finite list chosen without a coverage proof is insufficient.
6. The map is independent of the retained relative parameter. The relative
   Hamiltonian addition belongs to its residual. Do not assert that this
   preglue solves the relative equation, has zero residual, or already
   supplies the later correction/inverse/gluing actions.

The proposed minimal native interface is faithful: a `MatchedPair` stores
the full middle chord and both actual native solutions. Pointwise pregluing
may quantify over every such pair, which is stronger than the index-zero
restriction. A uniform theorem may quantify over arbitrary dependent index
functions and the COMPLETE subtype where both indices equal zero; this
specializes to the original retained state indices without computing or
replacing them. A finite-subtype assumption here is exactly the original
finite-counts prerequisite, not a new analytic premise.

Existing
`CylindricalAlignedMembers.retainedData_outgoing_chords_finite` and
`retainedData_incoming_chords_finite` provide the full intermediate chord
finiteness for both directions. The latter requires only `edge notin s`,
which includes the empty stage. Together with finite left and right
index-zero fibres, they yield the complete pair finiteness by the dependent
sum over middle chords of the product of those two fibres.

## Manuscript correspondence

The construction is the concrete composition splice required by the
breaking-and-gluing argument in the final continuation paragraphs of
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, section 3.1.
The paper retains the two selected parameters and adds vanishing relative
perturbations on their translated supports. Building the preglue from the
original selected solutions is consistent with that choice: the relative
addition is part of the error to be corrected.

No manuscript amendment is justified by the generic construction audited
here. The remaining analytic correction, energy, index, collar, coverage,
and compactification conclusions are separate actions and are not proved by
this preglue.

## Exhaustive Audit source review

The complete Audit source was independently read against the four reviewed
implementation origins. Its explicit inventory contains exactly 34 public
heads with their required owner and declaration kind: 20 theorems, eight
definitions or abbreviations, three structures, and the three corresponding
constructors. This inventory matches the actual source declarations. The
Audit requires all four origins as direct public and import-all imports,
and fails on duplicates, missing owners, missing or non-exported required
heads, changed declaration kinds, or owned-prefix imports absent from the
inventory.

The separate exhaustive scan groups every environment constant by the
compiler's recorded module origin. It therefore includes private and
generated declarations instead of relying on the public namespace list.
Every such declaration must be total and safe, have a closed elaborated
type, and introduce no axiom. Recursive axiom dependencies are restricted
to `propext`, `Classical.choice`, and `Quot.sound`; `sorryAx` and any
other admitted axiom are rejected.

The audit prints readable complete public and actual-origin types together
with raw expression trees and fingerprints. It prints bodies for all eight
explicit contract definitions and every other actual-origin definition,
including generated definitions. It rejects the pretty-printer's finite
budget omission marker. Projection declaration kinds are observed from the
actual compiler environment. Per-origin and global summaries allow the
logs to be cross-checked against the complete inventories.

The recursive axiom API was also checked in exact Lean v4.36.0 primary source, src/Lean/Util/CollectAxioms.lean, blob e789f33849debe5cc1f1d9bc60aa3e54a56df0d9. collectAxioms explicitly switches to the private environment and reads checked kernel declarations; imported declarations use compiler-precomputed transitive dependency summaries. The Audit need not change its ambient exporting flag to preserve private dependencies. This API check does not replace compiler artifact provenance.

No substantive omission was found in the Audit source. This does not certify
that Audit elaborates, executes successfully, or emits the intended actual
contracts. A fresh complete run, examination of its actual public types and
definition bodies, recursive axiom rows, exact source pins, and build exits
remain separate acceptance gates.

## Completed local diagnostics and remaining executable gate

The following exact implementation sources completed the unchanged local
Lean gate with `warningAsError=true`, exit zero, empty compiler logs,
stable recorded inputs, and six output facets each:

| Module | Diagnostic directory under `validation/` | Elapsed seconds |
| --- | --- | --- |
| Generic | `generic-1796895737633105587` | 19.96 |
| Tracks | `tracks-1796896071468698240` | 59.79 |
| Selected | `selected-1796899719374743965` | 36.22 |
| Main | `main-1796899963344756507` | 43.87 |

The reviewer independently read these result records, matched the immutable
source hashes, and rehashed all four empty logs and all 24 output facets.
Every checked digest matched. These are qualified **diagnostics only**:
manual gated execution and borrowed-artifact provenance do not substitute
for the current Lake recipes and standard-controller fresh checks.

The unchanged Audit source diagnostic
`audit-1796900017568700551` terminated with SIGKILL (-9; gate exit 247)
after 108.78 seconds. Inputs remained stable, but it produced no facets and
zero raw log bytes. There is therefore no completed actual-type/body,
origin-inventory, or recursive-axiom transcript to accept. This receipt
does not identify a Lean source error or prove a specific termination cause.
The required executed-audit review is deferred to the standard hosted run.

The original project source closure is unchanged by latest main:
a complete Git subtree comparison from original 9be to main21ca found no
changed or removed existing JainFirst blob. Only additional library paths
were introduced, and JainFirst.lean, the toolchain, Lake file, and manifest
remain identical. The tree comparison is separately preserved in
`reviewer/main21-project-tree-review.json`. The standard workflow gained
one restore step guarded to two different exact branch names; this step
does not execute for the composition branch, and the original ci.py and
Lean gate remain unchanged. The exact workflow review and hashes are
separately preserved in `reviewer/main21-workflow-review.json`.

## Pending acceptance evidence

- Fresh checks of every owned implementation and audit root.
- Complete expanded public declaration types, actual-origin inventory, and
  recursive axiom audit including private/generated declarations.
- Independent executable-evidence review and exact final source pin.
