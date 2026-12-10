# Composition preglue: independent original-contract review

## Scope and status

Reviewer: the session's `paper_audit` subagent, independently of the authors of
the generic splice and native moving-boundary adapter.

Original action: `continuation-homotopies--composition-preglue`, inspected at
main `9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec`.

The exact implementation and Audit sources at commit
`dee0dbc9708998f9728a98aa2e90cc3fdacd78ee` (PR #246) were independently
retrieved and verified against the five immutable blobs listed below.
Relative to the previously reviewed checkpoint
`9d349d34b968fb686c280d30257ba7f893d9eefe`, Main adds only the explicit
`selectedSplice_exact_middle` theorem; Audit adds that public theorem and
updates the inventory to 34 heads. An exact text comparison verified both
narrow changes. A subsequent syntax-only repair to Selected and Main is
described below. Generic, Tracks and Audit are unchanged from the reviewed
`bff3517ae0c4da4be6740e51a354bf424f948c67` checkpoint.

Generic remains byte-identical to its reviewed version at
`73f874885a10954436585eee52cbc5dc3c902550`. Tracks differs from that
version solely by five `omit [Fintype V] in` lines: removing an unused
vertex-finiteness binder strengthens these track lemmas without changing
their formulas. Exact text comparisons verified those assertions.

This document records a **source-level mathematical review only** of the
Generic, Tracks, Selected, and Main modules and the Audit source listed below.
A local SHA256 observation before the workspace disconnected was
`0b2fd89a036cd630419c3c107a6d1acfe2807dbad1ee585c3fc036ddc656c5fb`.
The reviewed construction was mathematically acceptable for its generic
contract. Fresh exact-source compiler execution, expanded declaration types,
exhaustive origin/axiom acceptance, and completion of the blueprint action
have not been certified by this review.

### Workspace interruption and preservation

The workspace went offline before this review was committed. This version
is reconstructed from the reviewer's own successful write-tool history,
with this interruption statement added. It does not assert byte equality
with any inaccessible current filesystem file. Generic and Tracks sources
are being separately reconstructed for a GitHub checkpoint. The exact published
blobs below have since been fetched and reviewed directly through GitHub.
This review applies to those immutable blob bytes. It does not assert their
equality to inaccessible workspace files. The local checksum above remains
an historical observation, not an attestation of reconstructed-source
byte equality.
No completed compiler result or proof acceptance is inferred from the
interrupted diagnostic.

## Immutable source review

The following exact GitHub blob contents were independently retrieved and
read in full after reconstruction:

| Module | Git blob SHA | Source-level finding |
| --- | --- | --- |
| `Generic.lean` | `0f39ec88113450d4bb8c850d68e0d62434c2cf8d` | Accepted for the generic physical-map contract. |
| `Tracks.lean` | `e458459303718dd7d1df54b309fe720cdb4c3e75` | Accepted: all seven original track identities are proved. |
| `Selected.lean` | `dfe071846e8035706d46881c7cc987469ff0de4b` | Accepted: actual selected native pair construction and all-stage moving adapter. |
| `Main.lean` | `0ae21dfa360c79ad79d4fa54d101ab3fdfdd6509` | Accepted: complete finite-carrier uniform threshold and same-map relative residual. |
| `Audit.lean` | `76c49c2d79b84642b062d91344f6bba11ace2f81` | Accepted as source for the required exhaustive audit; execution has not yet been reviewed. |

These are mathematical source reviews, not Lean compilation receipts.
The reviewer did not author these four implementation modules. The reviewer
suggested the elementary endpoint simplification used to apply the existing
chord-finiteness theorems; it introduces no new analytic theorem.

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

After the first hosted incremental run reported notation and field-projection
errors in Selected, the reviewed repair changes only local notation and
projection syntax. Track and Uq become atomic notation for the identical
original functions; Upper explicitly names
`JainFirst.NativeInterface.V2.BraneData.support`; the common chord uses
`Sigma.fst`; and the endpoint aliases use `Subtype.val`. Exact diffs
show no theorem statement edit, new mathematical premise, changed boundary,
new parameter, or reselected object.

This is source-level equivalence of the intended terms. Because the earlier
Selected source did not elaborate successfully, this review does not claim
equality of two previously compiled types. Fresh elaboration and the complete
actual-type Audit remain required to confirm the repaired implementation.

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

The four reviewed source modules establish a faithful candidate for the
entire original composition-preglue action, conditional on its original
finite-counts input. No missing target property is hidden as an additional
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

## Pending acceptance evidence

- Fresh checks of every owned implementation and audit root.
- Complete expanded public declaration types, actual-origin inventory, and
  recursive axiom audit including private/generated declarations.
- Independent executable-evidence review and exact final source pin.
