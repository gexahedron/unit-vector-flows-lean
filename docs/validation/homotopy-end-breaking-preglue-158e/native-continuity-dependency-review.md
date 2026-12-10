# Independent native-continuity and prerequisite review

## Decision and scope

For `continuation-homotopies--end-breaking-preglue`, remove the two direct
prerequisite arrows from `continuation-analysis--parameter-regularity` and
`continuation-analysis--end-jets` when the original action receives complete
compiler, audit, artifact and independent actual-contract acceptance.

This supersedes the earlier conservative proposal to retain the end-jets arrow
in the historical dependency review. It does not remove either prerequisite
action, change their statuses, modify any other consumer, or change the original
preglue statement and assumptions. The action is still Open at this review.

The reviewed implementation is Generic SHA256
`3b6f2cd423bb551f543dcefa8145dcb538c8ae8c79f7838fe08af3d11dc3e488` and Main SHA256
`14d89309deb7571ad58d08f61933fa1280aef6d72a751af369b8a974abbc3195`.
The graph review uses captured main `58abe02da7f225570adffc57046f083269e20a33`.
The immutable original action is preserved in `original-action.json` beside
this review.

## The original native inputs already supply continuity

The original end-breaking configuration explicitly supplies a native homotopy
solution `w` and an autonomous native strip `u` matched at their complete chord.
It does not supply an arbitrary unrecovered weighted zero. Their exact Lean
records are `ContinuationStrip` in `JainFirst/Floer/ContinuationCore.lean` and
`Strip` in `JainFirst/Floer/StripCore.lean`. Each has a continuous map on the full
compactified square, exact complete input and output faces, the original boundary
conditions, and smoothness on the closed physical strip away from the ends.

The two `exists_*BreakingPreglueAt_of_tail` proofs use these particular `map`,
`atInput`, `atOutput` and `smooth` fields. The inherited `straightC` map is
continuous. `tendsto_straight_atTop` and `tendsto_straight_atBot` in
`ContinuationBreakingPreglue/Splice.lean` derive convergence to the common chart
centre from those compactified face equalities. `eventually_spliceGood` uses this
convergence and smoothness to put the buffered splice inside the chart and prove
its smoothness. No decay rate, weighted tail bound or derivative estimate is
required for this existence argument.

The actual exact coefficient tails come from `translatedData_exact_tails` on
`Iic (-T) ∪ Ici (T + 1)`. The original lower-track tail identities come from the
homotopy clock, and the upper support is fixed. The inequality `R ≥ 2*T+4` places
the splice within the appropriate exact tail. The off-splice equation follows
from the original native equations of `w` and the translated `u`, using equality
of local germs. None of these steps uses an end-jet certificate.

The required boundary-compatible chart is still constructed from the retained
endpoint/transversality certificate, the original zero-Hamiltonian datum, and
the original comparison collar identity. Removing the end-jets arrow does not
remove a chart-existence premise or change the geometric attachment. The already
accepted ordinary `continuation-maps--breaking-preglue` construction records the
same distinction between native compactified continuity and quantitative jets.

## The fixed selected parameter is preserved

The constructor works for every fixed original relative parameter `c`, every
`T ≥ 0`, and every matched native pair, using the same displayed `translatedData`,
tracks, retained datum, full chords and component representatives. It therefore
applies to the eventual selected `c*` and the original index `-1`/`1`
configurations without selecting another parameter or requiring the proof that
this parameter is regular. Surjectivity, isolation, index restrictions and
finiteness remain available to their own consumers. No corrected solution or
inverse is asserted by this preglue action.

## Exact graph boundary

After removal, the target retains these two prerequisites:

- `continuation-analysis--parameter-data`;
- `cylindrical-test-curves--all-strip-regularity`.

Both supply the existing family and selected-witness geometric lineage. The
original weights, endpoints, member choices, comparison families and relative
parameter are preserved. No paper amendment is indicated by this dependency
correction.

The reviewer executed a read-only graph traversal with only the two proposed
target arrows omitted. All 761 active nodes remain reachable from the unchanged
root `target`. The prospective target edge count changes by minus two; eventual
acceptance changes only this action from Open to Proved. There is no node
deletion and no layout change.

All 18 other direct end-jets consumers remain unchanged, including
`continuation-homotopies--end-breaking-preglue-error` and
`continuation-homotopies--end-breaking-coordinates`. Quantitative control in those
actions is outside the present geometric construction. The five other direct
parameter-regularity consumers also remain unchanged:

- `continuation-homotopies--parameter-ordered-levels`;
- `continuation-homotopies--parameter-bubble-extraction`;
- `continuation-homotopies--negative-bubble-remainder`;
- `continuation-homotopies--end-breaking-uniform-inverse`;
- `continuation-homotopies--composition-preglue-error`.

This is an independent source and dependency-design review. It does not substitute
for the pending warning-free fresh compilation, exhaustive standard-three-axiom
audit, original artifact verification and full compiled-contract review.
