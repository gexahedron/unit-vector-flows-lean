# Original global disc preglue closeness

Claim: https://github.com/gexahedron/unit-vector-flows-lean/issues/155

Draft proof PR: https://github.com/gexahedron/unit-vector-flows-lean/pull/158

Action: `collar-coverage--disc-slice-preglue-closeness`. Status: **Open**.

## Exact mathematical scope

This lane continues the explicitly released prior implementation in
`JainFirst/Unconditional/DiscCollarPreglueCloseness/`. The preserved initial
contract and its three prerequisite nodes are in `original-action.json`,
pinned to main `cd1598997c9a2424672a254c4079ef8789996640`.

The target is the full supremum distance on the compactified square for
the supplied native strips, original marked disc, retained fixed node and
corresponding scales, including the insertion neck and both infinite tails.
The proof derives this from the accepted original convergence and energy
accounting. Componentwise convergence alone is insufficient.

## Source checkpoint

`705da108abdff9ead0b4c5dc7c74bc84c90e09f0` preserves the new same-reading
adapter, original ordinary and trine paper applications, geometry lemmas,
contribution manifest, exhaustive audit source and independent source review.
Later compiler repairs and complete diagnostics are retained sequentially.
The two concrete paper theorems use exactly `stageCarrierDiscReading` and
`trineCarrierDiscReading`. No new reading, subsequence, disc, node or scale
is selected. The ordinary stage is unrestricted, including the empty stage;
the trine datum retains the original admissible height range.

Source-contract review found no mathematical mismatch requiring a paper
change. This review is separate from compiler and axiom acceptance.

## Validation in progress

The private compiler reuses source-qualified Lean 4.36 Linux artifacts and
checks owned roots freshly with `warningAsError=true`. Unchanged roots may
be covered by multiple saved strict runs only when their full source and
import/output/compiler hashes agree. The manifest contains 36 implementation
origins and one audit root; the audit requires 51 named public theorems,
includes every private and generated declaration from the actual origins,
and prints six original definition bodies to check selected-data identity.

Partial progress archives are explicitly not acceptance evidence. The final
applications and exhaustive audit remain unchecked until their corresponding
strict successful receipts and independent evidence review are recorded.
No blueprint status, mathematical node contract, dependency, peer source or
frozen layout has been changed.
