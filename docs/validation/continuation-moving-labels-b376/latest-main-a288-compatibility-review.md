# Independent latest-main compatibility review

## Revisions and method

Baseline: `14389c1bebb71335e2ad8bbecb51409c475c9fc8`.
Reviewed main: `a288d3696904c763b280d842895a7d1d955650ad`.
Current contribution source: `863f809080d7226119f55e3000227c1b39029333`.

I independently obtained the public commit comparison and both root/blueprint
Git trees. The comparison reports 11 commits ahead, zero behind, and the stated
baseline as merge base. Its complete 62-path inventory has only three modified
existing files: `AGENTS.md`, `blueprint/coordination.md`, and
`docs/build-cache.md`. All remaining paths are additions. The changed-file
inventory is preserved in `latest-main-14389-a288-comparison.json`; the tree
responses are preserved in `latest-main-a288-tree-bindings.json`.

## Original action and prerequisites

The two blueprint directory trees differ only at `coordination.md`. Their
milestones blob, complete atomic subtree, complete evidence subtree, frozen
layouts, layout areas, templates, mathematical references, builder and generated
site files have identical Git identities.

| Preserved object | Git identity |
| --- | --- |
| `blueprint/milestones.json` | `8dfa07ac9eb1ebf5c0a50c52a814f7e455f6c58c` |
| `blueprint/atomic` tree | `b907036148246e82582b5b63878dd8885db96b09` |
| `blueprint/atomic/catalogue.json` | `357a5864d369a981a88839c9e0b838ea2711d889` |
| `blueprint/evidence` tree | `e6715e6ea37b805fc2f962ef62f2b3569d5dc5e8` |

I decoded the baseline milestones and catalogue, verified that their full target
record exactly equals `original-action.json`, and checked equality of the full
records for the target and all four prerequisites across both files. The same
Git blobs/subtree at reviewed main establish that none changed there.

| Action or preserved prerequisite | Status at reviewed main |
| --- | --- |
| `capped-weights--continuation-moving-track-labels` | Open |
| `continuation-data` | Formalized (`proved`) |
| `continuation-analysis--parameter-data` | Open |
| `lower-cylinder-weight` | Formalized (`proved`) |
| `cylindrical-test-curves--selected-comparison-endpoints` | Formalized (`proved`) |

The four prerequisites retain exactly the order shown above after the target.
The target's complete statement, assumptions, title, evidence and other original
fields are unchanged. The structured check is
`latest-main-a288-original-contract-check.json`, SHA256
`388252c6768f18cadea3610f42a24c56a3fa55a4a5cb2692a29d4442683be82a`.
The proposed eventual Conditional status still has the same single unresolved
original relative-family input; this review does not promote the action.

## Proof-input compatibility

The nine added Lean source files are:

- `JainFirst/Pairwise/OneDiagonalVertexCancellation.lean`
- `JainFirst/Pairwise/RationalGraphCirculation.lean`
- `JainFirst/Pairwise/RationalRetractedFiniteEndpoint.lean`
- `JainFirst/Pairwise/RawFiniteStageCountEndpoint.lean`
- `JainFirst/Pairwise/RawGenericFiniteEndpoint.lean`
- `JainFirst/Pairwise/RawStripExactness.lean`
- `JainFirst/Pairwise/RetractedEdgeComparison.lean`
- `JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean`
- `JainFirst/Pairwise/V2ProofReductionAudit.lean`

None intersects the recorded 9,666-module transitive source inventory for the
common moving-label check. Existing Lean files are unchanged, and the proof's
subsequent two parser repairs change no imports. The unchanged project umbrella
has Git blob `d9698a334082fdb1a8f05445b4f116aae9bb6c95`. Thus these additions
do not enter this contribution's import cone or change its checked mathematical
inputs.

The three locked configuration files retain their exact Git identities:
`lean-toolchain` at `00f848359b1cdaf7c12cd6b7acc5b4364752e154`,
`lakefile.toml` at `8ca984471b85e5b56644f7aa12d55f988beb7f58`, and
`lake-manifest.json` at `91cb985e775b02a98ea5f72c4c696893702c6e03`.
The complete workflow subtree and the canonical paper subtree are unchanged;
the paper tree remains `85edb565b6aaf3b0ab24785e317ec7f807007a30`.
New research documents, including an alternative manuscript copy under research,
do not replace the canonical paper used for this contract review.

The new local wrapper instructions were independently read at this exact main
revision. Their explicit preserved-validation provisions apply as explained in
`local-ci-instruction-compatibility-review.md` (SHA256
`fb232dddcc28211742ab7e4c892b3cda557264923e42ab5133b3823d929ad210`).
The pinned common checker/gate and the existing single-worker coordination are
retained; ordinary future local work should use the new wrapper.

## Conclusion and limits

Reviewed main introduces no target-contract, prerequisite, canonical-paper,
locked-configuration or proof-cone source conflict for this contribution. Peer
additions and coordination changes must remain preserved during integration.
This is a read-only compatibility pre-review. It does not replace actual
successful fresh compilation, exhaustive mathematical/evidence review, or review
of the eventual complete integration diff. A later main advance must be checked
again against its exact changed objects.
