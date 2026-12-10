# Actual relative continuation universal surjectivity

Claim: [#209](https://github.com/gexahedron/unit-vector-flows-lean/issues/209). Work: [PR #212](https://github.com/gexahedron/unit-vector-flows-lean/pull/212). The original action is preserved in `original-action.json`.

## Current mathematical scope

Six additive implementation modules provide the following chain:

1. `ParameterDerivative`: the original two-window datum along every relative parameter line is exactly an affine Hamiltonian perturbation. The same full moving section derivative evaluated at `(0, dc)` reads that effective translated direction. Pointwise differentiability follows from the actual finite coefficient witness.
2. `TranslatedDirections`: existing uniform translated-direction approximation converges in the original weighted equation target, using the compact union of the two translated source supports. This proves membership in the closure of the actual parameter-block range. No separated-support or uniform-neck inverse hypothesis is added.
3. `Surjectivity`: the same actual state operator, interior tests, physical frame and datum satisfy the established Fredholm-cokernel/unique-continuation argument. The full neck column is retained by lifting a state/relative preimage with neck increment zero.
4. `Section`: these readouts come from the identical `spatialRelativeSection`, its coefficient witnesses and its state operator. The reference tube has the unchanged completed state space and original physical center map.
5. `Actual`: the retained cylindrical free-region theorem supplies the local visit for every original round-trip solution, with both comparison members and full chord paths unchanged. Arbitrary stage quantification includes every proper stage and the empty stage.
6. `GeometricFredholm`: the exact state-plus-neck derivative supplied by `parameter-fredholm` restricts to the same state block. The finite-dimensional restriction is Fredholm by the existing Mathlib/TauCeti operator results. This supplies the state-Fredholm input internally and proves surjectivity of the literal full derivative of the unchanged section.

The final theorem consumes Fredholmness of the exact fixed-relative-parameter state-plus-neck derivative. This is the conclusion of the existing, still-Open `parameter-fredholm` action. It neither constructs that predecessor nor supplies the native zero charts of the still-Open `parameter-sections` action. The onto action remains Open pending compiler acceptance and the required predecessor attachments.

## Remaining attachment

The active graph currently lists `parameter-data`, `parameter-sections`, and fixed-comparison `universal-onto` as prerequisites. Fixed-comparison Fredholmness cannot be substituted for round-trip Fredholmness on a different tube. The reviewed reduction requires an explicit dependency on the existing `parameter-fredholm` action. This corrects an omitted analytic prerequisite without creating another open node or changing the onto conclusion, selected witnesses, parameters or weight. The original node record is preserved verbatim in `original-action.json`; no status promotion is justified by adding this dependency.

Native zero recovery and its homeomorphism remain part of `parameter-sections`. The onto proof applies to each given native solution in that same retained section and does not reconstruct or reselect its chart.

The separately owned [PR #168](https://github.com/gexahedron/unit-vector-flows-lean/pull/168) has a proposed exact-witness producer at commit `62078c2465040950d86876bb9da27bb90f6c407e`. The research consumer `research/PacketInterop.lean` invokes it once on constant Bool pairs, keeps its exact physical tube, finite coefficients and derivative equality, and adds surjectivity without a new public Fredholm premise. This research consumer is UNCOMPILED and is excluded from active imports and the contribution manifest while the peer producer remains unmerged and unaccepted. It is not build evidence.

A smaller packet interface could use the peer single-strip local state chart with its same-state analytic packet, then its generic supplied-tube joint-section construction. This has been coordinated with the peer owner. The active `GeometricFredholm` route instead consumes the exact already-retained section and avoids an independent chart choice. No peer source, manuscript statement or blueprint status is changed here.

## Validation

The initial source checkpoint is `01c7ff0347c585d972b8553741a981def9cb6e2d`. Its scoped workflow, [run 48452779348](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48452779348), failed during external cache restoration before project proof compilation. The Mathlib cache request omitted imports reached through TauCeti; the controller now traverses that locked source subgraph and records its source hashes before requesting the official Mathlib cache. An independent source-closure check confirms that the originally missing Mathlib module is covered. This is an infrastructure correction, not a proof-validation result.

The second checkpoint is `030846d7f02238dc4ae4c8aefb6031860aead1af`, with [run 48454169104](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48454169104). A subsequent checkpoint carries the corrected cache controller and the geometric-Fredholm consumer. At this writing project compilation is pending; source review is not kernel acceptance.

The reviewed validator verifies the accepted universal checkpoint's exact compiler, original source, import and output hashes. Changed or new dependencies and all owned/audit roots run through the unchanged common strict checker in a private fresh output namespace, with warnings treated as errors. The exhaustive audit checks every declaration originating in all six implementation modules, including generated/private declarations, and emits all twenty required public kernel types and recursive axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The historical dependency receipts preserve their original compiler warning flags; no stronger historical warning claim is made.

In parallel, an isolated local validation checkout uses a separately located native checkpoint. Its exact compiler, package/configuration revisions and all 1,508 inherited source hashes have been independently checked. The donor comes from a failed run and supplies reusable dependency material only; native recipe validation and fresh owned-root checks remain necessary. No cold project rebuild or arbitrary binary adoption is substituted. Full compiler transcripts, public-type review and independent original-contract/evidence acceptance are required before any status promotion or merge.
