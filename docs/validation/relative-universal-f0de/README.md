# Actual relative continuation universal surjectivity

Claim: [#209](https://github.com/gexahedron/unit-vector-flows-lean/issues/209). Work: [PR #212](https://github.com/gexahedron/unit-vector-flows-lean/pull/212). The original action is preserved in `original-action.json`.

## Current mathematical scope

Five additive implementation modules provide the following chain:

1. `ParameterDerivative`: the original two-window datum along every relative parameter line is exactly an affine Hamiltonian perturbation. The same full moving section derivative evaluated at `(0, dc)` reads that effective translated direction. Pointwise differentiability follows from the actual finite coefficient witness.
2. `TranslatedDirections`: existing uniform translated-direction approximation converges in the original weighted equation target, using the compact union of the two translated source supports. This proves membership in the closure of the actual parameter-block range. No separated-support or uniform-neck inverse hypothesis is added.
3. `Surjectivity`: the same actual state operator, interior tests, physical frame and datum satisfy the established Fredholm-cokernel/unique-continuation argument. The full neck column is retained by lifting a state/relative preimage with neck increment zero.
4. `Section`: these readouts come from the identical `spatialRelativeSection`, its coefficient witnesses and its state operator. The reference tube has the unchanged completed state space and original physical center map.
5. `Actual`: the retained cylindrical free-region theorem supplies the local visit for every original round-trip solution, with both comparison members and full chord paths unchanged. Arbitrary stage quantification includes every proper stage and the empty stage.

The last theorem still exposes Fredholmness of that exact state operator. It does not derive this attachment from the original cylindrical packet. Therefore this contribution is not, at this point, acceptance of the full blueprint action.

## Remaining attachment

The active graph currently lists `parameter-data`, `parameter-sections`, and fixed-comparison `universal-onto` as prerequisites. Fixed-comparison Fredholmness cannot be substituted for round-trip Fredholmness on a different tube.

The separately owned [PR #168](https://github.com/gexahedron/unit-vector-flows-lean/pull/168) has a proposed exact-witness producer at commit `62078c2465040950d86876bb9da27bb90f6c407e`. The research consumer `research/PacketInterop.lean` invokes it once on constant Bool pairs, keeps its exact physical tube, finite coefficients and derivative equality, and adds surjectivity without a new public Fredholm premise. This research consumer is UNCOMPILED and is excluded from active imports and the contribution manifest while the peer producer remains unmerged and unaccepted. It is not build evidence.

A smaller future interface can use the peer single-strip local state chart with its same-state analytic packet, then its generic supplied-tube joint-section construction. This has been coordinated with the peer owner. No peer source, manuscript statement or blueprint status is changed here.

## Validation

The initial source checkpoint is `01c7ff0347c585d972b8553741a981def9cb6e2d`. Its scoped workflow is [run 48452779348](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48452779348). At this writing compilation is pending; source review is not kernel acceptance.

The reviewed validator verifies the accepted universal checkpoint's exact compiler, original source, import and output hashes. Changed or new dependencies and all owned/audit roots run through the unchanged common strict checker in a private fresh output namespace, with warnings treated as errors. The exhaustive audit checks every declaration originating in all five implementation modules, including generated/private declarations, and emits all eighteen required public kernel types and recursive axiom dependencies. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The historical dependency receipts preserve their original compiler warning flags; no stronger historical warning claim is made.

The hosted run is used because the local executor lacks room for the entire authenticated dependency baseline. No cold project rebuild or arbitrary binary adoption is substituted. Full compiler transcripts, public-type review and independent original-contract/evidence acceptance are required before any status promotion or merge.
