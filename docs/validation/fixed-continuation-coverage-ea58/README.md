# Cofinal coverage on the original continuation families

As in [the inverse](../fixed-continuation-inverse-ea58/README.md), `paper_coverage` addresses the nine constructors of [PaperContinuation](../../../JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean#L63-L84). The two general signed coverage results take the underlying breaking frames. The Hamiltonian image in the outgoing compact comparison still requires the separate instantiation on [the coupled physical collars](https://github.com/gexahedron/unit-vector-flows-lean/issues/498). Keep the action open until that application is complete.

## Witnesses and quantifiers

[The paper theorem](../../../JainFirst/Unconditional/FixedContinuationCoverage/Paper.lean) treats the nine constructors of the retained problem. At a fixed comparison it keeps the original parameter, the full endpoint paths, the gluing chart, the two parametrized components, the chosen frames and the boundary traces. [CompactCoverage](../../../JainFirst/Unconditional/FixedContinuationCoverage/Compact.lean) and [MovingCoverage](../../../JainFirst/Unconditional/FixedContinuationCoverage/Moving.lean) quantify over each correction on the same physical slice. They include both placements of the autonomous strip.

For a finite family the [choice theorem](../../../JainFirst/Unconditional/FixedContinuationCoverage/Choose.lean) takes the inverse on each of the retained slices and the corresponding decay of the center residual. It chooses the corrections before any approaching sequence. [Reading a member](../../../JainFirst/Unconditional/FixedContinuationCoverage/Supplied.lean) retains its exact state and agrees with the prescribed functional above both thresholds. This separates the construction of the inverses from the coverage assertion.

## Exact membership

[Normalization](../../../JainFirst/Unconditional/FixedContinuationCoverage/Return.lean) changes only the escaping length. Its difference from the absolute value of the original shift tends to zero and the phase of the shifted native map vanishes. The central reading is fixed. [Both signed applications](../../../JainFirst/Unconditional/FixedContinuationCoverage/Signed.lean) use smooth readings on compact windows and convergence of the energy to the sum to obtain uniform convergence on the compactified strip to the preglue at those lengths.

[Native recovery](../../../JainFirst/Unconditional/FixedContinuationCoverage/Capture.lean) gives a small bound on the coordinate values. The physical phase pulls back on the full region and the original equation gives a zero there. Value uniqueness identifies its state with the selected correction. [The resulting equality](../../../JainFirst/Unconditional/FixedContinuationCoverage/Visit.lean) holds on the whole square for all sufficiently late terms, beyond any prescribed bound. There is no assumption of convergence in weighted norm or of stabilization of the integral classes.

## Verification

[Checked source](https://github.com/gexahedron/unit-vector-flows-lean/commit/c9412f85197682152ade8add31433d26f9d9d4d8) · [contribution manifest](https://github.com/gexahedron/unit-vector-flows-lean/blob/c9412f85197682152ade8add31433d26f9d9d4d8/ci/lean/contributions/fixed-continuation-coverage-ea58.json) · [compiler receipts](checked.json) · [all declarations](audit.txt)

Fresh Mac run `1797183557235450000` checked 10 roots with warnings treated as errors. I verified the owned sources at this commit, direct dependencies, fresh outputs, controller and compiler hashes and 106,351 inherited digests. The recursive axiom audit includes 185 declarations, 64 of them private. It found only `propext`, `Quot.sound` and `Classical.choice`. The inputs to this result were reviewed against the original geometric statement above.

[Linux run 49141856583, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49141856583/attempts/1) was running when the fresh native result was reviewed. No checkpoint or failing root was reported at this point. This supporting proof leaves `continuation-maps--breaking-coverage` open.
