# Uniform inversion on the physical slice at a fixed continuation breaking

[Source dcf0780fc](https://github.com/gexahedron/unit-vector-flows-lean/commit/dcf0780fc75b4658e5c4727976ff4f7da428cdc5) in [PR #503](https://github.com/gexahedron/unit-vector-flows-lean/pull/503) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/04e6c87befbe14339c263d6f1f4eac67a4488984/blueprint/index.html#continuation-maps--breaking-sliced-inverse) `continuation-maps--breaking-sliced-inverse`.

## Application to the proof

[The paper theorem](../../../JainFirst/Unconditional/FixedContinuationInverse/Paper.lean) uses the frame families selected by continuity of the completed equation. [The phase construction](../../../JainFirst/Unconditional/FixedContinuationInverse/Phase.lean) uses their own reference tests and gauge data. At each sign of a breaking, the derivative is taken at zero in the retained frame and restricted to the kernel of precisely that functional. [The inverse statement](../../../JainFirst/Unconditional/FixedContinuationInverse/Bound.lean) records a continuous linear equivalence with the whole target, the equality of its forward map with the restriction and the bound on its inverse. It also produces the right inverse with that kernel as its range for use in the correction theorem.

In the eight compact cases, [the residual choice](../../../JainFirst/Unconditional/FixedContinuationInverse/CompactMember.lean) keeps the chart geometry and the regular state at the same parameter. The index comparison uses the very same map twice. [Both collars](../../../JainFirst/Unconditional/FixedContinuationInverse/Both.lean) and all relevant pairs of chords are covered by a single residual set. Intersect this condition with the regular parameter conditions when selecting the original families. In particular, the theorem makes no claim that an arbitrary previously chosen compact parameter has this extra chart data. [For the moving problem](../../../JainFirst/Unconditional/FixedContinuationInverse/MovingEstimate.lean) the comparison member is used at its given parameter. The autonomous strip is taken at the actual endpoint selection, on the identified upper boundary set.

## Inversion and uniformity

[The splicing argument](../../../JainFirst/Unconditional/FixedContinuationInverse/Slice.lean) uses two estimates. The forward estimate gives a right inverse and the reverse one proves injectivity on the slice. [The three patches](../../../JainFirst/Unconditional/FixedContinuationInverse/Estimate.lean) use the invertible member operator, the stationary operator at the matched full chord and the autonomous operator with its single translation direction. For a compact target [the comparison with the chord flow](../../../JainFirst/Unconditional/FixedContinuationInverse/FlowControl.lean) retains time in the feature set. For the translated component [the change of frame](../../../JainFirst/Unconditional/FixedContinuationInverse/Transfer.lean) transports the actual velocity on the test window. This uses exactly the directional statement supplied by the endpoint theory.

[The common bound](../../../JainFirst/Unconditional/FixedContinuationInverse/Common.lean) is quantified over a finite indexing type with data allowed to vary with the index, including target, chord, side, component, preglue and frame. For each entry use either the constructor estimate or the coupled estimate below. Taking finite upper bounds for the inverse norms and thresholds yields one positive bound and one length at least four. The proof also covers an empty family. Neither the underlying parameter nor the test depends on the later neck length.

## The outgoing Hamiltonian image

The upper-boundary comparison also uses [the image of the ordinary stage](../../../JainFirst/Unconditional/CompactCompositionFrames/Outgoing.lean#L51-L77). The earlier [nine cases](../fixed-continuation-inverse-ea58/README.md) omit this pair. Here the two compact endpoints may have arbitrary coupled Hamiltonian flows. The hypotheses are nondegeneracy for their actual flows, compact embedded Lagrangian boundaries, finitely many chords and the endpoint weights. These are imposed before choosing the comparison parameter. The [coupled collar construction](../compact-physical-collar-ea58/README.md) works at every such member using the complete level property proved from these hypotheses in [Residual](../../../JainFirst/Unconditional/CompactPhysicalInverse/Residual.lean).

An allowed breaking has an index-zero continuation member and a regular nonstationary index-one autonomous strip. [The estimate](../../../JainFirst/Unconditional/CompactPhysicalInverse/Estimate.lean) keeps the actual member and matched chord with their original Hamiltonians. It chooses the collar and physical reference on the same side of the same breaking. On the translated component window, [both the centre and the whole tube](../../../JainFirst/Unconditional/CompactPhysicalInverse/Tube.lean) agree for all sufficiently large lengths. Thus the comparison of the two fibres is the identity even for a flow coupling both sphere factors. [The phase](../../../JainFirst/Unconditional/CompactPhysicalInverse/Slice.lean) is continuous in the prescribed gauges and its pullback is exact on the full coordinate region. [The inverse](../../../JainFirst/Unconditional/CompactPhysicalInverse/Inverse.lean) restricts the derivative of that family's original section to that very kernel.

For the initial choices see the [complete audits of the 53 inverse modules](../fixed-continuation-inverse-ea58/audit.txt) and [17 coupled collar modules](../compact-physical-collar-ea58/audit.txt). The construction supplies estimates at all parameters in a residual set for each family. Selection together with the other conditions, finiteness of the counting sets and the actual counts belong to the downstream comparison identities.

The independent input comparison verified 105,662 inherited digests in addition to the owned roots below.

## Verification

Native run `1797198691486018000` checked 8 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactPhysicalInverse/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 363 declarations, including 304 private ones, and checks 15 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49168726336, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49168726336/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 04e6c87befbe14339c263d6f1f4eac67a4488984 \
  --contribution ci/lean/contributions/compact-physical-inverse-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5000 --fresh
```
