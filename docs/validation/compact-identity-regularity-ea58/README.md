# The state derivative on each selected compact identity face

[Source 2f4ce0fae](https://github.com/gexahedron/unit-vector-flows-lean/commit/2f4ce0fae6bc0172fe5a6b86c5fa6e2879cec826) in [PR #361](https://github.com/gexahedron/unit-vector-flows-lean/pull/361) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/40791651612234efce4596abc78b56a73200b11a/blueprint/index.html#compact-comparisons--identity-face-regularity) `compact-comparisons--identity-face-regularity`.

## Original inputs

The three based round trips start at the incoming auxiliary sphere, the outgoing auxiliary sphere and the ordinary torus. Fix the proper stage, replaced edge, all six ordered comparison members, the original branes and full chords, and the common weight δ. Take a native solution at (0,c), with arbitrary c. The original Hamiltonian, the supports, the paths at both ends and the parameter c stay fixed. The proof does not choose a smaller weight, another comparison member or a different representative for an endpoint.

The [graph theorems](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactGraph.lean) start with this native solution. For the spheres, selected_sphere_identity allows any used end of the selected tuple and the original ordered comparison families through any given middle datum. For the torus, selected_torus_identity takes the same ordinary family, common-weight and stage certificates, and protected local data. Both produce CompactIdentityRegularAt. Its state operator is the derivative of the very section in the local zero chart. That same chart retains the geometry, the Fredholm state derivative and the real-neck index formula. Its construction invokes the [original local zero theorems](../../../JainFirst/Unconditional/RelativeContinuationFredholm/CompactLocalZeros.lean#L349) on the supplied data.

## Which derivative is onto

At zero neck, selectedCompactRelativeData is the autonomous base datum for every c. [The conversion](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactApplication.lean) keeps the entire compactified map. In particular it works for stationary solutions. The [core residual](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactActual.lean) agrees with the autonomous residual also at displaced smooth states. The proof takes the actual physical compact tube of the retained construction. The frame bounds hold in a smaller open neighbourhood cut out by its bounded value observation.

[Restriction](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactLocal.lean) keeps the state space, vertical derivative, frame, physical readout and section map. The original side tangent identities and the weighted trace theorem therefore realize the autonomous equation on this chart. The ambient extensions of the structure and the Hamiltonian field agree with the original ones, including at the protected empty stage. Chart independence transfers regularity from any realized base-strip chart at δ to this particular state derivative. The Fredholm input is the one attached to the supplied section.

## How the base regularity is supplied

For a [nonempty torus stage](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactTorus.lean), read the derivative, centre and realization of the selected physical section. For the empty stage, the original trine packet supplies the accepted product section at the very same weight.

For a [sphere base](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactSpheres.lean), EndTupleRegular treats all nonstationary strips. For a stationary solution, the final-time frame carries the original full Hamiltonian chord to its constant representative. It moves only the lower embedding. CompactMemberSpectralWeight supplies a gap for this representative at the chosen parameter p. The [return to physical coordinates](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactPhysical.lean) uses the uniform sphere-product frame bound. Here the frame changes coordinates on a single datum. The separate physical outgoing boundary-pair identification is already proved in #353.

In that frame a [stationary map](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactStationary.lean) is constant. The derivative of its background is just the time projection. Construct the spatial section at δ, use its constant frame and identify its trace planes and centre symbol with those in the spectral certificate. For every signed slope of absolute value at most δ the directional operator is invertible. [The growing-weight operator](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactGrowing.lean) has the index at slope zero, hence index zero. Forgetting the weight injects its kernel into the zero unweighted kernel. This gives invertibility at the already chosen δ.

## Scope of the review

The conclusion is state surjectivity at zero neck. Positive-neck surjectivity and simultaneous parameter selection have their own statements. No count identity is inferred here. [Claim #357](https://github.com/gexahedron/unit-vector-flows-lean/issues/357) and [Quadradot’s draft #360](https://github.com/gexahedron/unit-vector-flows-lean/pull/360) concern this same application. That draft takes an existing zero chart and uses a stationary Hamiltonian frame. The present argument constructs the graph application from the native solution and uses the constant final-time model instead. The two routes correspond to a single blueprint entry. The verification below concerns #361 only.

## Verification

Native run `1797079335842836000` checked 11 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/RelativeIdentityRegularity/CompactIdentityAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 217 declarations, including 162 private ones, and checks 22 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48975805800, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48975805800/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 40791651612234efce4596abc78b56a73200b11a \
  --contribution ci/lean/contributions/compact-identity-regularity-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
