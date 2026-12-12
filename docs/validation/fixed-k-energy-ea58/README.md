# Energy at a fixed continuation index

[Source e07f00cab](https://github.com/gexahedron/unit-vector-flows-lean/commit/e07f00cabbce802b3132936d45b2d4d36de1ebc2) in [PR #383](https://github.com/gexahedron/unit-vector-flows-lean/pull/383) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/a47f59c3fce2e51686a09b63ee64c9bfac649554/blueprint/index.html#continuation-maps--fixed-index-energy) `continuation-maps--fixed-index-energy`.

## Quantifiers and selection

[The fixed-member theorem](../../../JainFirst/Unconditional/FixedContinuationEnergy/Paper.lean) accepts the retained index attachment at the given member. It covers every constructor of the original comparison list. Its simultaneous consequence takes an arbitrary countable list and a ball, applies the original selection once and returns regularity, the index attachment and the energy estimates at that same parameter. The graph, directions, endpoint data, labels and weight stay fixed. The estimates precede the choice of a solution in the fibre.

For each ordered pair of full input and output chords every native strip has a represented index. For every integer the bound applies to all solutions with that index, including all permitted choices of representing chart and point. Both [the compact predicate](../../../JainFirst/Unconditional/ContinuationActualIndex/CompactActualStates.lean) and [the moving predicate](../../../JainFirst/Unconditional/FixedContinuationEnergy/KChart.lean) refer to the Fredholm derivative in the state variable at the represented zero. The continuation energy is the integral in the native definition of the strip. The argument does not use a count, a compactification, or the absence of bubbles.

## Fixed boundaries

Use the longitudinal coordinate given by the difference of the reciprocals of the distances to the two ends. Exponential estimates on all end derivatives make the difference from the chord flat at each seam. In the transverse coordinate use a smooth transition from zero to one. The resulting [smooth square](../../../JainFirst/Unconditional/FixedContinuationEnergy/SmoothSquare.lean) has a computable signed area. Straightening a nonconstant end path in the transverse coordinate can change an individual class. [Subtracting the two classes](../../../JainFirst/Unconditional/FixedContinuationEnergy/SignedClass.lean) cancels both corrections because the complete paths agree.

The labelled area of the difference equals π times its Maslov number. First prove this on discs using the actual determinant sections, then pass to closed classes by simple connectivity of the sphere product. For the displaced labels, the tangent planes move through the chord flow. The resulting continuous determinant sections preserve the disc winding while symplectic transport preserves area. In particular the [outgoing end](../../../JainFirst/Unconditional/FixedContinuationEnergy/Outgoing.lean) uses the rotation followed by the inverse shear. This treats ordinary stages, both compact end presentations, both directions between ordinary and incoming data, the selected compact comparison and both directions with selected incoming data.

Equal state indices give zero Maslov difference by the retained index attachment. On the empty sphere product the maps coincide. Integration over an exhaustion of the reparametrized square identifies area with energy minus the difference of end Hamiltonian integrals plus signed curvature. The end integrals cancel on subtraction. Thus [energy plus signed curvature](../../../JainFirst/Unconditional/FixedContinuationEnergy/CorrectedDifference.lean) has a common value on a nonempty index fibre. Compactness of the target bounds the absolute curvature integral uniformly. This gives the required upper bound, with the empty fibre handled separately.

## Moving lower graph

[The index comparison](../../../JainFirst/Unconditional/FixedContinuationEnergy/KComparison.lean) uses the two represented states, with the original round end data, full chords and common weight. Their actual index difference is the Maslov number of the difference with the original collars. The same reference caps cancel. The labelled area on the fixed cylinder equals both π times that Maslov number and 2π times the difference of the original full graph degrees. Consequently the index difference is twice the degree difference. This calculation needs no absolute choice of the index of a reference strip.

On a nonempty fibre choose one solution to read off the common degree. [The cylindrical estimate](../../../JainFirst/Unconditional/FixedContinuationEnergy/KBound.lean) applies on the closed ball of radius the norm of the selected member. It gives the bound 2π times this degree plus a constant independent of the tested solution. On an empty fibre take zero. The proof uses the unflattened collared class throughout.

Two preexisting local instances in the [native area calculation](../../../JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaBranes.lean) had the same generated names as trace instances in several phase calculations. Giving them explicit names permits the two imports together. The original mathematical statements and proofs are unchanged. The full area module is included in the fresh audit.

## Verification

Native run `1797103416451143000` checked 44 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/FixedContinuationEnergy/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 1588 declarations, including 1154 private ones, and checks 143 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49015915425, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49015915425/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base a47f59c3fce2e51686a09b63ee64c9bfac649554 \
  --contribution ci/lean/contributions/fixed-k-energy-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
