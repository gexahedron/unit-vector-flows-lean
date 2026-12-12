# The residual of the compact composition splice

[Source e57773c72](https://github.com/gexahedron/unit-vector-flows-lean/commit/e57773c72ceec1d42d3b252da659b48107a43483) in [PR #395](https://github.com/gexahedron/unit-vector-flows-lean/pull/395) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/8ccb172c890f9137212e390ba112d6f2e6fb77ea/blueprint/index.html#compact-homotopies--composition-preglue-error) `compact-homotopies--composition-preglue-error`.

## Which strips enter the estimate

[RoundTrip](../../../JainFirst/Unconditional/CompactCompositionError/RoundTrip.lean) fixes the two endpoint data, both Lagrangians, the selected members and the relative parameter. The common Hamiltonian chord fixes a single chart before the neck is chosen. The strip on the left has that chord as input and the strip on the right has it as output. The compactified splice preserves the full outer paths and the two boundary conditions. It agrees with the translated strips off the middle window. Neither component is divided by translation.

Use [three_based_composition](../../../JainFirst/Unconditional/CompactCompositionError/Rigid.lean) for the trips based at the incoming sphere, outgoing sphere and ordinary torus. The rigid condition is the original selected state index at the given weight. The carrier is the dependent product over one and the same middle path, summed over all three endpoint labels. The finiteness inputs are precisely finiteness of the chord sets and the two individual fixed comparison counts in each trip. Proving those one-way counts finite is separate work tracked in [#396](https://github.com/gexahedron/unit-vector-flows-lean/issues/396). The estimate does not require the compact homotopy identity or a count of the ends of a one-dimensional space.

## Where the bound comes from

The two translated pieces solve the actual exterior equations. Inside $|s|\le 1$ the unperturbed equation is the middle strip equation. [The tail estimates](../../../JainFirst/Unconditional/CompactCompositionError/Tails.lean) use transversality at the matched chord and give a common positive rate $r$ for the two components. [The relative term](../../../JainFirst/Unconditional/CompactCompositionError/Decay.lean) has a bounded Hamiltonian column on this window. For fixed members, relative parameter and pair, the physical residual in the inclusion of the product of spheres is bounded by

$$M e^{-rT} + N\,\mathrm{relativeScale}(T).$$

[The weighted estimate](../../../JainFirst/Unconditional/CompactCompositionError/Physical.lean) constructs an actual element of the original $L^4$ space with the required representative almost everywhere. The extra factor is at most $e^\delta 2^{1/4}$, since the nonzero residual lies in a fixed window of area two. This explains why a positive rate suffices for this estimate at the original weight.

[Uniformity](../../../JainFirst/Unconditional/CompactCompositionError/Uniform.lean) follows by finite intersection of the eventual bounds. The physical estimate already holds before making any further frame choices. For every restored equation with its prescribed fixed coefficients a second estimate controls the value at zero. Construction of those frames belongs to the next action. The estimate uses no change of coefficients, branes or character.

## Verification

Native run `1797112146379099000` checked 16 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactCompositionError/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 375 declarations, including 247 private ones, and checks 51 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49030628299, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49030628299/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 8ccb172c890f9137212e390ba112d6f2e6fb77ea \
  --contribution ci/lean/contributions/compact-composition-error-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
