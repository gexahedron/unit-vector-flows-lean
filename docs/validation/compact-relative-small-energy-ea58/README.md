# Small energy for all three selected compact homotopies

[Source 30367f5d8](https://github.com/gexahedron/unit-vector-flows-lean/commit/30367f5d8651c2fe8280fbe6006b793d6426a43e) in [PR #371](https://github.com/gexahedron/unit-vector-flows-lean/pull/371) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/797f75d6191adf8c37676755add75e25f98c5161/blueprint/index.html#compact-comparisons--parameter-small-energy) `compact-comparisons--parameter-small-energy`.

## Statement on the original strips

[The graph theorem](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Graph.lean) fixes the graph, its incidence labels, the replaced edge and a stage omitting that edge. It uses exactly the six directed compact families of [the relative parameter selection](../../../JainFirst/Unconditional/RelativeParameterRegularity/CompactSelected.lean), the six retained members and the one tuple c. In order, the bases are the incoming auxiliary sphere, the outgoing auxiliary sphere and the ordinary torus after insertion. The corresponding middle data are the ordinary stage, the supplied image datum and the auxiliary torus. The outgoing auxiliary brane is the original trace embedding. Nothing here identifies an independently chosen image with a physical outgoing datum.

The estimate holds for every tuple, so it includes the tuple in the prescribed ball. Neither the choice of weight nor regularity enters the local estimate. It is valid at the given endpoints for any caps and coefficient character, since its quantified strips have arbitrary full chords and no change is made to their maps. There is one positive mass threshold d and one nonnegative constant C for the three round trips together.

Unfold [AllNecks and EstimateAt](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Uniform.lean). For every T ≥ 0, every centre on the closed strip and 0 < r ≤ 1/4, set m equal to r² plus the integral of the original continuation density on the relative ball. At m < d, the squared norm of the within derivative of sphereProductInclusion composed with the native strip map, multiplied by r², is at most C m. In particular the derivative at the boundary is included.

## Local estimate before the choice of a neck

The [graph density comparison](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Energy.lean) uses the physical continuation graph and the native Hamiltonian. For the parameter-dependent graph pairing, the auxiliary parameter coordinate has zero tangent. Compact domination then uses the actual positive longitudinal quadratic form. The local equation bounds the graph density by a uniform constant times one plus the original density.

For a bounded parameter interval the [fixed-brane family argument](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Family.lean) constructs one taming form on the compact graph carrier. Both graph labels are the products of the true branes with the appropriate boundary lines. The compact-family gradient theorem applies. Integrating the area comparison and projecting onto the physical target gives the local estimate. The projection preserves the original derivative on the closed strip. [Translation](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Reading.lean) transfers the gradient, mass and boundary labels to the physical centre using equality of the data on a whole ball.

## Why finitely many families suffice

[The neck family](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Models.lean) is the literal compact interpolation with the original relative parameter fixed. At lengths at most 3/2 its exact collars allow any centre to be read with first coordinate in [−7/4,11/4]. [Two fixed shifts](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Windows.lean), −1/2 and 3/2, suffice to put this coordinate in [−5/4,5/4].

At [length at least 3/2](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Long.lean) the whole ball about a centre with longitudinal coordinate at most −1/4 lies to the left of the perturbation support. After translation it reads the selected forward member. Centres at least 5/4 give the reverse member. Their collars reduce the translated centres to [−1/4,5/4]. All other balls have longitudinal coordinates in [−1/2,3/2], inside the middle interval [1−T,T]. The middle Hamiltonian here contains the original perturbation at its exact scale, which belongs to [0,1]. Its structure is the actual middle structure. These are three more compact parameter families.

Shrinking the mass cutoffs and increasing the bounds preserves each estimate by nonnegativity of the mass. The first intersection gives uniformity over the five readings. The second gives the same constants on the three pairs of original branes. [Claim #368](https://github.com/gexahedron/unit-vector-flows-lean/issues/368) records the scope.

## Verification

Native run `1797083688249426000` checked 9 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactHomotopySmallEnergy/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 139 declarations, including 97 private ones, and checks 21 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48982362475, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48982362475/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 797f75d6191adf8c37676755add75e25f98c5161 \
  --contribution ci/lean/contributions/compact-relative-small-energy-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
