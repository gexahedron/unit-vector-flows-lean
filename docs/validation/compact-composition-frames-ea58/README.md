# Uniform frames on the three compact composition families

[Source 8d36d78a3](https://github.com/gexahedron/unit-vector-flows-lean/commit/8d36d78a355d8a0148f2edc2d4f45cfee4fdfb1e) in [PR #405](https://github.com/gexahedron/unit-vector-flows-lean/pull/405) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/adedcb14d6f7b0f9b839fa8ff27917dafd101961/blueprint/index.html#compact-homotopies--composition-uniform-frames) `compact-homotopies--composition-uniform-frames`.

## The selected data

The [composition argument](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L2890-L2931) uses the complete middle chord, possibly nonconstant, of two fixed continuation strips. [The application](../../../JainFirst/Unconditional/CompactCompositionFrames/Three.lean) takes the six directed compact families, their six fixed parameters and one relative tuple at a proper stage. It uses exactly these three orders, read from left to right in the strip coordinate.

| Base | Middle | Members | Relative parameter |
| --- | --- | --- | --- |
| Selected incoming sphere | Ordinary sphere | RU, IU | First |
| Selected outgoing sphere | Hamiltonian image of that ordinary sphere | RO, IO | Second |
| Ordinary torus | Selected incoming torus | IW, RW | Third |

The [outgoing comparison](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4460-L4482) deserves care. Its middle datum is the pushforward of the selected ordinary member under the actual edge isotopy. The time-one map carries the ordinary upper embedding to the physical outgoing embedding. [Transport of both tangent images](../../../JainFirst/Unconditional/CompactCompositionFrames/ImageEnd.lean) by its differential preserves complementarity. This proves [nondegeneracy of that very image datum](../../../JainFirst/Unconditional/CompactCompositionFrames/Outgoing.lean). The time-dependent change of variables can include a shear. A product of rotations alone would give an insufficient hypothesis here.

## The frame and the tube

Fix any matched pair. Use the chart, original maps and preglue from [the compact error estimate](../compact-composition-error-ea58/README.md). [Straightening](../../../JainFirst/Unconditional/CompactCompositionFrames/Straighten.lean) moves the common chord to its initial value. Choose the [two certified transports](../../../JainFirst/Unconditional/CompactCompositionFrames/Transports.lean) once. On each exterior the spliced matrix is the corresponding translated transport times its end alignment. The central formula uses both transports on the very same map.

Return from the straightened coordinates using the [actual flow derivative](../../../JainFirst/Unconditional/CompactCompositionFrames/Tangent.lean). The ambient extension agrees on the sphere product, so its vertical derivative on each tangent vector is the derivative of the Hamiltonian diffeomorphism. The transported frame has compact range and bounded first derivatives. This realizes the [frame requirements](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1627-L1662) by smooth coordinate frames. They need not be orthonormal in the ambient metric. The images of the two compactified boundary arcs and a compact subset of each flattened boundary plane give [compact boundary sets](../../../JainFirst/Unconditional/CompactCompositionFrames/Trace.lean) in the exact branes. The uniform native tube uses these sets and the compact frame features.

For $T\ge4$ the sum of the three bounded lengths evaluated at $s+T,s,s-T$ encodes both translated windows. The second argument is the actual relative scale. [The exact coefficient identity](../../../JainFirst/Unconditional/CompactCompositionFrames/Perturbation.lean) permits evaluation at a fixed reference length with a rescaled argument. Both coefficients still agree with the selected relative equation on the full tube. The centres, translation parameters, original relative parameter and weight remain unchanged.

## The completed equation

[At each long neck](../../../JainFirst/Unconditional/CompactCompositionFrames/Family.lean) the retained equation acts on the original weighted completed strip space with the actual boundary trace planes. It takes values in $L^4$ on the open strip with the original restricted volume. The offset is the weighted framed residual of the very same preglue. The weight is $e^{\delta |s|}$. In particular both complete outer chord paths and both side constraints hold on the physical coordinate region. [The construction](../../../JainFirst/Unconditional/CompactCompositionFrames/Construct.lean) fixes the radius and the coefficient domain before the length, and the [identities](../../../JainFirst/Unconditional/CompactCompositionFrames/Selected.lean) give the value at zero and smoothness on that region.

The theorem constructs families on **every** matched pair without any finiteness hypothesis. [The bounds](../../../JainFirst/Unconditional/CompactCompositionFrames/Bounds.lean) use those same families. On a finite pair carrier one takes a common positive lower bound for the radii, an upper bound for the first derivatives and a single neck threshold. The rigid-carrier corollary uses the original fixed-state indices and the finiteness of the individual rigid fibres. No new proof of compact count finiteness is claimed here. The uniform inverse and coverage are later statements.

## Verification

Native run `1797118506579934000` checked 24 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/CompactCompositionFrames/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 873 declarations, including 630 private ones, and checks 83 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 49040996684, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/49040996684/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base adedcb14d6f7b0f9b839fa8ff27917dafd101961 \
  --contribution ci/lean/contributions/compact-composition-frames-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
