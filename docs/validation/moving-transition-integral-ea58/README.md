# The moving correction on completed homotopy levels

[Source 579493459](https://github.com/gexahedron/unit-vector-flows-lean/commit/57949345971adbecafa786666d4db57a19e034ba) in [PR #377](https://github.com/gexahedron/unit-vector-flows-lean/pull/377) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/6a86102801ae3fb717c812b29253f4543c949e2d/blueprint/index.html#continuation-homotopies--moving-transition-integral) `continuation-homotopies--moving-transition-integral`.

## Statement and selected witnesses

[The graph theorem](../../../JainFirst/Unconditional/MovingTransitionIntegral/Graph.lean) fixes the same retained base, complete input and output chords, opposite comparison families, members and relative parameter pair for the entire sequence. The actual lower track and fixed upper brane occur in the native source strips. Their planar projection uses the real and imaginary parts of the original complex coordinate. Both profiles come from the buffered test window, in outgoing and incoming order. Uniform confinement follows from the original moving geometry at every nonnegative neck.

Apply [OnExtraction](../../../JainFirst/Unconditional/MovingTransitionIntegral/Application.lean) to the given completed, ordered extraction. Use its own full paths and maps throughout. The path at the last end is the input and the path at the first end is the output. Each internal path is literally shared by the adjacent strips. The argument works for arbitrary such strips, hence also for the stated fixed state indices −1 and 0, with all selected weights, caps and characters undisturbed. No replacement subsequence or choice of representatives occurs.

## Signed correction

Use [collaredArea](../../../JainFirst/Floer/FixedTransitionLimit.lean) throughout, including on the autonomous levels. Its lower collar is relative to the outgoing reference graph. On each strip the difference of energy and this area equals the positive end value minus the negative end value plus the boundary integral of the clock derivative times the primitive, minus the interior curvature integral.

The end value is the Hamiltonian integral along the full chord minus its clock times the primitive at the lower endpoint. In particular a constant clock of one still contributes a primitive difference. [The chain identity](../../../JainFirst/Unconditional/MovingTransitionIntegral/Chain.lean) cancels adjacent end values with that term intact. The remaining two integrals vanish on autonomous levels. At infinite neck the clock label switches exactly at the two distinguished levels and has the opposite graph value at all intermediate chords.

## Convergence on the prescribed windows

At finite neck the compact set consisting of all neck values and their limit is bounded. Enlarge the bound by one for the original cylindrical ends. Both integrands vanish outside this one interval in the longitudinal variable. The limiting datum is the translated family with the same relative pair at the limiting neck, including zero.

At infinite neck the gate is eventually one. [Exact splitting](../../../JainFirst/Unconditional/MovingTransitionIntegral/Split.lean) transfers the translated curvature and clock derivative onto the map, at shifts −T and T in that order. The first window has the original direction, the second the reverse. In each the affine coefficient is the original relative scale and tends to zero, giving the retained one-way member.

[The window argument](../../../JainFirst/Unconditional/MovingTransitionIntegral/Window.lean) bounds the two scalar integrands on compact sets by joint continuity. Each finite exceptional set has zero planar measure. Its projection to the length coordinate has zero one-dimensional measure, which also handles concentration on the lower edge. Pointwise convergence off these sets suffices, so the completed maps from the extraction can be used without knowing their values at exceptional points. The proof uses neither energy equality, equality of classes nor exclusion of concentration.

## Verification

Native run `1797093707330569000` checked 12 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/MovingTransitionIntegral/Audit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 166 declarations, including 114 private ones, and checks 42 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48999154869, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48999154869/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 6a86102801ae3fb717c812b29253f4543c949e2d \
  --contribution ci/lean/contributions/moving-transition-integral-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 3 --memory-mib 5800 --fresh
```
