# Surjectivity at positive neck length for the compact families

[Source 6e4dae905](https://github.com/gexahedron/unit-vector-flows-lean/commit/6e4dae9054579e2a71d88b0be66d81d369b91eb2) in [PR #358](https://github.com/gexahedron/unit-vector-flows-lean/pull/358) treats [the original action](https://github.com/gexahedron/unit-vector-flows-lean/blob/4b540b684a94ac0eef338d7ea35f4c507ce9f69c/blueprint/index.html#compact-comparisons--parameter-universal-onto) `compact-comparisons--parameter-universal-onto`.

## The derivative at the retained solution

Fix a proper stage, a replaced edge and one of the three based round trips. Use the actual ordered forward and reverse families Qf and Qr with their selected parameters bf and br. Write p₀ = (τ,c), with τ > 0. Keep the two full chords and the native strip u. The [compact local zero theorem](../../../JainFirst/Unconditional/RelativeContinuationFredholm/CompactLocalZeros.lean#L349) supplies the two auxiliary sphere cases with the original trace indices. Its [ordinary version](../../../JainFirst/Unconditional/RelativeContinuationFredholm/CompactLocalZeros.lean#L392) supplies the torus case, including the protected empty stage. These applications use the same common admissible weight δ. The middle datum B can be any of the prescribed intermediate members.

[positive_joint](../../../JainFirst/Unconditional/RelativeContinuationUniversal/CompactApplication.lean#L55) opens this conclusion once. It preserves the same embeddings, physical map, chart, section P, state derivative and fixed-c neck derivative. It appends surjectivity of the derivative of P.sectionMap at (0,p₀). In particular there is no need to identify the sections of two independently chosen charts.

## The permitted parameter column

Let d = relativeScale τ. The [parameter line](../../../JainFirst/Unconditional/RelativeContinuationUniversal/CompactActual.lean#L88) changes c by r d⁻¹ a with a in the original Hilbert space of Qf. The neck component is zero. The actual Hamiltonian changes by minus r times Qf.family.perturbation a, in the convention of perturbHamiltonian. The complex structure is fixed along the line. The proof uses d > 0 here.

[compact_parameter_readout](../../../JainFirst/Unconditional/RelativeContinuationUniversal/CompactActual.lean#L110) first proves differentiability of the full pointwise residual from the smooth zeroth coefficient on a neighbourhood. Its derivative in the stated direction is the actual Hamiltonian column in the original frame. The native section equality then supplies the weighted almost-everywhere formula for that same column. The open parameter ball admits the entire tangent space at each of its points. Only the derivative at p₀ is used.

## Spanning the original target

The structure of the forward perturbation family may differ from the structure of the round trip. [surjective_at_actual_structure](../../../JainFirst/Unconditional/RelativeContinuationUniversal/CompactStructure.lean#L64) transfers the test frame along the two complex structures in the Hamiltonian direction calculation. The interior tests and Fredholm state block use the actual datum. Continuity of the transferred frame allows the original density theorem to apply, and the frame identity returns the required direction in the actual target. The compact activation region is the entire manifold, so the nonempty source core works for every solution.

[compact_joint_surjective](../../../JainFirst/Unconditional/RelativeContinuationUniversal/CompactActual.lean#L146) takes a preimage (b,a) under the state block and this column. The preimage for the full derivative is (b,(0,d⁻¹ a)). The character, reference caps, and both endpoint data remain fixed. The zero neck requires the separate identity-face theorem.

## Verification

Native run `1797075987407249000` checked 4 owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Unconditional/RelativeContinuationUniversal/CompactPositiveAudit.lean) imports the fresh implementation. The [transcript](audit.txt) covers 97 declarations, including 86 private ones, and checks 5 required public signatures. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the inputs, compiler, outputs and logs, and matched every declaration to its implementation module. The [receipt](checked.json) contains the digests.

[Hosted run 48970435513, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48970435513/attempts/1) tracks the Linux replay. The evidence here uses the completed native checks.

Reproduce in an isolated checkout of the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base 4b540b684a94ac0eef338d7ea35f4c507ce9f69c \
  --contribution ci/lean/contributions/compact-positive-onto-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 2 --memory-mib 5500 --fresh
```
