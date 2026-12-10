# Independent source review of MovingFrameWeight

**Result: PASS for the six mathematical statements and the inspected production APIs. The source is UNCOMPILED; no fresh compiler or audit acceptance is claimed.**

Reviewed source: [MovingFrameWeight.lean at 539275f924986b461b6a4ae1562b9f63b859a9e5](https://github.com/gexahedron/unit-vector-flows-lean/blob/539275f924986b461b6a4ae1562b9f63b859a9e5/docs/research/continuation-readout-retention-6e96/moving-frame-weight-candidate/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/MovingFrameWeight.lean), SHA256 `d1bf0ef2f5b804f86a3e47fbeb85e6038ecb0f70dec8316fed366895dd5bbce8`, Git blob `49db7377eb2d11baaa83831d78bcd35b6bf610e5`, 8,046 bytes and 175 LF-delimited lines. I read the entire source and its scope/provenance records and verified the immutable source identity.

## Exact contract scope

All six explicit public declarations are theorems in `JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight`:

1. `variableFrame_weighted_defect_eq`
2. `norm_variableFrame_weighted_defect_le`
3. `smoothWeight_directional_fibre_defect_ae`
4. `norm_smoothWeight_directional_fibre_defect_ae`
5. `smoothWeight_sameWeight_fibre_defect_ae`
6. `norm_smoothWeight_directional_fibre_defect_le_of_distance`

There are no new explicit definitions in this owner. These source-written counts do not predict generated declarations or substitute for an actual-origin audit.

The ambient hypotheses are only a real normed additive group and real normed space. The algebraic identities permit an arbitrary frame field G. Its full raw-jet lift is the existing production `stripFibreJetField`; the proofs do not replace that lift by a constant frame or assume that G is close to the identity.

## Algebra and operator-norm estimate

The value component of the literal full jet is G(z) applied to the input value slot. Expanding the two weighted symbols therefore gives exactly

$$
(A-a\,\mathrm{value})\circ\mathrm{Jet}(G)
 -G\circ(N-b\,\mathrm{value})
 =
 \bigl(A\circ\mathrm{Jet}(G)-G\circ N\bigr)
 +(b-a)\,G\circ\mathrm{value}.
$$

The order of the maps and the sign b minus a are correct. Both source derivatives of G remain inside the original full-jet term. The proof changes only the visible value slot and then uses the scalar distributive identity.

The norm estimate keeps the entire unweighted defect as its first summand. It bounds the correction by `|b - a| * ‖G z‖`, using the norm of the value projection at most one and the continuous-linear-map composition inequality. The source uses `add_le_add` with an explicit reflexive first term, so it does not repeat the one-sided addition-lemma orientation problem observed in the earlier ordinary contribution.

I independently inspected the pinned Mathlib declarations at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: `ContinuousLinearMap.toNormedSpace` in `Mathlib/Analysis/Normed/Operator/Basic.lean`, `NormedSpace.toNormSMulClass` in `Mathlib/Analysis/Normed/Module/Basic.lean`, and `norm_smul` in `Mathlib/Analysis/Normed/MulAction.lean`. They supply the required scalar-norm identity for the real continuous linear maps here. No completeness or finite-dimensional premise is needed. A separate bounded reviewer reached the same conclusion.

## Production representatives and original weight

The smooth-weight representative theorem subtracts `stripWeightLogDerivative δ z.1` times the input value slot. The directional representative theorem subtracts the constant signed slope b times the same slot. Their production statements quantify over every jet outside one null set, which permits continuous-linear-map extensionality in the candidate.

The existing `measurePreserving_nativeStripShift shift` is literally the translation `z ↦ z + (shift, 0)` on the restricted open-strip measure. Pulling back the directional representative along that map gives exactly the shifted ordinary coefficient used in the new statement. This is a statement about the equation measure and representative fields; it asserts no isometry for the growing weighted source norm.

For the central comparison, both smooth slopes use the same original δ and the same source coordinate z. The scalar difference is therefore zero, with no restriction on the variable frame. The unweighted coefficient defect remains on the right-hand side; the theorem does not declare it to vanish.

For the ordinary estimate, the hypotheses require δ nonnegative, R positive, and, at every point of the chosen set U, distance at least R/4 and the corresponding signed slope. These imply a nonzero longitudinal coordinate. The original production bound
`|stripWeightLogDerivative δ s - signedSlope| ≤ δ / |s|^2`
then gives `δ / (R / 4)^2` using the positive denominator and the stated distance hypothesis. Multiplication by the nonnegative original frame norm preserves the inequality.

The result is an almost-everywhere pointwise estimate, conditional on membership in U. It does not add measurability, smoothness or a uniform bound for an arbitrary G. Converting this pointwise correction to a uniform operator estimate still requires the actual geometric frame bounds and the retained unweighted defect estimate.

## Bound inputs

The recorded production snapshot is `823065e09d10b0251c770b0f399ce9424fd15f50`. The four recorded production input hashes were checked:

| Input | SHA256 |
| --- | --- |
| `JainFirst/Native/StripAnalysis/StripSmoothWeightSplice.lean` | `813115e12820c9bf0be5850f2691661a7f8afac186b9ebacd83419a895dad48c` |
| `JainFirst/Native/StripAnalysis/StripFibreSpliceOperator.lean` | `f5448b96a815a6c8070811411aa0e3d7760a8c0192325b789c6b0dd2aec80ea5` |
| `JainFirst/Native/BlockF2FibreFieldTransport.lean` | `1c3927e701d025527b8e21616ed8c455a6b06fdae729f19739b0bef98541c02c` |
| `JainFirst/Native/BlockF2WeightGauge.lean` | `a79358d0a9bbb45e59c41417e550f826b61971c4242a09131fbb0ab5034e4df4` |

I also read the literal representative and measure-preservation declarations through the production public import chain in `StripDirectionalGauge.lean` and `StripSourceTranslation.lean` at that immutable snapshot. The full jet is exposed through `StripFibreSpliceOperator`, `FibrePartition`, and `BlockF2FibreFieldTransport`. No concrete visibility or inspected API blocker was found.

## Present limit

This owner supplies a faithful weight-correction identity and bound for the actual full variable-frame jet. It supplies no boundary-compatible frame construction, unweighted geometric covariance estimate, completed comparison map, component inverse, or sliced inverse. The source remains outside the prospective ordinary-comparison audit and active production manifests. The larger action remains Open.

No Lean/Lake execution, source modification, cache mutation, CI launch, or binary replay was performed for this review. A later exact-source build and actual full-contract audit are still required.
