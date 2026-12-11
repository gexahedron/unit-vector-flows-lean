# Common right-inverse bound for one original moving endpoint

This isolated research candidate fills the common-norm gap in Moving5 for a single supplied original endpoint section. It contains three new implementation owners and four written public theorems. It has not been compiled, audited by an actual Lean environment, promoted to logical source paths, or activated.

## Result and quantifier order

After all original Moving5 data, the physical strip, the original weight `δ`, the literal trace planes, and the supplied certified section `C` have been fixed, the new corollary proves:

```text
Surjective C.linearization ∧
∃ M > 0, ∀ α, |α| ≤ δ →
  IsFredholm (D α) ∧
  ∃ Qα, (D α).comp Qα = id ∧ ‖Qα‖ ≤ M
```

Here `D α` is literally `stripJetOperator 0 planes 4 (stripDirectionalSymbol C.centreSymbol α)`; `planes` is the unchanged `cobordismFixedBoundaryTracePlanes j₀ j₁ v.map K.frame.frame h₀ h₁`. The entire original Moving5 premise and let block is copied exactly, apart from the new theorem name. There is no new inverse, bound, spectral, chart, or coefficient premise.

The bound may depend on the fixed original data, strip, weight, and supplied section. This does not assert a bound uniform across different strips or sections, continuous choice of right inverses, a reduced weight interval, or any cut, kernel, phase, or full gluing estimate.

## Proof

For a continuous operator family on a compact parameter set, choose one already known right inverse at each point. Continuity makes it an approximate right inverse on the open neighborhood where its composition defect is less than one half. Compactness supplies a finite subcover. The accepted production theorem `exists_rightInverse_of_approx_half` corrects the corresponding approximate inverse at every covered parameter, with norm at most twice the anchor inverse norm.

The common bound is `1 + ∑ i ∈ t, 2 * ‖Q i‖`. No division by an inverse norm appears. The proof also covers an empty parameter set and a zero-dimensional target.

For the native strip family, the exact production identity
`D α = D 0 - α • stripGrowingValueL 0 planes p`
gives operator-norm continuity with the completion and target fixed. The compact set is exactly `Icc (-δ) δ`, equivalent to the original `|α| ≤ δ` condition. Moving5 supplies each pointwise right inverse and Fredholm fact directly.

## Files and status

- `JainFirst/Analysis/CompactRightInverseBound.lean`: generic finite-cover theorem.
- `JainFirst/Native/StripAnalysis/StripDirectionalUniformRightInverse.lean`: affine continuity and fixed-interval uniformity.
- `JainFirst/Pairwise/NativeSelectedMovingEndpointUniformRightInverse.lean`: literal Moving5 corollary.
- `AUTHOR-REVIEW.md`: mathematical and inspected API review, with remaining validation obligations.
- `PRIMARY-INPUTS.json`: ten complete primary-file identities and scope of inspection.
- `PROVENANCE.json`: exact source identities, written declaration census, and antecedent-copy checks.

The parent is the exact compiled Moving5 proof `d79557c08144c0e9a3b114d245c3c787594a9e0e`. All additions are under this research directory. Existing source, controller, dependency, and evidence files are unchanged. The current retained-target build and original Moving5 build are untouched. A future contribution must include these three owners plus an exhaustive actual-origin audit and genuine fresh receipts before any compiler-acceptance claim.
