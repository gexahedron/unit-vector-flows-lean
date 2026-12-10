# Independent review: small original mass at an unrepresented attachment

Date: 2026-12-10. Source-contract review for PR #245 / claim #242.

Reviewed source: `JainFirst/Unconditional/ContinuationLevelClass/OriginalNoAtomSmallMass.lean`.
Exact extended-source blob: `5498ed5d0908e712ab29b15cc238d4b97414f59f` (249 lines).

**Mathematical contract review passes. Compilation remains pending.**
The full class-conservation action remains **Open**.

The entire generic lemma/theorem block was compared with the earlier 114-line draft `7a2f3c3fe6fb12121f5df628a482528a778dc66c`; its statements and proof bodies are unchanged. The extension adds actual signed-density control and a concrete original-packing corollary.

This note supersedes the earlier generic-only review `42f433a7e77a2db5b0178fca226ce0598df11f6c` for acceptance of this extended source.

## 1. Public results and exact scope

The two generic heads remain:

- `ContinuationLevelClass.eventually_small_ball_integral_of_no_subsequence_atom`;
- `ContinuationLevelClass.eventually_small_relative_closed_ball_integral_of_no_subsequence_atom`.

The new concrete head is:

```lean
ContinuationBubbles.frozen_actual_small_relative_closed_ball_mass_of_no_old_descendant
```

It takes the actual original packing `P`, frozen payload `Q`, seed-retention certificate `R`, actual-map maximum `hMax`, actual-map certificate `hActual`, parent index, and exact stored point `site ∈ P.attachment parent`.

Its analytic inputs are the same original graph, embeddings/readout, closed Lagrangian traces, terminal disc closure, confinement, and eventual energy bound used by `frozen_actual_old_descendant_of_original_parent_atom`. A textual comparison confirmed that the shared hypothesis block is identical after removing that atom theorem's supplied initial-selector line.

The new geometric premise is precisely the original-clock absence of a represented smaller descendant:

```lean
¬ ∃ child : Fin N, child ≠ parent ∧
  Tendsto (fun n ↦
    (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
    atTop (𝓝 site) ∧
  Tendsto (fun n ↦ P.scale child n/P.scale parent n)
    atTop (𝓝 0)
```

For any supplied `S : Set ℂ`, the conclusion is

```lean
∀ θ > 0, ∃ r > 0, ∀ᶠ n in atTop,
  (∫ z in S ∩ closedBall site r,
    affineDensityPullback (P.center parent n) (P.scale parent n)
      (continuationBubbleComplexDensity (u (P.subsequence n))) z) < θ
```

The density, signed scale, physical center, and original packing clock are unchanged. There is no puncture or secondary exceptional set deleted from the relative closed ball.

No no-atom condition, local integrability condition, residual fence, or neighborhood-smallness conclusion is added as an input to this concrete corollary: the proof derives the first two, does not use a residual fence, and proves the last.

## 2. The generic strict diagonal has the correct quantifiers

For a fixed `θ > 0`, failure of an eventually small mass on every positive radius says that every positive radius is frequently charged by at least `θ`.

The private lemma chooses strictly increasing indices recursively, charging the `k`th selected density at radius `1/(k+1)`. The choice intersects the frequent-charge event with the event of being larger than the preceding index.

For each fixed `r > 0`, those diagonal radii are eventually smaller than `r`. Monotonicity then supplies eventual charge at that radius along the same strict selector. This contradicts

```lean
∀ ρ, StrictMono ρ → ∀ η > 0,
  ¬ (∀ r > 0, ∀ᶠ n in atTop, η ≤ mass (ρ n) r)
```

with `η = θ`.

The selector is common to all fixed radii, while the eventual index may depend on the radius. The proof does not interchange those quantifiers or claim a single uniform eventual index.

The output of this contrapositive is an eventually small radius on the original sequence. The selector used internally for contradiction does not occur in the conclusion.

## 3. Integral monotonicity and the full relative closed ball

Mathlib's exact `setIntegral_mono_set` requires integrability on the larger set, a.e. nonnegativity there, and a.e. inclusion of the smaller set. The generic density proof supplies all three.

This matters for real Bochner integrals: nonnegativity alone would not justify monotonicity if the larger-set integral were undefined through nonintegrability. The source correctly makes local integrability explicit in the generic interface.

The relative closed-ball theorem first obtains an open ball of radius `r > 0`, then chooses `r/2` and uses

```lean
S ∩ closedBall q (r/2) ⊆ ball q r
```

The imported monotonicity theorem does not require an additional measurable-`S` premise for this use. The full relative closed ball, including its center, is bounded by the small open-ball integral.

Choosing the closed half-plane as `S` therefore gives a whole boundary half-ball test. No claim is made that an equal-radius closed ball is contained in the corresponding open ball.

## 4. The actual signed density is integrable at every original index

The new private helper `original_signed_parent_density_control` proves both integrability and pointwise nonnegativity of

```lean
affineDensityPullback c r (continuationBubbleComplexDensity u)
```

for every real `r`, not only for an eventual nonzero tail.

The definition is exactly

```lean
r^2 * continuationBubbleComplexDensity u (planeRescale c r z)
```

The checked cases are:

| Scale | Integrability proof |
| --- | --- |
| `r = 0` | The squared Jacobian factor makes the weighted density identically zero. The proof uses integrability of the zero function, so it does not demand integrability of a nonzero constant on the whole plane. |
| `r ≠ 0` | Translate the globally integrable original density by `Homeomorph.addLeft c`, using measure preservation and its measurable embedding; compose with the nonzero real scalar multiplication using `Integrable.comp_smul`; multiply by the constant `r²`. |

For complex Lebesgue measure, the finite-dimensional real Haar-measure instances required by `Integrable.comp_smul` are the standard ones. That theorem requires nonzero real scale and admits negative scale. It does not impose positivity.

Nonnegativity follows from `sq_nonneg r` and the existing pointwise `continuationBubbleComplexDensity_nonneg`. The two existing raw-density facts are read directly from `InteriorNativeReadout`.

Consequently the concrete corollary obtains global integrability of every original density, and hence integrability on every ball. It needs no new selector merely to discard zero scales.

## 5. The atom theorem supplies the exact no-atom premise

The concrete proof defines the sequence `f n` to be the original signed parent pullback in the displayed conclusion. For an arbitrary strict `ρ`, positive `η`, and proposed atom for `f (ρ n)`, it calls the reviewed final atom theorem

```lean
frozen_actual_old_descendant_of_original_parent_atom
```

with the original `gap, Q, R, hMax, hActual`, the same parent and site, and that exact `ρ`.

Unfolding the local definition of `f` gives exactly the atom theorem's input: parent center and signed scale evaluated at `ρ n`, and original map `u (P.subsequence (ρ n))`.

The atom theorem concludes an old descendant with limits on the original packing clock. This is precisely what `hNoDescendant` excludes. Thus the proof does not confuse absence on the original clock with absence of arbitrary new subsequence limits; that promotion was already proved in the atom/geometry pipeline.

The no-atom condition is established for every strict selector, which is essential for the generic diagonal. It is not supplied for only one selected subsequence.

## 6. What this closes and what remains

This source now proves eventual small mass on an entire original relative closed ball at an attachment with no represented smaller descendant, under the explicit actual graph/terminal contracts. It discharges the measure-theoretic and signed-density adapters needed to use the original atom-exclusion result.

The no-descendant premise concerns geometric ancestry among the actual old charts. Absence of a recorded direct child in an arbitrary weak forest does not automatically imply it. A later direct-child application must retain the actual nearest-parent certificate.

The theorem does not yet conclude image control, convergence to a filled value, or regularity. Those require applying the corresponding original small-energy estimate and the actual filled-map continuity/readback statements.

It also does not control neighborhoods of points with represented children after their cores are removed, or establish compatible caps, junction class cancellation, finite forest class additivity, or the separate collar/index comparison. The full action remains open.

No new paper inconsistency is indicated. The theorem supplies a concrete part of the bubble-compactness bookkeeping rather than imposing minimality on arbitrary auxiliary exception lists.

No further concrete syntax or unused-instance issue was identified by static review. Compilation, lint acceptance, and the expected axiom guards remain to be verified by the standard build.

## Source fingerprints

| Source | Exact blob hash |
| --- | --- |
| Extended `OriginalNoAtomSmallMass.lean` | `5498ed5d0908e712ab29b15cc238d4b97414f59f` |
| `OriginalMaximalAttachmentAtom.lean` | `939e8e4a8081c8faebf4b0d6b86044edddbc9079` |
| `ContinuationBubbles/InteriorNativeReadout.lean` | `5c046358d41e44020af65429ba213256f4e3776a` |
| `ContinuationBubbles/DescendantWindows.lean` | `50d427785a45499d3cac1500dd13a6a4658c193e` |
| Mathlib `MeasureTheory/Integral/Bochner/Set.lean` | `1b77713ff38432c240a894ccbdd8de66f98758cd` |
| Mathlib `Analysis/SpecificLimits/Basic.lean` | `a682659ad3313ab3fca538be54ccc6c2c5db6093` |
| Mathlib `MeasureTheory/Measure/Haar/NormedSpace.lean` | `28e206e65d14f4fc9a91b8a8e95e0dcd00855d90` |
| Mathlib `MeasureTheory/Function/L1Space/Integrable.lean` | `e0a7e22eb62b848e6ea65ef1e0fd4cc165b56e5e` |
| Mathlib `MeasureTheory/Group/Measure.lean` | `54e8b7c49ae746745212fc8d25cfdf43ccf94616` |

The repository source hashes were fetched or checked directly; Mathlib hashes bind the exact prepared dependency files read during review. The atom theorem has its separate source-bound review `0e8cc336a85755351f44082b15e152e28a336d78`.
