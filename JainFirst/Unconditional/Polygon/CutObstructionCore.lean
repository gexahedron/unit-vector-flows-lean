module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Analysis.Fredholm.Proper

/-!
# A Fredholm derivative admits no invisible singular curve of zeros

Let `N : B → F` vanish at `0` and be differentiable there with Fredholm derivative `L`.
Suppose a family of continuous linear "visibility" maps jointly separates points of `B`.
Then there is no sequence of nonzero zeros of `N` tending to `0` whose visibility readings
are `o(‖b‖)`: the normalized zeros are approximate kernel vectors, a Fredholm operator forces
a convergent subsequence, and its unit limit would be an invisible nonzero vector.

This is the functional-analytic core of the output-angle-cut obstruction for V4 operator
charts (`CutObstruction.lean`).
-/

public noncomputable section

open Filter Function Set Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon

variable {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- No singular curve of zeros with negligible visible motion exists at a point where the
derivative is Fredholm and the visibility maps separate points. -/
theorem false_of_fredholm_invisible_zeros
    {N : B → F} {L : B →L[ℝ] F} (hN : HasFDerivAt N L 0) (hN0 : N 0 = 0)
    (hL : L.IsFredholm)
    {ι : Type} {W : ι → Type} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    (Vis : ∀ i, B →L[ℝ] W i) (hVis : ∀ b, (∀ i, Vis i b = 0) → b = 0)
    (b : ℕ → B) (hb0 : ∀ k, b k ≠ 0) (hbt : Tendsto b atTop (𝓝 0))
    (hNb : ∀ k, N (b k) = 0)
    (hV : ∀ i, Tendsto (fun k ↦ ‖b k‖⁻¹ • Vis i (b k)) atTop (𝓝 0)) : False := by
  set v : ℕ → B := fun k ↦ ‖b k‖⁻¹ • b k with hv
  have hnorm : ∀ k, ‖v k‖ = 1 := fun k ↦ by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hb0 k))]
  -- The normalized zeros are approximate kernel vectors.
  have hLv : Tendsto (fun k ↦ L (v k)) atTop (𝓝 0) := by
    have ho := hN.isLittleO.comp_tendsto hbt
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.1 (ho.def (half_pos hε))
    refine ⟨K, fun k hk ↦ ?_⟩
    have h := hK k hk
    simp only [comp_apply, hNb, hN0, sub_zero, zero_sub, norm_neg] at h
    rw [dist_zero_right, hv, map_smul, norm_smul, norm_inv, norm_norm]
    have hbpos : 0 < ‖b k‖ := norm_pos_iff.2 (hb0 k)
    calc ‖b k‖⁻¹ * ‖L (b k)‖ ≤ ‖b k‖⁻¹ * (ε / 2 * ‖b k‖) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hbdd : Bornology.IsBounded (range v) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp [hnorm k]
  obtain ⟨a, φ, hφ, ha⟩ := ContinuousLinearMap.tendsto_subseq_of_isBounded
    hL.isClosed_range hL.finite_ker hL.closedComplemented_ker hbdd hLv
  have ha1 : ‖a‖ = 1 := by
    have h := (continuous_norm.tendsto a).comp ha
    simp only [comp_def, hnorm] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  have hVa : ∀ i, Vis i a = 0 := by
    intro i
    have h₁ : Tendsto (fun k ↦ Vis i (v (φ k))) atTop (𝓝 (Vis i a)) :=
      ((Vis i).continuous.tendsto a).comp ha
    have h₂ : Tendsto (fun k ↦ Vis i (v (φ k))) atTop (𝓝 0) := by
      have := (hV i).comp hφ.tendsto_atTop
      simpa only [comp_def, hv, map_smul] using this
    exact tendsto_nhds_unique h₁ h₂
  have h0 := hVis a hVa
  rw [h0, norm_zero] at ha1
  exact zero_ne_one ha1

end JainFirst.Unconditional.Polygon
