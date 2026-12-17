module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.WindowGradient
public import JainFirst.Unconditional.ContinuationEndWindowPassage.ZeroHamiltonian
public import JainFirst.Unconditional.EquationPassage.Gradient
import all JainFirst.StripCompactnessRescaling

/-! Pass local gradient estimates from relative balls to arbitrary compact
sets, then to the canonical complex source coordinates. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer Extraction.SmallEnergy StripCompactness

set_option autoImplicit false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {P : StripData form}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

/-- All derivatives are bounded on every compact punctured window of the
same sequence, including its finitely many early terms. -/
theorem shifted_gradient_bound_on_compacts {i : M → Y}
    (hi : ContMDiff I 𝓘(ℝ, Y) 2 i)
    {L₀ L₁ K : Set M} {δ C : ℝ}
    (hEstimate : LocalGradientEstimate P i L₀ L₁ K δ C) (hδ : 0 < δ) (hC : 0 ≤ C)
    {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
    {input output : ℕ → C(ChordInterval, M)}
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : ℕ → ℝ) (A : ℕ → Set ℝ)
    (hExact : ∀ n, (D n).ExactOnStripData P (A n))
    (hL₀ : ∀ n s, s ∈ A n → lower n (stripParameter s) = L₀)
    (hL₁ : ∀ n s, s ∈ A n → upper n (stripParameter s) = L₁)
    (hConf : ∀ n, MapsTo (stripMap (compactStripShift (a n) (u n).map)) closedStrip K)
    {S : Set R2} (hS : S ⊆ closedStrip)
    (hEn : ∀ z ∈ S, ∃ r > 0, ∀ᶠ n in atTop,
      (∀ q ∈ W z r, q.1 + a n ∈ A n) ∧
      (∫ q in W z r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ / 2) :
    ∀ Q, IsCompact Q → Q ⊆ S → ∃ B, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (i ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip z‖ ≤ B := by
  intro Q hQ hQS
  refine EquationPassage.exists_bound_forall_of_eventually ?_ fun n ↦ ?_
  · choose! r hr hE using hEn
    obtain ⟨t, ht⟩ := hQ.elim_finite_subcover (fun z : Q ↦ ball (z : R2) (r z / 2))
      (fun _ ↦ isOpen_ball)
      (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (half_pos (hr z (hQS hz)))⟩)
    have hloc : ∀ j : Q, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ W j (r j / 2),
        ‖fderivWithin ℝ (i ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip z‖ ≤ B := by
      intro j
      obtain ⟨B, _, hb⟩ := shifted_gradient_bound_near hEstimate hδ hC u a A
        hExact hL₀ hL₁ hConf (hr j (hQS j.2)) (hE j (hQS j.2))
      exact ⟨B,hb⟩
    choose b hb using hloc
    refine ⟨∑ j ∈ t, |b j|, ?_⟩
    filter_upwards [(Filter.eventually_all_finset t).2 fun j _ ↦ hb j] with n hn z hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 (ht hz)
    have hsum : |b j| ≤ ∑ k ∈ t, |b k| :=
      Finset.single_le_sum (f := fun k ↦ |b k|) (fun k _ ↦ abs_nonneg _) hj
    exact (hn j hj z ⟨hzj, hS (hQS hz)⟩).trans ((le_abs_self _).trans hsum)
  · have hf := contMDiffOn_iff_contDiffOn.1
      (hi.comp_contMDiffOn (((u n).compactStripShift_smooth (a n)).of_le (by simp)))
    exact hQ.exists_bound_of_continuousOn
      ((hf.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by norm_num)).mono (hQS.trans hS))

theorem shiftedComplexMap_gradient_le (i : M → Y)
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {z : ℂ} (hz : z ∈ complexStrip) :
    ‖fderivWithin ℝ (i ∘ shiftedComplexMap u a) complexStrip z‖ ≤
      ‖fderivWithin ℝ (i ∘ stripMap (compactStripShift a u.map)) closedStrip
        (Complex.equivRealProdCLM z)‖ := by
  have hpre : Complex.equivRealProdCLM ⁻¹' closedStrip = complexStrip := rfl
  have h := Complex.equivRealProdCLM.comp_right_fderivWithin
    (f := i ∘ stripMap (compactStripShift a u.map)) (s := closedStrip) (x := z)
    (by rw [hpre]; exact Extraction.uniqueDiffOn_complexStrip z hz)
  rw [hpre] at h
  change ‖fderivWithin ℝ ((i ∘ stripMap (compactStripShift a u.map)) ∘
    Complex.equivRealProdCLM) complexStrip z‖ ≤ _
  rw [h]
  calc _ ≤ _ * ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] R2)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ _ * 1 := mul_le_mul_of_nonneg_left EquationPassage.norm_equivRealProdCLM_le (norm_nonneg _)
    _ = _ := mul_one _

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_gradient_bound_on_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.shifted_gradient_bound_on_compacts
