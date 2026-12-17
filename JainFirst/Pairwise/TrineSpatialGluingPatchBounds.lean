module

public import JainFirst.Pairwise.TrineSpatialGluingFibreRadius

/-!
# Uniform patch bounds with a nonconstant stationary frame

Compact finite-feature regularity bounds the actual central Jacobian,
its inverse and both first derivatives. The limiting frame need not be
the identity, and its time derivative need not vanish.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.TrineGluing

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Endo" => E →L[ℝ] E
local notation "Point" => ℝ × ℝ

/-- Compact invertible finite frames have one open neighbourhood with
uniform bounds on their actual values, inverse values and first jets. -/
theorem exists_compact_patchFrame_bounds (A : Z → Endo) {K U : Set Z}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hA : ContDiffOn ℝ ∞ A U) (hInv : ∀ q ∈ K, (A q).IsInvertible) :
    ∃ (W : Set Z) (M : ℝ), IsOpen W ∧ K ⊆ W ∧ W ⊆ U ∧ 0 < M ∧
      ContDiffOn ℝ ∞ A W ∧ ContDiffOn ℝ ∞ (fun q ↦ (A q).inverse) W ∧
      ∀ q ∈ W, (A q).IsInvertible ∧ ‖A q‖ ≤ M ∧
        ‖(A q).inverse‖ ≤ M ∧ ‖fderiv ℝ A q‖ ≤ M ∧
        ‖fderiv ℝ (fun p ↦ (A p).inverse) q‖ ≤ M := by
  let V := U ∩ A ⁻¹' {L : Endo | L.IsInvertible}
  have hV : IsOpen V := hA.continuousOn.isOpen_inter_preimage hU
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hKV : K ⊆ V := fun q hq ↦ ⟨hKU hq,hInv q hq⟩
  have hAV : ContDiffOn ℝ ∞ A V := hA.mono inter_subset_left
  have hIV : ContDiffOn ℝ ∞ (fun q ↦ (A q).inverse) V :=
    hAV.clm_inverse (fun _ hq ↦ hq.2)
  let f (q : Z) := ‖A q‖+‖(A q).inverse‖+‖fderiv ℝ A q‖+
    ‖fderiv ℝ (fun p ↦ (A p).inverse) q‖
  have hf : ContinuousOn f V := ((hAV.continuousOn.norm.add hIV.continuousOn.norm).add
    (hAV.continuousOn_fderiv_of_isOpen hV (by simp)).norm).add
      (hIV.continuousOn_fderiv_of_isOpen hV (by simp)).norm
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn (hf.mono hKV)).bddAbove
  let M := max 1 (C+1)
  let W := V ∩ f ⁻¹' Iio M
  have hW : IsOpen W := hf.isOpen_inter_preimage hV isOpen_Iio
  have hKW : K ⊆ W := by
    intro q hq
    refine ⟨hKV hq,?_⟩
    exact (hC ⟨q,hq,rfl⟩).trans_lt ((lt_add_one C).trans_le (le_max_right _ _))
  refine ⟨W,M,hW,hKW,(inter_subset_left.trans inter_subset_left),
    zero_lt_one.trans_le (le_max_left _ _),hAV.mono inter_subset_left,
    hIV.mono inter_subset_left,?_⟩
  intro q hq
  have hn : ‖A q‖+‖(A q).inverse‖+‖fderiv ℝ A q‖+
      ‖fderiv ℝ (fun p ↦ (A p).inverse) q‖ < M := hq.2
  have h₀ := norm_nonneg (A q)
  have h₁ := norm_nonneg (A q).inverse
  have h₂ := norm_nonneg (fderiv ℝ A q)
  have h₃ := norm_nonneg (fderiv ℝ (fun p ↦ (A p).inverse) q)
  exact ⟨hq.1.2,by linarith,by linarith,by linarith,by linarith⟩

omit [CompleteSpace E] in

/-- A bounded actual feature derivative converts the finite-frame bounds
to the physical longitudinal/transverse first-jet bounds. -/
theorem patchFrame_composition_bounds (A : Z → Endo) (q : Point → Z)
    (J : Point → Endo) {z : Point} {M C : ℝ}
    (hM : 0 ≤ M)
    (hA : DifferentiableAt ℝ A (q z))
    (hI : DifferentiableAt ℝ (fun p ↦ (A p).inverse) (q z))
    (hq : DifferentiableAt ℝ q z) (hEq : J =ᶠ[𝓝 z] A ∘ q)
    (hv : ‖A (q z)‖ ≤ M) (hi : ‖(A (q z)).inverse‖ ≤ M)
    (hd : ‖fderiv ℝ A (q z)‖ ≤ M)
    (hdi : ‖fderiv ℝ (fun p ↦ (A p).inverse) (q z)‖ ≤ M)
    (hqd : ‖fderiv ℝ q z‖ ≤ C) :
    ‖J z‖ ≤ M ∧ ‖(J z).inverse‖ ≤ M ∧ ‖fderiv ℝ J z‖ ≤ M*C ∧
      ‖fderiv ℝ (fun p ↦ (J p).inverse) z‖ ≤ M*C := by
  have hAt : J z = A (q z) := hEq.eq_of_nhds
  have hInvEq : (fun p ↦ (J p).inverse) =ᶠ[𝓝 z] fun p ↦ (A (q p)).inverse :=
    hEq.mono fun p hp ↦ congrArg ContinuousLinearMap.inverse hp
  refine ⟨by simpa only [hAt] using hv,by simpa only [hAt] using hi,?_,?_⟩
  · rw [hEq.fderiv_eq,fderiv_comp z hA hq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hd hqd (norm_nonneg _) hM)
  · rw [hInvEq.fderiv_eq,show (fun p ↦ (A (q p)).inverse) =
      (fun p ↦ (A p).inverse) ∘ q from rfl,fderiv_comp z hI hq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hdi hqd (norm_nonneg _) hM)

end JainFirst.Pairwise.TrineAmbient.TrineGluing
