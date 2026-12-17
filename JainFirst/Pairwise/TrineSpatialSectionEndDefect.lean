module

public import JainFirst.Pairwise.TrineSpatialSectionPlateauBounds
public import JainFirst.Pairwise.TrineSpatialSectionHeterogeneousGauge
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound

/-! The exact reverse gauge correction with nonzero native limiting potentials. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripOpen_ae stripClosed_mem_nhds uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3700000

local notation "Point" => (ℝ × ℝ)
local notation "K" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "Interior" => Ioo (0 : ℝ) 1
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

private theorem exists_trineSpatial_expBound_of_tails
    {W : Type*} [NormedAddCommGroup W]
    (F : Point → W) (hF : ContinuousOn F K) {κ : ℝ} (hκ : 0 < κ)
    (hT : ∀ (out : Bool), ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Interior,
      ‖F (s,t)‖ ≤ N * Real.exp (-κ * |s|)) :
    ∃ B ≥ 0, ∀ z ∈ Floer.openStrip, ‖F z‖ ≤ B * Real.exp (-κ * |z.1|) := by
  obtain ⟨L,_,hL⟩ := hT true
  obtain ⟨R,_,hR⟩ := hT false
  obtain ⟨a,ha⟩ := eventually_atBot.1 hL
  obtain ⟨b,hb⟩ := eventually_atTop.1 hR
  let M := max |a| |b|
  let C : Set Point := Icc a b ×ˢ Width
  obtain ⟨N,hN⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact C).exists_bound_of_continuousOn
    (hF.mono fun _ hz ↦ hz.2)
  let D := max N 0
  let B := max (max L R) (D * Real.exp (κ * M))
  have hD : 0 ≤ D := le_max_right N 0
  refine ⟨B, (mul_nonneg hD (Real.exp_nonneg _)).trans (le_max_right _ _), ?_⟩
  rintro ⟨s,t⟩ ht
  change ‖F (s,t)‖ ≤ B * Real.exp (-κ * |s|)
  by_cases hs : s ≤ a
  · exact (ha s hs t ht).trans (mul_le_mul_of_nonneg_right
      ((le_max_left L R).trans (le_max_left _ _)) (Real.exp_nonneg _))
  by_cases hs' : b ≤ s
  · exact (hb s hs' t ht).trans (mul_le_mul_of_nonneg_right
      ((le_max_right L R).trans (le_max_left _ _)) (Real.exp_nonneg _))
  have hM : |s| ≤ M := by
    refine abs_le.2 ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans (le_of_not_ge hs))
    · exact (le_of_not_ge hs').trans ((le_abs_self b).trans (le_max_right |a| |b|))
  have hρ : Real.exp (-κ * M) ≤ Real.exp (-κ * |s|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hM (neg_nonpos.mpr hκ.le))
  calc
    ‖F (s,t)‖ ≤ D := (hN (s,t) ⟨⟨le_of_not_ge hs, le_of_not_ge hs'⟩,
      Ioo_subset_Icc_self ht⟩).trans (le_max_left _ _)
    _ = (D * Real.exp (κ * M)) * Real.exp (-κ * M) := by
      rw [mul_assoc, ← Real.exp_add, show κ * M + -κ * M = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ (D * Real.exp (κ * M)) * Real.exp (-κ * |s|) :=
      mul_le_mul_of_nonneg_left hρ (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace V]

local notation "Op" X:max Y:max => (X →L[ℝ] Y)

/-- Smoothness of the genuine inverse as a bounded-operator family. -/
theorem contDiffOn_trineSpatial_inverseGauge {A : Point → V ≃L[ℝ] W}
    (hA : ContDiffOn ℝ ∞ (fun z ↦ (A z).toContinuousLinearMap) K) :
    ContDiffOn ℝ ∞ (fun z ↦ (A z).symm.toContinuousLinearMap) K := by
  have he : (fun z ↦ (A z).symm.toContinuousLinearMap) = fun z ↦ ((A z).toContinuousLinearMap).inverse :=
    funext fun z ↦ (ContinuousLinearMap.inverse_equiv (A z)).symm
  rw [he]
  exact hA.clm_inverse fun _ _ ↦ ContinuousLinearMap.isInvertible_equiv

/-- Smoothness of the true inverse transverse end path. -/
theorem contDiff_trineSpatial_inverseEnd {E : ℝ → V ≃L[ℝ] W}
    (hE : ContDiff ℝ ∞ (fun t ↦ (E t).toContinuousLinearMap)) :
    ContDiff ℝ ∞ (fun z ↦ (E z).symm.toContinuousLinearMap) := by
  have he : (fun z ↦ (E z).symm.toContinuousLinearMap) = fun z ↦ ((E z).toContinuousLinearMap).inverse :=
    funext fun z ↦ (ContinuousLinearMap.inverse_equiv (E z)).symm
  rw [he, ← contDiffOn_univ]
  exact hE.contDiffOn.clm_inverse fun _ _ ↦ ContinuousLinearMap.isInvertible_equiv

/-- Setting the normalized zeroth term to zero leaves an exponentially
decaying reverse defect, provided the actual time gauge cancels the exact
limiting native potential. No decay of the original potential itself is used. -/
theorem exists_trineSpatial_reverseGaugeDefectBound
    (J S : Point → Op V V) (J₁ : Op W W)
    (A : Point → V ≃L[ℝ] W) (E : Bool → ℝ → V ≃L[ℝ] W)
    (hA : ContDiffOn ℝ ∞ (fun z ↦ (A z).toContinuousLinearMap) K)
    (hE : ∀ out, ContDiff ℝ ∞ (fun t ↦ (E out t).toContinuousLinearMap))
    (hEnd : ∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Width, A (s,t) = E out t)
    (hJ : ContinuousOn J K) (hS : ContinuousOn S K)
    (hJi : ∀ z ∈ K, ∀ v, A z (J z v) = J₁ (A z v))
    (Slimit : Bool → ℝ → Op V V)
    (hCancel : ∀ (out : Bool) t, t ∈ Interior →
      (E out t).toContinuousLinearMap.comp (Slimit out t) =
        J₁.comp (fderiv ℝ (fun r ↦ (E out r).toContinuousLinearMap) t 1))
    {κ : ℝ} (hκ : 0 < κ)
    (hDecay : ∀ (out : Bool), ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖S (s,t) - Slimit out t‖ ≤ N * Real.exp (-κ * |s|)) :
    ∃ C ≥ 0, MemLp (stripTypedFibreCRCorrection (fun z ↦ (A z).symm.toContinuousLinearMap) J 0 S) ∞ μ ∧
      ∀ᵐ z ∂μ, ‖stripTypedFibreCRCorrection (fun z ↦ (A z).symm.toContinuousLinearMap) J 0 S z‖ ≤ C * Real.exp (-κ * |z.1|) := by
  let B₀ : Point → Op W V := fun z ↦ (A z).symm.toContinuousLinearMap
  let E₀ : Bool → ℝ → Op W V := fun out t ↦ (E out t).symm.toContinuousLinearMap
  let C (z : Point) : Op W V := (S z).comp (B₀ z) + fderivWithin ℝ B₀ K z (1,0) +
    (J z).comp (fderivWithin ℝ B₀ K z (0,1))
  have hB := contDiffOn_trineSpatial_inverseGauge hA
  have hEs (out : Bool) : ContDiff ℝ 1 (E₀ out) :=
    (contDiff_trineSpatial_inverseEnd (hE out)).of_le (by simp)
  have hBEnd (out : Bool) : ∀ᶠ s in tail out, ∀ t ∈ Width, B₀ (s,t) = E₀ out t :=
    (hEnd out).mono fun _ hs t ht ↦ congrArg (fun e : V ≃L[ℝ] W ↦ e.symm.toContinuousLinearMap) (hs t ht)
  have hB₁ : ContDiffOn ℝ 1 B₀ K := hB.of_le (by simp)
  obtain ⟨M,hM,hMB⟩ := exists_trineSpatial_plateauUniformBound B₀ hB₁ E₀ hEs hBEnd
  have hD := hB₁.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl
  have hC : ContinuousOn C K := ((hS.clm_comp hB.continuousOn).add
    (hD.clm_apply continuousOn_const)).add (hJ.clm_comp (hD.clm_apply continuousOn_const))
  have hTail (out : Bool) : ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Interior,
      ‖C (s,t)‖ ≤ N * Real.exp (-κ * |s|) := by
    obtain ⟨N,hN,hTail⟩ := hDecay out
    refine ⟨N * M, mul_nonneg hN hM, ?_⟩
    filter_upwards [hTail, hEnd out,
      eventually_trineSpatial_plateauDeriv B₀ E₀ hEs hBEnd out] with s hSexp hAend hBjet
    intro t ht
    let z : Point := (s,t)
    have htz : z ∈ K := Ioo_subset_Icc_self ht
    have hEa : A z = E out t := hAend t htz
    obtain ⟨hBv,hBd⟩ := hBjet t htz
    have hBInv : E₀ out = fun r ↦ ((E out r).toContinuousLinearMap).inverse :=
      funext fun r ↦ (ContinuousLinearMap.inverse_equiv (E out r)).symm
    let Z : Op V W := fderiv ℝ (fun r ↦ (E out r).toContinuousLinearMap) t 1
    have hZ : fderiv ℝ (E₀ out) t 1 = -((E₀ out t).comp (Z.comp (E₀ out t))) := by
      rw [hBInv]
      simpa only [ContinuousLinearMap.inverse_equiv] using
        (((hE out).differentiable (by simp) t).fderiv_clm_inverse
          (ContinuousLinearMap.isInvertible_equiv (f := E out t)) (1 : ℝ))
    have hJinv (v : W) : J z (E₀ out t v) = E₀ out t (J₁ v) := by
      apply (E out t).injective
      have hh := hJi z htz ((E out t).symm v)
      rw [hEa, ContinuousLinearEquiv.apply_symm_apply] at hh
      rw [show (E out t) (E₀ out t (J₁ v)) = J₁ v from (E out t).apply_symm_apply _]
      exact hh
    have hoff (v : W) : E₀ out t (J₁ (Z (E₀ out t v))) = Slimit out t (E₀ out t v) := by
      apply (E out t).injective
      rw [show (E out t) (E₀ out t (J₁ (Z (E₀ out t v)))) = J₁ (Z (E₀ out t v)) from
        (E out t).apply_symm_apply _]
      exact (DFunLike.congr_fun (hCancel out t ht) (E₀ out t v)).symm
    have hEq : C z = (S z - Slimit out t).comp (B₀ z) := by
      apply ContinuousLinearMap.ext
      intro v
      change ((S z).comp (B₀ z) + fderivWithin ℝ B₀ K z (1,0) +
        (J z).comp (fderivWithin ℝ B₀ K z (0,1))) v = _
      rw [hBd]
      change S z (B₀ z v) + fderiv ℝ (E₀ out) t 0 v + J z (fderiv ℝ (E₀ out) t 1 v) =
        S z (B₀ z v) - Slimit out t (B₀ z v)
      rw [map_zero, zero_apply, add_zero, hZ]
      simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg]
      rw [hJinv, hoff, ← hBv, sub_eq_add_neg]
    rw [hEq]
    have hBM : ‖B₀ z‖ ≤ M := (le_add_of_nonneg_right (norm_nonneg _)).trans (hMB z htz)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      calc
        ‖S z - Slimit out t‖ * ‖B₀ z‖ ≤ (N * Real.exp (-κ * |s|)) * M :=
          mul_le_mul (hSexp t htz) hBM (norm_nonneg _) (by positivity)
        _ = N * M * Real.exp (-κ * |s|) := by ring)
  obtain ⟨N,hN,hNC⟩ := exists_trineSpatial_expBound_of_tails C hC hκ hTail
  let R := stripTypedFibreCRCorrection B₀ J 0 S
  have hEq (z : Point) (hz : z ∈ Floer.openStrip) : R z = C z := by
    unfold R C stripTypedFibreCRCorrection
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    simp
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hR : ContinuousOn R Floer.openStrip :=
    (hC.mono fun _ hz ↦ Ioo_subset_Icc_self hz).congr hEq
  have hExp : ∀ᵐ z ∂μ, ‖R z‖ ≤ N * Real.exp (-κ * |z.1|) := by
    filter_upwards [stripOpen_ae] with z hz
    rw [hEq z hz]
    exact hNC z hz
  refine ⟨N,hN,memLp_top_of_bound (hR.aestronglyMeasurable hOpen.measurableSet) N ?_,hExp⟩
  filter_upwards [hExp] with z hz
  exact hz.trans (mul_le_of_le_one_right hN (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg _))))

end JainFirst.Pairwise.TrineAmbient
