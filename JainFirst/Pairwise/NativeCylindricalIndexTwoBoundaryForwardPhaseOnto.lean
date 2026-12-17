module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection
public import JainFirst.Native.StripAnalysis.DecayingMembership
import Mathlib.MeasureTheory.Measure.OpenPos

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The exact two retained cylindrical phase rows are onto at long
lengths. The compactly supported displacement columns use the original
two probes and can be formed in any of the moving trace completions.
This does not assert invertibility of any new strip operator. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance forwardPhaseOntoFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem forwardPhase_memLp_compactJet (δ : ℝ) {ξ : Point → E}
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hc : HasCompactSupport ξ) (p : ℝ≥0∞) :
    MemLp (stripJet δ ξ) p ν := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  apply memLp_stripJet_of_exp_decay (rate := δ + 1) (C := 0) (R := |R| + 1) (by linarith) ξ
    (hξ.of_le (by simp))
  intro z hz hzR
  have hzt : z ∉ tsupport ξ := by
    intro h
    have h1 := hR h
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 : |z.1| ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact (Real.norm_eq_abs z.1 ▸ le_max_left _ _)
    linarith [le_abs_self R]
  have hloc : ξ =ᶠ[𝓝 z] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.1 hzt
  have hd : fderivWithin ℝ ξ Floer.closedStrip z = 0 := by
    rw [(hloc.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hloc.self_of_nhds]
    exact fderivWithin_const_apply _
  rw [hd, hloc.self_of_nhds]
  simp

private theorem forwardPhase_mem_stripW1p_compactJet (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)
    {ξ : Point → E} (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip) (hc : HasCompactSupport ξ)
    (hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) :
    ∃ v : StripW1p δ planes 4, (v.val : Point → E × E × E) =ᵐ[ν] stripJet δ ξ ∧
      v.val ∈ stripCore δ planes 4 := by
  have hLp := forwardPhase_memLp_compactJet δ hξ hc 4
  refine ⟨⟨hLp.toLp (stripJet δ ξ), mem_stripW1p_of_smooth δ planes 4 (by simp) ξ hξ hplanes hLp⟩,
    hLp.coeFn_toLp, ξ, hξ, hc, hplanes, hLp.coeFn_toLp⟩

/-- The ambient pairing also reads the literal compact smooth test jets. -/
private theorem forwardPhase_ambientFunctional_apply_smoothJet
    (K : InteriorPhaseTest E) {δ : ℝ} (hδ : 0 ≤ δ) {ξ : Point → E} {x : Lp (E × E × E) 4 ν}
    (hRaw : (x : Point → E × E × E) =ᵐ[ν] stripJet δ ξ)
    (a : ℝ) (e : E ≃L[ℝ] E) :
    K.ambientFunctional δ hδ a e x =
      ∫ z, K.cutoff (z + (a, 0)) * K.covector (e (ξ z)) ∂ν := by
  rw [K.ambientFunctional_apply]
  apply integral_congr_ae
  filter_upwards [hRaw] with z hz
  have hVal : (x z).1 = Real.exp (δ * |z.1|) • ξ z := congrArg Prod.fst hz
  rw [hVal, map_smul, map_smul, smul_eq_mul]
  have hCancel : Real.exp (-δ * |z.1|) * Real.exp (δ * |z.1|) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [← mul_assoc (Real.exp (-δ * |z.1|)), hCancel, one_mul]

private theorem forwardPhase_cutoff_ne_zero_of_normalized (K : InteriorPhaseTest E) {f : Point → E}
    (h : (∫ z, K.cutoff z * K.covector (f z)) = 1) : K.cutoff ≠ 0 := by
  intro h₀
  simp [h₀] at h

private theorem forwardPhase_covector_ne_zero_of_normalized (K : InteriorPhaseTest E) {f : Point → E}
    (h : (∫ z, K.cutoff z * K.covector (f z)) = 1) : K.covector ≠ 0 := by
  intro h₀
  simp [h₀] at h

/-- One compactly supported displacement reads nontrivially on its own
phase and exactly zero on the opposite phase. Its trace is zero at both
actual boundary curves. -/
private theorem forwardPhase_exists_separating_source_state
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (K J : InteriorPhaseTest E) (hδ : 0 ≤ δ) (a b : ℝ) (e f : E ≃L[ℝ] E)
    (hK : K.cutoff ≠ 0) (hℓ : K.covector ≠ 0)
    (hSep : ∀ z : Point, J.cutoff (z + (b, 0)) * K.cutoff (z + (a, 0)) = 0) :
    ∃ x : StripW1p δ planes 4,
      0 < K.sourceFunctional hδ a e x ∧ J.sourceFunctional hδ b f x = 0 := by
  have hEval : ∃ v : E, K.covector v ≠ 0 := by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext h)
  obtain ⟨v₀, hv₀⟩ := hEval
  let v : E := (K.covector v₀)⁻¹ • v₀
  have hv : K.covector v = 1 := by
    simp [v, inv_mul_cancel₀ hv₀]
  let g : Point → ℝ := fun z ↦ K.cutoff (z + (a, 0))
  have hg : ContDiff ℝ ∞ g :=
    K.smooth.comp (contDiff_id.add contDiff_const)
  have hc : HasCompactSupport g :=
    K.compact.comp_homeomorph (Homeomorph.addRight ((a, 0) : Point))
  have hInterior (z : Point) (hz : z ∉ Floer.openStrip) : g z = 0 := by
    change K.cutoff (z + (a, 0)) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    apply hz
    have hh := K.interior hs
    change (z + (a, 0)).2 ∈ Ioo (0 : ℝ) 1 at hh
    change z.2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hh
  let ξ : Point → E := fun z ↦ g z • e.symm v
  have hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip := (hg.smul contDiff_const).contDiffOn
  have hξc : HasCompactSupport ξ := hc.smul_right
  have hplanes (s : ℝ) : ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s := by
    have h₀ : (s, (0 : ℝ)) ∉ Floer.openStrip := by change ¬ (0 : ℝ) ∈ Ioo 0 1; simp
    have h₁ : (s, (1 : ℝ)) ∉ Floer.openStrip := by change ¬ (1 : ℝ) ∈ Ioo 0 1; simp
    simp [ξ, hInterior _ h₀, hInterior _ h₁]
  obtain ⟨x, hx, _⟩ := forwardPhase_mem_stripW1p_compactJet δ planes hξ hξc hplanes
  refine ⟨x, ?_, ?_⟩
  · change 0 < K.ambientFunctional δ hδ a e x.val
    rw [forwardPhase_ambientFunctional_apply_smoothJet K hδ hx a e]
    have hSame : (fun z ↦ K.cutoff (z + (a, 0)) * K.covector (e (ξ z))) =
        (fun z ↦ g z * g z) := by
      funext z
      simp only [ξ, map_smul, ContinuousLinearEquiv.apply_symm_apply, hv, smul_eq_mul, mul_one]
      rfl
    rw [hSame]
    have hSquare : HasCompactSupport (fun z ↦ g z * g z) := hc.mul_left
    have hNonzero : ∃ z, g z * g z ≠ 0 := by
      by_contra! h
      apply hK
      funext w
      have h₀ := h (w - (a, 0))
      dsimp [g] at h₀
      rw [sub_add_cancel, mul_eq_zero] at h₀
      exact h₀.elim id id
    obtain ⟨z, hz⟩ := hNonzero
    have hPos : 0 < ∫ z, g z * g z ∂(volume : Measure Point) :=
      (hg.continuous.mul hg.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        hSquare (fun _ ↦ mul_self_nonneg _) hz
    have hI :
        (∫ z in Floer.openStrip, g z * g z ∂(volume : Measure Point)) =
          ∫ z, g z * g z ∂(volume : Measure Point) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz ↦ by simp [hInterior z hz])
    exact lt_of_lt_of_eq hPos hI.symm
  · change J.ambientFunctional δ hδ b f x.val = 0
    rw [forwardPhase_ambientFunctional_apply_smoothJet J hδ hx b f]
    have hZero : (fun z ↦ J.cutoff (z + (b, 0)) * J.covector (f (ξ z))) = 0 := by
      funext z
      simp only [ξ, map_smul, smul_eq_mul]
      rw [← mul_assoc]
      exact mul_eq_zero_of_left (hSep z) _
    rw [hZero]
    exact integral_zero' _ _

private theorem cutoff_support_horizontal_bound (K : InteriorPhaseTest E) :
    ∃ B : ℝ, ∀ z ∈ tsupport K.cutoff, |z.1| ≤ B := by
  obtain ⟨B,hB⟩ := (K.compact.image continuous_fst.abs).bddAbove
  exact ⟨B,fun _ hz ↦ hB (mem_image_of_mem _ hz)⟩

/-- At long lengths, the cutoffs of the actual normalized phase rows
have disjoint supports after precisely +ℓ and -ℓ shifts. Their scaled
functional pair is onto on the literal source planes at each length. -/
theorem eventually_cylindricalPhysicalPhase_surjective
    (P : ℝ → Bool → ℝ → Submodule ℝ E) {δ : ℝ} (hδ : 0 ≤ δ)
    (K J : InteriorPhaseTest E) (eL eR : E ≃L[ℝ] E)
    {l r : Point → E}
    (hl : (∫ z, K.cutoff z * K.covector (l z) ∂ν) = 1)
    (hr : (∫ z, J.cutoff z * J.covector (r z) ∂ν) = 1) :
    ∀ᶠ ℓ in atTop, Surjective (cylindricalPhysicalPhase (planes := P ℓ) K J hδ ℓ eL eR) := by
  have hNorm (U : InteriorPhaseTest E) (f : Point → E)
      (h : (∫ z, U.cutoff z * U.covector (f z) ∂ν) = 1) :
      (∫ z, U.cutoff z * U.covector (f z)) = 1 := by
    rw [← h]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
      have hU : U.cutoff z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun hu ↦ hz (U.interior hu)
      simp only [hU,zero_mul])
  obtain ⟨A,hA⟩ := cutoff_support_horizontal_bound K
  obtain ⟨B,hB⟩ := cutoff_support_horizontal_bound J
  filter_upwards [eventually_ge_atTop (max 1 (A+B+1))] with ℓ hℓ
  have hSep (z : Point) : K.cutoff (z+(ℓ,0))*J.cutoff (z+(-ℓ,0)) = 0 := by
    by_contra h
    obtain ⟨hK,hJ⟩ := mul_ne_zero_iff.mp h
    have hk : |z.1+ℓ| ≤ A := hA _ (subset_tsupport _ hK)
    have hj : |z.1-ℓ| ≤ B := by
      simpa only [Prod.fst_add,sub_eq_add_neg] using hB _ (subset_tsupport _ hJ)
    linarith [(abs_le.mp hk).2,(abs_le.mp hj).1,(le_max_right (1 : ℝ) (A+B+1)).trans hℓ,(le_max_left (1 : ℝ) (A+B+1)).trans hℓ]
  let L : StripW1p δ (P ℓ) 4 →L[ℝ] ℝ := K.sourceFunctional hδ ℓ eL
  let R : StripW1p δ (P ℓ) 4 →L[ℝ] ℝ := J.sourceFunctional hδ (-ℓ) eR
  have hKN := hNorm K l hl
  have hJN := hNorm J r hr
  obtain ⟨x,hxL,hxR⟩ := forwardPhase_exists_separating_source_state (planes := P ℓ) K J hδ ℓ (-ℓ) eL eR
    (forwardPhase_cutoff_ne_zero_of_normalized K hKN) (forwardPhase_covector_ne_zero_of_normalized K hKN)
    (fun z ↦ (mul_comm _ _).trans (hSep z))
  obtain ⟨y,hyR,hyL⟩ := forwardPhase_exists_separating_source_state (planes := P ℓ) J K hδ (-ℓ) ℓ eR eL
    (forwardPhase_cutoff_ne_zero_of_normalized J hJN) (forwardPhase_covector_ne_zero_of_normalized J hJN) hSep
  change 0 < L x at hxL
  change R x = 0 at hxR
  change L y = 0 at hyL
  change 0 < R y at hyR
  let c := Real.exp (δ*|ℓ|)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  intro w
  refine ⟨(w.1/c) • ((L x)⁻¹ • x) + (w.2/c) • ((R y)⁻¹ • y),?_⟩
  apply Prod.ext
  · change c*L ((w.1/c) • ((L x)⁻¹ • x) + (w.2/c) • ((R y)⁻¹ • y)) = w.1
    simp only [map_add,map_smul,smul_eq_mul,inv_mul_cancel₀ hxL.ne',hyL,mul_zero,
      add_zero,mul_one]
    field_simp
  · change c*R ((w.1/c) • ((L x)⁻¹ • x) + (w.2/c) • ((R y)⁻¹ • y)) = w.2
    simp only [map_add,map_smul,smul_eq_mul,inv_mul_cancel₀ hyR.ne',hxR,mul_zero,
      zero_add,mul_one]
    field_simp

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_cylindricalPhysicalPhase_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_cylindricalPhysicalPhase_surjective
