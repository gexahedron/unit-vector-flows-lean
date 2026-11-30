module

public import JainFirst.Native.CompactnessNecks
import all JainFirst.Native.CompactnessNecks

/-! The unweighted coordinate value on a long strip neck is controlled
by its genuine transverse derivative with a length-independent constant. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.NativeCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "T" => Icc (0 : ℝ) 1
local notation "Point" => (ℝ × ℝ)
@[expose] def transverseNeckRectangle (a b : ℝ) : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 1

/-- Poincare on any finite plateaux rectangle. The constant is for the
same two linear trace planes and is independent of its longitudinal cuts. -/
theorem exists_transverse_neck_value_integral_le {L₀ L₁ : Submodule ℝ V}
    (hL : Disjoint L₀ L₁) :
    ∃ C > (0 : ℝ), ∀ (u : Point → V) (a b : ℝ), a < b →
      ContDiffOn ℝ 1 u ((transverseNeckRectangle a b)) → (∀ s ∈ Icc a b, u (s,0) ∈ L₀) →
      (∀ s ∈ Icc a b, u (s,1) ∈ L₁) →
      (∫ z in (transverseNeckRectangle a b), ‖u z‖^2) ≤ C*(∫ z in (transverseNeckRectangle a b), ‖fderivWithin ℝ u ((transverseNeckRectangle a b)) z‖^2) := by
  obtain ⟨C,hC,hP⟩ := L₀.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint L₁ hL
  refine ⟨C,hC,fun u a b hab hu h₀ h₁ ↦ ?_⟩
  let Ω := (transverseNeckRectangle a b)
  let D := fderivWithin ℝ u Ω
  let q (s : ℝ) := ∫ t in T, ‖D (s,t)‖^2
  have hD := hu.continuousOn_fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one) le_rfl
  have hU : IntegrableOn (fun z ↦ ‖u z‖^2) Ω :=
    (hu.continuousOn.norm.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hJ : IntegrableOn (fun z ↦ ‖D z‖^2) Ω :=
    (hD.norm.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hSlice (s : ℝ) (hs : s ∈ Icc a b) : ∀ t ∈ T, ‖u (s,t)‖^2 ≤ C*q s := by
    let v (t : ℝ) := u (s,t)
    have hv : ContDiffOn ℝ 1 v T := hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ ht ↦ ⟨hs,ht⟩)
    have hDer : (∫ t in T, ‖deriv v t‖^2) = ∫ t in T, ‖D (s,t) (0,1)‖^2 := by
      simp only [integral_Icc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ ?_)
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      dsimp only [v,D,Ω,transverseNeckRectangle]
      have hline : HasDerivAt (fun r : ℝ ↦ (s,r)) (0,1) t :=
        (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
      have htd := (hu.differentiableOn one_ne_zero (s,t) ⟨hs,Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt
      have hd := (htd.comp_hasDerivWithinAt t hline.hasDerivWithinAt (fun _ hr ↦ ⟨hs,hr⟩)).derivWithin
        (uniqueDiffOn_Icc_zero_one t (Ioo_subset_Icc_self ht))
      change derivWithin (fun r : ℝ ↦ u (s,r)) T t =
        fderivWithin ℝ u (Icc a b ×ˢ T) (s,t) (0,1) at hd
      rw [hd]
    have hDerLe : (∫ t in T, ‖D (s,t) (0,1)‖^2) ≤ q s := by
      have hd : ContinuousOn (fun t : ℝ ↦ D (s,t)) T :=
        hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hs,ht⟩)
      apply setIntegral_mono_on ((hd.clm_apply continuousOn_const).norm.pow 2).integrableOn_Icc
        (hd.norm.pow 2).integrableOn_Icc measurableSet_Icc
      intro t ht
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [Prod.norm_def,norm_zero,norm_one,max_eq_right zero_le_one,mul_one] using (D (s,t)).le_opNorm (0,1)
    intro t ht
    exact (hP v hv (h₀ s hs) (h₁ s hs) t ht).trans
      (mul_le_mul_of_nonneg_left (hDer.trans_le hDerLe) hC.le)
  have hLine (s : ℝ) (hs : s ∈ Icc a b) : (∫ t in T, ‖u (s,t)‖^2) ≤ C*q s := by
    have hV : ContinuousOn (fun t : ℝ ↦ ‖u (s,t)‖^2) T :=
      (hu.continuousOn.norm.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨hs,ht⟩)
    rw [← show (∫ _r in T, C*q s) = C*q s by simp]
    exact setIntegral_mono_on hV.integrableOn_Icc (integrableOn_const (by simp)) measurableSet_Icc
      (hSlice s hs)
  change (∫ z in Ω, ‖u z‖^2) ≤ C*(∫ z in Ω, ‖D z‖^2)
  rw [IntegrableOn,show Ω = Icc a b ×ˢ T from rfl,Measure.volume_eq_prod,← Measure.prod_restrict] at hU hJ
  rw [show Ω = Icc a b ×ˢ T from rfl,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod _ hU,
    integral_prod _ hJ,← integral_const_mul]
  exact setIntegral_mono_on hU.integral_prod_left (hJ.integral_prod_left.const_mul C)
    measurableSet_Icc hLine

/-- A uniform coordinate derivative bound and small geometric L² mass
control the full original unweighted first jet on the entire long neck. -/
theorem exists_transverse_neck_rawL4_integral_le {L₀ L₁ : Submodule ℝ V}
    (hL : Disjoint L₀ L₁) :
    ∃ C > (0 : ℝ), ∀ (u : Point → V) (a b A B : ℝ), a < b → 0 ≤ A → 0 ≤ B →
      ContDiffOn ℝ 1 u ((transverseNeckRectangle a b)) → (∀ s ∈ Icc a b, u (s,0) ∈ L₀) →
      (∀ s ∈ Icc a b, u (s,1) ∈ L₁) →
      (∀ z ∈ (transverseNeckRectangle a b), ‖u z‖ ≤ A ∧ ‖fderivWithin ℝ u ((transverseNeckRectangle a b)) z‖ ≤ B) →
      (∫ z in (transverseNeckRectangle a b), (‖u z‖^4+‖fderivWithin ℝ u ((transverseNeckRectangle a b)) z‖^4)) ≤
        (C*A^2+B^2)*(∫ z in (transverseNeckRectangle a b), ‖fderivWithin ℝ u ((transverseNeckRectangle a b)) z‖^2) := by
  obtain ⟨C,hC,hP⟩ := exists_transverse_neck_value_integral_le hL
  refine ⟨C,hC,fun u a b A B hab hA hB hu h₀ h₁ hSup ↦ ?_⟩
  let Ω := (transverseNeckRectangle a b)
  let D := fderivWithin ℝ u Ω
  have hK : IsCompact Ω := isCompact_Icc.prod isCompact_Icc
  have hC₁ := hu.continuousOn.norm
  have hC₂ := (hu.continuousOn_fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_Icc_zero_one) le_rfl).norm
  have hD₁ : IntegrableOn (fun z : Point ↦ ‖u z‖^4) Ω := (hC₁.pow 4).integrableOn_compact (μ := volume) hK
  have hD₂ : IntegrableOn (fun z : Point ↦ ‖D z‖^4) Ω := (hC₂.pow 4).integrableOn_compact (μ := volume) hK
  have hE₁ : IntegrableOn (fun z : Point ↦ ‖u z‖^2) Ω := (hC₁.pow 2).integrableOn_compact (μ := volume) hK
  have hE₂ : IntegrableOn (fun z : Point ↦ ‖D z‖^2) Ω := (hC₂.pow 2).integrableOn_compact (μ := volume) hK
  have hMeas : MeasurableSet Ω := measurableSet_Icc.prod measurableSet_Icc
  have hf (z : Point) (hz : z ∈ Ω) : ‖u z‖^4 ≤ A^2*‖u z‖^2 := by
    rw [show (4:ℕ) = 2+2 by norm_num,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hSup z hz).1 2) (sq_nonneg _)
  have hg (z : Point) (hz : z ∈ Ω) : ‖D z‖^4 ≤ B^2*‖D z‖^2 := by
    rw [show (4:ℕ) = 2+2 by norm_num,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hSup z hz).2 2) (sq_nonneg _)
  have hv := setIntegral_mono_on hD₁ (hE₁.const_mul (A^2)) hMeas hf
  have hd := setIntegral_mono_on hD₂ (hE₂.const_mul (B^2)) hMeas hg
  rw [integral_const_mul] at hv hd
  change (∫ z in Ω, ‖u z‖^4+‖D z‖^4) ≤ (C*A^2+B^2)*(∫ z in Ω, ‖D z‖^2)
  rw [integral_add hD₁ hD₂]
  calc
    _ ≤ A^2*(∫ z in Ω, ‖u z‖^2) + B^2*(∫ z in Ω, ‖D z‖^2) := add_le_add hv hd
    _ ≤ A^2*(C*(∫ z in Ω, ‖D z‖^2)) + B^2*(∫ z in Ω, ‖D z‖^2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hP u a b hab hu h₀ h₁) (sq_nonneg A)) le_rfl
    _ = _ := by ring

end JainFirst.NativeCompactness
