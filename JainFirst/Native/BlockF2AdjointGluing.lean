module

public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Gluing the two classical strip representatives

Agreement on the strip interior lets the two edge fields define one field on
a wider band. A fixed transverse cutoff makes it globally smooth.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem isOpen_im_band (a b : ℝ) : IsOpen {z : ℂ | a < z.im ∧ z.im < b} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

/-- Extend two matching strip fields to a global smooth map while retaining
both collar restrictions and their common value on the interior. -/
theorem exists_globalStripField_of_matching_edgeFields
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {lo up : ℂ → V}
    (hlo : ContDiffOn ℝ 2 lo {z : ℂ | -1 < z.im ∧ z.im < 1})
    (hup : ContDiffOn ℝ 2 up {z : ℂ | 0 < z.im ∧ z.im < 2})
    (hEq : EqOn lo up {z : ℂ | 0 < z.im ∧ z.im < 1}) :
    ∃ u : ℂ → V, ContDiff ℝ 2 u ∧
      EqOn u lo {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 / 2} ∧
      EqOn u up {z : ℂ | 1 / 2 ≤ z.im ∧ z.im ≤ 1} ∧
      EqOn u lo {z : ℂ | 0 < z.im ∧ z.im < 1} := by
  let f : ℂ → V := fun z ↦ if z.im ≤ 1 / 2 then lo z else up z
  let A : Set ℂ := {z | -1 < z.im ∧ z.im < 3 / 4}
  let B : Set ℂ := {z | 1 / 4 < z.im ∧ z.im < 2}
  have hA : IsOpen A := isOpen_im_band _ _
  have hB : IsOpen B := isOpen_im_band _ _
  have hAeq : EqOn f lo A := by
    intro z hz
    change -1 < z.im ∧ z.im < 3 / 4 at hz
    by_cases hm : z.im ≤ 1 / 2
    · exact ite_eq_left hm
    · exact (ite_eq_right hm).trans (hEq (show z ∈ {z : ℂ | 0 < z.im ∧ z.im < 1}
        from ⟨by linarith, by linarith [hz.2]⟩)).symm
  have hBeq : EqOn f up B := by
    intro z hz
    change 1 / 4 < z.im ∧ z.im < 2 at hz
    by_cases hm : z.im ≤ 1 / 2
    · exact (ite_eq_left hm).trans (hEq (show z ∈ {z : ℂ | 0 < z.im ∧ z.im < 1}
        from ⟨by linarith [hz.1], by linarith⟩))
    · exact ite_eq_right hm
  have hf (z : ℂ) (hz : z.im ∈ Ioo (-1 : ℝ) 2) : ContDiffAt ℝ 2 f z := by
    by_cases hm : z.im < 3 / 4
    · have hAz : z ∈ A := ⟨hz.1, hm⟩
      have hzlo : z ∈ {z : ℂ | -1 < z.im ∧ z.im < 1} := ⟨hz.1, by linarith⟩
      have hAz' : ∀ᶠ y in 𝓝 z, y ∈ A := hA.mem_nhds hAz
      exact ((hlo z hzlo).contDiffAt ((isOpen_im_band (-1) 1).mem_nhds hzlo)).congr_of_eventuallyEq
        (hAz'.mono fun _ hy ↦ hAeq hy)
    · have hBz : z ∈ B := ⟨by linarith [le_of_not_gt hm], hz.2⟩
      have hzup : z ∈ {z : ℂ | 0 < z.im ∧ z.im < 2} :=
        ⟨by linarith [le_of_not_gt hm], hz.2⟩
      have hBz' : ∀ᶠ y in 𝓝 z, y ∈ B := hB.mem_nhds hBz
      exact ((hup z hzup).contDiffAt ((isOpen_im_band 0 2).mem_nhds hzup)).congr_of_eventuallyEq
        (hBz'.mono fun _ hy ↦ hBeq hy)
  obtain ⟨χ, hχ, -, hOne, -, hSupport⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_contDiff_cutoff_eventuallyEq_one
      (U := Ioo (-1 : ℝ) 2) isOpen_Ioo (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  let u : ℂ → V := fun z ↦ χ z.im • f z
  have hχIm : ContDiff ℝ 2 (fun z : ℂ ↦ χ z.im) :=
    (hχ.of_le (by simp)).comp Complex.imCLM.contDiff
  have hu : ContDiff ℝ 2 u := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z.im ∈ Ioo (-1 : ℝ) 2
    · exact hχIm.contDiffAt.smul (hf z hz)
    · have hn : z.im ∉ tsupport χ := fun h ↦ hz (hSupport h)
      have hχZero : χ =ᶠ[𝓝 z.im] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
      have hzero : u =ᶠ[𝓝 z] (0 : ℂ → V) := by
        filter_upwards [hχZero.comp_tendsto Complex.continuous_im.continuousAt] with w hw
        have h0 : χ w.im = 0 := hw
        simp [u, h0]
      exact (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq hzero
  have hu_eq (z : ℂ) (hz : z.im ∈ Icc (0 : ℝ) 1) : u z = f z := by
    have h := (hOne z.im hz).self_of_nhds
    simp [u, h]
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · intro z hz
    change 0 ≤ z.im ∧ z.im ≤ 1 / 2 at hz
    rw [hu_eq z ⟨hz.1, hz.2.trans (by norm_num)⟩]
    exact ite_eq_left hz.2
  · intro z hz
    change 1 / 2 ≤ z.im ∧ z.im ≤ 1 at hz
    rw [hu_eq z ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hz.1, hz.2⟩]
    by_cases hm : z.im ≤ 1 / 2
    · exact (ite_eq_left hm).trans (hEq (show z ∈ {z : ℂ | 0 < z.im ∧ z.im < 1}
        from ⟨by linarith [hz.1], by linarith⟩))
    · exact ite_eq_right hm
  · intro z hz
    change 0 < z.im ∧ z.im < 1 at hz
    rw [hu_eq z ⟨hz.1.le, hz.2.le⟩]
    by_cases hm : z.im ≤ 1 / 2
    · exact ite_eq_left hm
    · exact (ite_eq_right hm).trans (hEq hz).symm

/-- An essentially bounded field in one finite (L^q) space belongs to every
finite (L^p) space with (p ge q > 0), on arbitrary measure spaces. -/
theorem memLp_of_memLp_of_ae_norm_bound_of_le
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] {μ : Measure X}
    {p q : ℝ≥0∞} {f : X → V} (hq : q ≠ 0) (hp_top : p ≠ ⊤) (hqp : q ≤ p)
    (hf : MemLp f q μ) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    MemLp f p μ := by
  have hq_top : q ≠ ⊤ := (hqp.trans_lt hp_top.lt_top).ne
  have hp : p ≠ 0 := (hq.bot_lt.trans_le hqp).ne'
  have hExp : 0 ≤ p.toReal - q.toReal :=
    sub_nonneg.mpr (ENNReal.toReal_mono hp_top hqp)
  have hInt := (hf.integrable_norm_rpow hq hq_top).const_mul (C ^ (p.toReal - q.toReal))
  apply (integrable_norm_rpow_iff hf.aestronglyMeasurable hp hp_top).1
  refine hInt.mono' ((Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable
    hf.aestronglyMeasurable.norm) ?_
  filter_upwards [hbound] with x hx
  change ‖‖f x‖ ^ p.toReal‖ ≤ C ^ (p.toReal - q.toReal) * ‖f x‖ ^ q.toReal
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  by_cases hzero : ‖f x‖ = 0
  · rw [hzero, Real.zero_rpow (ENNReal.toReal_pos hp hp_top).ne']
    positivity
  have hnorm : 0 < ‖f x‖ := (norm_nonneg _).lt_of_ne' hzero
  calc ‖f x‖ ^ p.toReal
      = ‖f x‖ ^ (p.toReal - q.toReal) * ‖f x‖ ^ q.toReal := by
        rw [← Real.rpow_add hnorm]
        congr 1
        ring
    _ ≤ C ^ (p.toReal - q.toReal) * ‖f x‖ ^ q.toReal :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hx hExp)
        (Real.rpow_nonneg (norm_nonneg _) _)

end JainFirst.Native.Slice.Block
