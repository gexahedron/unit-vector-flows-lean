module

public import JainFirst.Analysis.StripExponentialLp
public import JainFirst.Floer.Polygon
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! Exponential longitudinal decay on the true half-strip, together with
smoothness through its finite end, gives square-integrability there. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem memLp_halfStrip_longitudinal_of_exp_decay (out : Bool) (f : Point → V)
    (hf : ContDiffOn ℝ 1 f (endHalfStrip out)) {a C : ℝ} (ha : 0 < a)
    (hTail : ∀ᶠ s : ℝ in endFilter out, ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderiv ℝ f (s,t) (1,0)‖ ≤ C * Real.exp (-(a * |s|))) (p : ℝ≥0∞) :
    MemLp (fun q : Point ↦ fderiv ℝ f q (1,0)) p ((volume : Measure Point).restrict (interior (endHalfStrip out))) := by
  let U := interior (endHalfStrip out)
  let F (q : Point) := fderiv ℝ f q (1,0)
  let ν := (volume : Measure Point).restrict U
  have ht : ∃ R : ℝ, 0 ≤ R ∧ ∀ q ∈ U, R ≤ |q.1| → ‖F q‖ ≤ C * Real.exp (-(a * |q.1|)) := by
    cases out with
    | false =>
      obtain ⟨b,hb⟩ := Filter.eventually_atTop.1 hTail
      refine ⟨max 0 b,le_max_left _ _,fun q hq hR ↦ ?_⟩
      obtain ⟨hs,he⟩ := (mem_interior_endHalfStrip_iff false q).1 hq
      have hq₀ : 0 ≤ q.1 := hs.le
      rw [abs_of_nonneg hq₀] at hR
      exact hb q.1 ((le_max_right _ _).trans hR) q.2 he
    | true =>
      obtain ⟨b,hb⟩ := Filter.eventually_atBot.1 hTail
      refine ⟨max 0 (-b),le_max_left _ _,fun q hq hR ↦ ?_⟩
      obtain ⟨hs,he⟩ := (mem_interior_endHalfStrip_iff true q).1 hq
      have hq₀ : q.1 ≤ 0 := hs.le
      rw [abs_of_nonpos hq₀] at hR
      exact hb q.1 (by linarith [le_max_right 0 (-b)]) q.2 he
  obtain ⟨R,hR,hCut⟩ := ht
  have hClosed : IsClosed (endHalfStrip out) := by
    cases out
    · exact isClosed_Ici.prod isClosed_Icc
    · exact isClosed_Iic.prod isClosed_Icc
  have hUdiff : UniqueDiffOn ℝ (endHalfStrip out) := by
    cases out
    · exact (uniqueDiffOn_Ici (0 : ℝ)).prod (uniqueDiffOn_Icc zero_lt_one)
    · exact (uniqueDiffOn_Iic (0 : ℝ)).prod (uniqueDiffOn_Icc zero_lt_one)
  let K := (Icc (-R) R ×ˢ Icc (0 : ℝ) 1) ∩ endHalfStrip out
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right hClosed
  have hC := ((hf.continuousOn_fderivWithin hUdiff le_rfl).clm_apply
    (continuousOn_const (c := ((1,0) : Point)))).mono (show K ⊆ endHalfStrip out from inter_subset_right)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hC
  let B := max C ((max M 0) * Real.exp (a * R))
  have hAll (q : Point) (hq : q ∈ U) : ‖F q‖ ≤ B * Real.exp (-(a * |q.1|)) := by
    by_cases hT : R ≤ |q.1|
    · exact (hCut q hq hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hAbs : |q.1| ≤ R := le_of_lt (lt_of_not_ge hT)
      have hq' : q ∈ K := ⟨⟨abs_le.1 hAbs,
        Ioo_subset_Icc_self ((mem_interior_endHalfStrip_iff _ _).1 hq).2⟩,interior_subset hq⟩
      have hP := hM q hq'
      rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hq)] at hP
      have he : 1 ≤ Real.exp (a * R) * Real.exp (-(a * |q.1|)) := by
        rw [← Real.exp_add,Real.one_le_exp_iff]
        exact by linarith [mul_le_mul_of_nonneg_left hAbs ha.le]
      calc
        ‖F q‖ ≤ max M 0 := hP.trans (le_max_left _ _)
        _ ≤ max M 0 * (Real.exp (a * R) * Real.exp (-(a * |q.1|))) :=
          le_mul_of_one_le_right (le_max_right _ _) he
        _ ≤ B * Real.exp (-(a * |q.1|)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have hD : ContinuousOn (fderiv ℝ f) U :=
    (hf.mono interior_subset).continuousOn_fderiv_of_isOpen isOpen_interior le_rfl
  have hF : ContinuousOn F U := hD.clm_apply (continuousOn_const (c := ((1,0) : Point)))
  have hU : U ⊆ openStrip := fun q hq ↦ ((mem_interior_endHalfStrip_iff _ _).1 hq).2
  have hWeight := (JainFirst.Analysis.memLp_exp_neg_mul_abs_strip ha p).mono_measure
    (Measure.restrict_mono hU le_rfl)
  refine (hWeight.const_mul B).of_le (hF.aestronglyMeasurable isOpen_interior.measurableSet) ?_
  filter_upwards [ae_restrict_mem (isOpen_interior.measurableSet : MeasurableSet U)] with q hq
  exact (hAll q hq).trans (le_abs_self _)

end JainFirst.Floer.V4
