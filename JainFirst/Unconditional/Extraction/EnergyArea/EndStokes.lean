module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedEndCoordinates
public import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! Stokes on the closed source disc, requiring smoothness only in its interior.
This permits the actual maps, which are smooth within the closed polygon sides. -/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "OneForm" => (ℂ [⋀^Fin 1]→L[ℝ] ℝ)

/-- The exterior coefficient of a continuously differentiable one-form is
continuous on the open source disc. -/
theorem continuousOn_extDeriv_openDisc {α : ℂ → OneForm}
    (hα : ContDiffOn ℝ 1 α openDisc) :
    ContinuousOn (fun z ↦ extDeriv α z ![1, I]) openDisc := by
  have hd := hα.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have hc :=
    ((ContinuousAlternatingMap.apply ℝ ℂ ℝ (fun _ : Fin 1 ↦ I)).continuous.comp_continuousOn
      (hd.clm_apply (continuousOn_const (c := (1 : ℂ))))).sub
    ((ContinuousAlternatingMap.apply ℝ ℂ ℝ (fun _ : Fin 1 ↦ 1)).continuous.comp_continuousOn
      (hd.clm_apply (continuousOn_const (c := (I : ℂ)))))
  apply hc.congr
  intro z _
  change extDeriv α z ![1, I] =
    (fderiv ℝ α z 1) (fun _ ↦ I) - (fderiv ℝ α z I) (fun _ ↦ 1)
  exact extDeriv_apply_pair z 1 I

/-- Smoothness within the closed disc suffices for integrability of the
ordinary exterior derivative in its interior. -/
theorem integrableOn_extDeriv_openDisc {α : ℂ → OneForm}
    (hα : ContDiffOn ℝ 1 α closedDisc) :
    IntegrableOn (fun z ↦ extDeriv α z ![1, I]) openDisc := by
  have hu : UniqueDiffOn ℝ closedDisc := by
    apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  have hd := hα.continuousOn_fderivWithin hu le_rfl
  let g (z : ℂ) := (fderivWithin ℝ α closedDisc z 1) (fun _ ↦ I) -
    (fderivWithin ℝ α closedDisc z I) (fun _ ↦ 1)
  have hg : ContinuousOn g closedDisc :=
    ((ContinuousAlternatingMap.apply ℝ ℂ ℝ (fun _ : Fin 1 ↦ I)).continuous.comp_continuousOn
      (hd.clm_apply continuousOn_const)).sub
    ((ContinuousAlternatingMap.apply ℝ ℂ ℝ (fun _ : Fin 1 ↦ 1)).continuous.comp_continuousOn
      (hd.clm_apply continuousOn_const))
  refine ((hg.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).mono_set
    ball_subset_closedBall).congr_fun ?_ isOpen_ball.measurableSet
  intro z hz
  have hn : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  simp only [g, fderivWithin_of_mem_nhds hn, extDeriv_apply_pair]

/-- A continuous one-form on the closed disc, smooth in the interior, has zero
integrated exterior derivative if its boundary restriction vanishes. No ambient
smooth extension across the sides is required. -/
theorem integral_extDeriv_openDisc_eq_zero {α : ℂ → OneForm}
    (hc : ContinuousOn α closedDisc) (hs : ContDiffOn ℝ 1 α openDisc)
    (hi : IntegrableOn (fun z ↦ extDeriv α z ![1, I]) openDisc)
    (hb : ∀ z ∈ discBoundary, α z (fun _ ↦ I * z) = 0) :
    (∫ z in openDisc, extDeriv α z ![1, I]) = 0 := by
  let l : Filter ℝ := 𝓝[<] 1
  have hr : ∀ᶠ r in l, r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  have ht : Tendsto (fun r : ℝ ↦ r) l (𝓝 1) := nhdsWithin_le_nhds
  let f (z : ℂ) := extDeriv α z ![1, I]
  have harea : Tendsto (fun r : ℝ ↦ ∫ z in closedBall (0 : ℂ) r, f z) l
      (𝓝 (∫ z in openDisc, f z)) := by
    have hlim : Tendsto (fun r : ℝ ↦ ∫ z in openDisc, (closedBall (0 : ℂ) r).indicator f z) l
        (𝓝 (∫ z in openDisc, f z)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖)
        (Eventually.of_forall fun r ↦ hi.aestronglyMeasurable.indicator measurableSet_closedBall)
        (Eventually.of_forall fun r ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self _ _)
        hi.norm
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (mem_ball_zero_iff.mp hz))] with r hzr
      rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hzr.le)]
    refine hlim.congr' ?_
    filter_upwards [hr] with r hrr
    rw [setIntegral_indicator measurableSet_closedBall,
      inter_eq_right.mpr (closedBall_subset_ball hrr.2)]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  let ev := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).symm
  let F (r θ : ℝ) := α (circleMap 0 r θ) (fun _ ↦ circleMap 0 r θ * I)
  have hcircle (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
      circleMap 0 r θ ∈ closedDisc := by
    simp only [closedDisc, mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2.le
  have hboundary (θ : ℝ) : F 1 θ = 0 := by
    have hz : circleMap (0 : ℂ) 1 θ ∈ discBoundary := by
      simp [discBoundary, norm_circleMap_zero]
    simpa only [F, mul_comm] using hb _ hz
  have hlim (θ : ℝ) : Tendsto (fun r ↦ F r θ) l (𝓝 0) := by
    have hcirc : Tendsto (fun r : ℝ ↦ circleMap (0 : ℂ) r θ) l (𝓝 (circleMap 0 1 θ)) := by
      simpa only [circleMap] using tendsto_const_nhds.add (ht.ofReal.mul tendsto_const_nhds)
    have hα : Tendsto (fun r : ℝ ↦ α (circleMap 0 r θ)) l (𝓝 (α (circleMap 0 1 θ))) :=
      (hc _ (by simp [closedDisc, norm_circleMap_zero])).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hcirc, hr.mono fun r h ↦ hcircle r h θ⟩)
    have he := isBoundedBilinearMap_apply.continuous.tendsto
      (ev (α (circleMap 0 1 θ)), circleMap 0 1 θ * I) |>.comp
        ((ev.continuous.tendsto _ |>.comp hα).prodMk_nhds (hcirc.mul_const I))
    have he' : Tendsto (fun r ↦ F r θ) l (𝓝 (F 1 θ)) := by
      simpa only [F, ev, Function.comp_def, ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
        ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply] using he
    simpa only [hboundary] using he'
  have hline : Tendsto (fun r ↦ ∫ θ in -Real.pi..Real.pi, F r θ) l (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := -Real.pi) (b := Real.pi) (F := F) (f := fun _ ↦ (0 : ℝ))
      (fun _ : ℝ ↦ max B 0)
      (hr.mono fun r h ↦ (show Continuous (F r) from
        (ev.continuous.comp
          (hc.comp_continuous (continuous_circleMap 0 r) (fun θ ↦ hcircle r h θ))).clm_apply
          ((continuous_circleMap 0 r).mul_const I)).aestronglyMeasurable)
      (hr.mono fun r h ↦ Eventually.of_forall fun θ _ ↦ ?_)
      intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ hlim θ)
    · simpa only [intervalIntegral.integral_zero] using h
    · refine (ContinuousAlternatingMap.le_opNorm _ _).trans ?_
      simp only [Fin.prod_univ_one, norm_mul, norm_circleMap_zero, norm_I, mul_one,
        abs_of_pos h.1]
      exact (mul_le_mul_of_nonneg_right ((hB _ (hcircle r h θ)).trans (le_max_left B 0)) h.1.le).trans
        ((mul_le_mul_of_nonneg_left h.2.le (le_max_right B 0)).trans_eq (mul_one _))
  apply tendsto_nhds_unique harea
  refine hline.congr' ?_
  filter_upwards [hr] with r h
  exact (integral_extDeriv_closedBall h.1.le fun z hz ↦
    (hs z (closedBall_subset_ball h.2 hz)).contDiffAt
      (isOpen_ball.mem_nhds (closedBall_subset_ball h.2 hz))).symm

end JainFirst.Unconditional.Extraction.EnergyArea
