module

public import JainFirst.Unconditional.Extraction.EnergyArea.EndFluxCalculus
import JainFirst.Floer.PolygonCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Integrated Stokes with all puncture residues retained. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "OneForm" => (ℂ [⋀^Fin 1]→L[ℝ] ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) (coord : ∀ i, ClosedEndCoordinates (D.endChart i))

theorem fderiv_endCutoff (R : ℝ) {w : ℂ} (hw : w ∈ d.surface) :
    fderiv ℝ (endCutoff D coord R) w =
      -(∑ i, deriv Real.smoothTransition (endDepth D coord i w - R) •
        fderiv ℝ (endDepth D coord i) w) := by
  have h (i : Fin (n + 1)) : HasFDerivAt
      (fun z ↦ Real.smoothTransition (endDepth D coord i z - R))
      (deriv Real.smoothTransition (endDepth D coord i w - R) •
        fderiv ℝ (endDepth D coord i) w) w :=
    (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero) _).hasDerivAt.comp_hasFDerivAt w
      ((contDiffAt_endDepth D coord i hw).differentiableAt (by simp) |>.hasFDerivAt.sub_const R)
  have hs := (hasFDerivAt_const (1 : ℝ) w).sub (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ h i)
  have heq : (fun _ : ℂ ↦ (1 : ℝ)) -
      (fun z ↦ ∑ i, Real.smoothTransition (endDepth D coord i z - R)) = endCutoff D coord R := by
    funext z
    rfl
  rw [← heq]
  simpa only [zero_sub] using hs.fderiv

theorem extDeriv_cutOffEndForm {α : ℂ → OneForm}
    (hα : ContDiffOn ℝ ∞ α d.surface) (R : ℝ) {w : ℂ} (hw : w ∈ openDisc) :
    extDeriv (cutOffEndForm D coord R α) w ![1, Complex.I] =
      endCutoff D coord R w * extDeriv α w ![1, Complex.I] - ∑ i, endMaskFlux D coord α R i w := by
  have hws := DiscBoundaryExpansion.openDisc_subset_surface d hw
  have he : cutOffEndForm D coord R α =ᶠ[𝓝 w] endCutoff D coord R • α := by
    filter_upwards [d.isOpen_compl_punctures.mem_nhds hws.2] with z hz
    exact ite_eq_right hz
  have hd : DifferentiableAt ℝ (endCutoff D coord R) w :=
    ((contDiffOn_endCutoff D coord R).mono (DiscBoundaryExpansion.openDisc_subset_surface d)
      |>.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ α w :=
    (hα.mono (DiscBoundaryExpansion.openDisc_subset_surface d)
      |>.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by simp)
  have hder : extDeriv (cutOffEndForm D coord R α) w = extDeriv (endCutoff D coord R • α) w := by
    simp only [extDeriv, he.fderiv_eq (𝕜 := ℝ)]
  rw [hder, extDeriv_function_smul hd ha]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, fderiv_endCutoff D coord R hws, neg_apply,
    sum_apply, smul_apply]
  have heq :
      (∑ i, deriv Real.smoothTransition (endDepth D coord i w - R) * fderiv ℝ (endDepth D coord i) w 1) *
          α w (fun _ ↦ Complex.I) -
        (∑ i, deriv Real.smoothTransition (endDepth D coord i w - R) *
          fderiv ℝ (endDepth D coord i) w Complex.I) * α w (fun _ ↦ 1) =
        ∑ i, endMaskFlux D coord α R i w := by
    simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold endMaskFlux
    ring
  linear_combination -heq

/-- Stokes on the original punctured source, with one residue for each actual
strip end. The residues are limits of the physical transition-band integrals. -/
theorem integral_extDeriv_eq_sum_endResidues {α : ℂ → OneForm}
    (hα : ContDiffOn ℝ ∞ α d.surface)
    (hi : IntegrableOn (fun w ↦ extDeriv α w ![1, Complex.I]) openDisc)
    (hb : ∀ w ∈ d.surface, w ∈ discBoundary → α w (fun _ ↦ Complex.I * w) = 0)
    (hflux : ∀ R : ℝ, 0 < R → ∀ i, IntegrableOn (endMaskFlux D coord α R i) openDisc)
    (C : Fin (n + 1) → ℝ)
    (hlim : ∀ i, Tendsto (fun R : ℝ ↦ ∫ w in openDisc, endMaskFlux D coord α R i w)
      atTop (𝓝 (C i))) :
    (∫ w in openDisc, extDeriv α w ![1, Complex.I]) = ∑ i, C i := by
  let f (w : ℂ) := extDeriv α w ![1, Complex.I]
  have hmeas (R : ℝ) : AEStronglyMeasurable (endCutoff D coord R) (volume.restrict openDisc) :=
    ((contDiffOn_endCutoff D coord R).continuousOn.mono
      (DiscBoundaryExpansion.openDisc_subset_surface d)).aestronglyMeasurable isOpen_ball.measurableSet
  have hbound (R : ℝ) (hR : 0 ≤ R) : ∀ᵐ w ∂volume.restrict openDisc,
      ‖endCutoff D coord R w * f w‖ ≤ ‖f w‖ := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
    have hc := endCutoff_mem_Icc D coord hR (DiscBoundaryExpansion.openDisc_subset_surface d hw)
    rw [norm_mul, Real.norm_of_nonneg hc.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hc.2
  have hweight (R : ℝ) (hR : 0 ≤ R) : IntegrableOn (fun w ↦ endCutoff D coord R w * f w) openDisc :=
    hi.norm.mono' ((hmeas R).mul hi.aestronglyMeasurable) (hbound R hR)
  have hzero (R : ℝ) (hR : 0 < R) :
      (∫ w in openDisc, endCutoff D coord R w * f w) =
        ∑ i, ∫ w in openDisc, endMaskFlux D coord α R i w := by
    have hs := contDiffOn_cutOffEndForm D coord hR.le hα
    have hz : (∫ w in openDisc, extDeriv (cutOffEndForm D coord R α) w ![1, Complex.I]) = 0 := by
      apply integral_extDeriv_openDisc_eq_zero hs.continuousOn
        ((hs.mono ball_subset_closedBall).of_le (by simp))
        (integrableOn_extDeriv_openDisc (hs.of_le (by simp)))
      intro w hw
      by_cases hp : w ∈ range d.puncture
      · simp only [cutOffEndForm, extendAtPunctures, ite_eq_left hp,
          ]
        rfl
      · have hws : w ∈ d.surface := ⟨sphere_subset_closedBall hw, hp⟩
        rw [cutOffEndForm, extendAtPunctures_eq d hws, ContinuousAlternatingMap.smul_apply, hb w hws hw,
          smul_zero]
    rw [setIntegral_congr_fun isOpen_ball.measurableSet
      (fun w hw ↦ extDeriv_cutOffEndForm D coord hα R hw),
      integral_sub (hweight R hR.le) (integrable_finsetSum _ (fun i _ ↦ hflux R hR i)),
      integral_finsetSum _ (fun i _ ↦ hflux R hR i)] at hz
    exact sub_eq_zero.mp hz
  have hleft : Tendsto (fun R : ℝ ↦ ∫ w in openDisc, endCutoff D coord R w * f w)
      atTop (𝓝 (∫ w in openDisc, f w)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (F := fun R w ↦ endCutoff D coord R w * f w) (f := f) (fun w ↦ ‖f w‖)
      (Eventually.of_forall fun R ↦ (hmeas R).mul hi.aestronglyMeasurable)
      ((eventually_ge_atTop (0 : ℝ)).mono fun R hR ↦ hbound R hR) hi.norm
    exact Eventually.of_forall fun w ↦ tendsto_const_nhds.congr'
      ((endCutoff_eventually_one D coord w).mono fun R hR ↦ by
        change endCutoff D coord R w = 1 at hR
        change f w = endCutoff D coord R w * f w
        rw [hR, one_mul])
  have hright := tendsto_finsetSum Finset.univ (fun i _ ↦ hlim i)
  apply tendsto_nhds_unique hleft
  refine hright.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (hzero R hR).symm

end JainFirst.Unconditional.Extraction.EnergyArea
