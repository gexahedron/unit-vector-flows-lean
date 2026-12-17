module

public import JainFirst.Unconditional.CompactCompositionInverse.Axes

/-! Uniform continuity in the chart coordinate on the full time interval and a common bound for its vertical derivative. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


namespace MiddleChart

variable {g : HamiltonianChord P L₀ L₁} (N : MiddleChart P g)

theorem field_control (hω : form.IsNondegenerate) :
    ∃ B ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t ∈ Width, ∀ x : E, ‖x‖ ≤ r →
      let A := fun u ↦ N.field hω (t,u)
      DifferentiableAt ℝ A x ∧ ‖A x‖ ≤ B ∧ ‖fderiv ℝ A x‖ ≤ B ∧ ‖A x - A 0‖ ≤ ε := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (N.chart.open_target.mem_nhds N.at_zero)
  let K := Width ×ˢ closedBall (0 : E) r
  let F := N.field hω
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs (q : ℝ × E) (hq : q ∈ K) : ContDiffAt ℝ ∞ F q :=
    (N.field_smooth hω).contDiffAt ((isOpen_univ.prod N.chart.open_target).mem_nhds
      (show q ∈ univ ×ˢ N.chart.target from ⟨mem_univ _,hB hq.2⟩))
  have hC : ContinuousOn F K := fun q hq ↦ (hs _ hq).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun q ↦ (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ E)) K :=
    fun q hq ↦ (((hs q hq).fderiv_right (m := ∞) (by simp)).continuousAt.clm_comp
      continuousAt_const).continuousWithinAt
  obtain ⟨C,hc'⟩ := hc.exists_bound_of_continuousOn hC
  obtain ⟨D,hd'⟩ := hc.exists_bound_of_continuousOn
    (f := fun q ↦ (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ E)) hD
  refine ⟨max 0 (max C D),le_max_left _ _,?_⟩
  intro ε hε
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hC) ε hε
  refine ⟨min r (η/2),by positivity,?_⟩
  intro t ht x hx A
  have hm : (t,x) ∈ K := ⟨ht,mem_closedBall_zero_iff.mpr (hx.trans (min_le_left _ _))⟩
  have hA : DifferentiableAt ℝ A x :=
    ((hs _ hm).comp (f := fun u : E ↦ (t,u)) x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
      (by simp)
  have he : fderiv ℝ A x = (fderiv ℝ F (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    chartFibreFDeriv_eq_comp_inr ((hs _ hm).differentiableAt (by simp))
  refine ⟨hA,(hc' _ hm).trans ((le_max_left _ _).trans (le_max_right _ _)),?_,?_⟩
  · rw [he]
    exact (hd' _ hm).trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [← dist_eq_norm]
    have hdist : dist (t,x) (t,(0:E)) < η := by
      rw [Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)]
      exact lt_of_le_of_lt (hx.trans (min_le_right _ _)) (half_lt_self hη)
    exact (hu (x := (t,x)) hm (y := (t,(0:E))) ⟨ht,mem_closedBall_self hr.le⟩ hdist).le

end MiddleChart

end JainFirst.Unconditional.CompactCompositionInverse
