module

public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The actual almost complex coefficient in a normalized stationary chart

The coefficient is Tau Ceti's literal differential conjugation. Its smoothness
is inherited from the maintained chart-pushforward theorem, and its value at
the center is conjugation by the prescribed native frame.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

variable (J : SmoothAlmostComplexStructure I M)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)

/-- The actual differential-conjugated coordinate coefficient is smooth. -/
theorem contDiffOn_partialChartStructure :
    ContDiffOn ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) ψ.target :=
  J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn

omit [I.Boundaryless] in
/-- At a chart center, the coefficient is conjugation by the actual chart frame. -/
theorem partialChartStructure_center {x : M} (hx : x ∈ ψ.source) (hzero : ψ x = 0)
    (v : W) :
    J.chartPushforward ψ.toOpenPartialHomeomorph 0 v =
      partialChartFrame ψ x hx (J.toEndomorphism x ((partialChartFrame ψ x hx).symm v)) := by
  have hsymm : ψ.symm 0 = x := by
    rw [← hzero]
    exact ψ.left_inv hx
  change mfderiv I 𝓘(ℝ, W) ψ (ψ.symm 0)
    (J.toEndomorphism (ψ.symm 0) (mfderiv 𝓘(ℝ, W) I ψ.symm 0 v)) = _
  rw [hsymm]
  erw [← hzero, ← partialChartFrame_symm_apply ψ x hx v,
    ← partialChartFrame_toContinuousLinearMap ψ x hx]
  rfl

omit [I.Boundaryless] in
/-- Prescribing the center frame prescribes the exact constant principal part. -/
theorem partialChartStructure_center_of_frame {x : M} (hx : x ∈ ψ.source)
    (hzero : ψ x = 0) (e : TangentSpace I x ≃L[ℝ] W)
    (he : partialChartFrame ψ x hx = e) :
    J.chartPushforward ψ.toOpenPartialHomeomorph 0 =
      e.toContinuousLinearMap.comp ((J.toEndomorphism x).comp e.symm.toContinuousLinearMap) := by
  ext v
  rw [partialChartStructure_center J ψ hx hzero v, he]
  rfl

/-- A genuine coordinate ball with compact closure inside the chart target and
the smooth coefficient required by the completed nonlinear section. -/
theorem exists_partialChartStructure_ball {x : M} (hx : x ∈ ψ.source) (hzero : ψ x = 0) :
    ∃ r > (0 : ℝ), closedBall 0 r ⊆ ψ.target ∧
      ContDiffOn ℝ ∞ (J.chartPushforward ψ.toOpenPartialHomeomorph) (ball 0 r) := by
  have hcenter : (0 : W) ∈ ψ.target := hzero ▸ ψ.map_source hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ψ.open_target 0 hcenter
  have hc : closedBall (0 : W) (ε / 2) ⊆ ψ.target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hsub
  exact ⟨ε / 2, half_pos hε, hc,
    (contDiffOn_partialChartStructure J ψ).mono (ball_subset_closedBall.trans hc)⟩

end JainFirst.Floer.V4
