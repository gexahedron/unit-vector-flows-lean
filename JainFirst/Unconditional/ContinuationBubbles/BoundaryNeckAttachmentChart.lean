module

public import JainFirst.LagrangianBoundaryEnergy
public import JainFirst.StripEndscDarboux
import all JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates

/-! The actual tame graph and its genuine Lagrangian admit a centered
boundary chart in which the exact pushed structure is standard along the
whole real trace. A small closed ball has one fixed coercive standard
form for the annular estimate, and one positive comparison constant for
the original graph area. No standardization of the original area is
assumed or needed. -/

@[expose] public noncomputable section

open Filter Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "n" => finrank ℝ F
local notation "V" => BoundaryCoordinates n

/-- Genuine compatible boundary chart data for the half-annulus
estimate. Straightening is for the actual entire native trace, not only
its tangent at the center. -/
theorem exists_neck_adapted_boundary_chart
    (hω : form.IsNondegenerate) (hT : form.Tames J)
    {j : N → M} (hj : hω.IsLagrangianEmbedding I' j) (p : N) :
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) (r : ℝ),
      j p ∈ ψ.source ∧ ψ (j p) = 0 ∧ 0 < r ∧ closedBall 0 r ⊆ ψ.target ∧
      ψ.toOpenPartialHomeomorph.IsImage (range j) (boundaryPlane n) ∧
      (∀ z ∈ ψ.target ∩ (boundaryPlane n : Set V),
        J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n) ∧
      (∀ z ∈ closedBall (0 : V) r, ∀ v : V,
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ stripEndSymplecticForm n v
          (J.chartPushforward ψ.toOpenPartialHomeomorph z v)) ∧
      ∃ c > 0, ∀ z ∈ closedBall (0 : V) r, ∀ v : V,
        c * ‖v‖ ^ 2 ≤ boundaryChartForm form ψ z
          ![v,J.chartPushforward ψ.toOpenPartialHomeomorph z v] := by
  obtain ⟨ψ,hp,h0,hPlane,hAd,hStd⟩ := exists_lagrangianBoundaryChart hω hT hj p
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  have h0T : (0 : V) ∈ ψ.target := h0 ▸ ψ.map_source hp
  have hA0 : A 0 = boundaryStandardComplex n := hStd 0 ⟨h0T,(boundaryPlane n).zero_mem⟩
  have hC : ContinuousAt (fun z : V ↦ ‖A z - boundaryStandardComplex n‖) 0 :=
    ((hAd.continuousOn.continuousAt (ψ.open_target.mem_nhds h0T)).sub continuousAt_const).norm
  have hN0 : ‖A 0 - boundaryStandardComplex n‖ < (1 / 2 : ℝ) := by
    rw [hA0,sub_self,norm_zero]
    norm_num
  have hNear : ∀ᶠ z in 𝓝 (0 : V), ‖A z - boundaryStandardComplex n‖ < (1 / 2 : ℝ) :=
    hC.tendsto.eventually (Iio_mem_nhds hN0)
  have hBoth : {z : V | z ∈ ψ.target ∧ ‖A z - boundaryStandardComplex n‖ < (1 / 2 : ℝ)} ∈ 𝓝 (0 : V) := by
    filter_upwards [ψ.open_target.mem_nhds h0T,hNear] with z hz hz'
    exact ⟨hz,hz'⟩
  obtain ⟨s,hs,hBs⟩ := Metric.mem_nhds_iff.1 hBoth
  have hK : closedBall (0 : V) (s/2) ⊆ ψ.target :=
    fun _ hz ↦ (hBs (closedBall_subset_ball (by linarith) hz)).1
  refine ⟨ψ,s/2,hp,h0,by linarith,hK,hPlane,hStd,?_,?_⟩
  · intro z hz v
    exact Unconditional.ContinuationWeight.standardComplex_near_coercive
      ((hBs (closedBall_subset_ball (by linarith) hz)).2.le) v
  · obtain ⟨c,_,hc,_,h⟩ := exists_boundaryChart_energy_bounds hT ψ (isCompact_closedBall _ _) hK
    exact ⟨c,hc,fun z hz v ↦ (h z hz v).1⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_neck_adapted_boundary_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_neck_adapted_boundary_chart
