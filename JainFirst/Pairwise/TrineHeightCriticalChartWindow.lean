module

public import JainFirst.Pairwise.TrineHeightCriticalChartSmallImage

/-!
# Physical target balls for the boundary neck estimate

A ball in the original target metric supplies the coordinate localization.
The open source window is constructed from the actual map, so no additional
chart-domain hypothesis is needed by the first-exit argument.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Real Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M F N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [TopologicalSpace N] in
/-- One physical target ball and one area threshold control every
confined middle half-annulus of the actual boundary equation. -/
theorem ActualBoundaryNeckChart.exists_physicalBall_middle_estimate
    {D : StripData form} {upper : Bool} {i : N → M} {p : N}
    (X : ActualBoundaryNeckChart (F := F) D upper i p)
    {e : M → W} (he : Isometry e) (he' : ContMDiff I 𝓘(ℝ, W) ∞ e) :
    ∃ R > 0, ∃ δ > 0, ∃ C > 0,
      ∀ ⦃u : ℂ → M⦄ ⦃a b : ℝ⦄, 0 < a → 0 < b → b ≤ X.radius →
        Continuous u → ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ ball 0 1) →
        (∀ z ∈ boundaryHalfPlane ∩ ball 0 1,
          mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
            (D.complexStructure.freezeSmooth (if upper then 1 - z.im else z.im)) (u z)
              (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ))) →
        (∀ z ∈ ball (0 : ℂ) 1, z.im = 0 → u z ∈ range i) →
        MapsTo u {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b} (ball (i p) R) →
        IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
          {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b} →
        b ^ 2 + (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b},
          boundaryAreaDensity form u boundaryHalfPlane z) < δ →
        ∀ w₁ ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * a ≤ ‖z‖ ∧ 3 * ‖z‖ ≤ 2 * b},
        ∀ w₂ ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * a ≤ ‖z‖ ∧ 3 * ‖z‖ ≤ 2 * b},
          dist (u w₁) (u w₂) ≤ C * √(b ^ 2 + ∫ z in
            {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b},
              boundaryAreaDensity form u boundaryHalfPlane z) := by
  let ψ := X.chart
  let U := ψ.source ∩ ψ ⁻¹' ball 0 X.radius
  have hU : IsOpen U :=
    ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
  have hp : i p ∈ U := ⟨X.center_mem, by
    change ψ (i p) ∈ ball 0 X.radius
    rw [X.centered]
    exact mem_ball_self X.radius_pos⟩
  obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  obtain ⟨δ, hδ, C, hC, hneck⟩ := X.exists_area_metric_smallImage he he'
  refine ⟨R, hR, δ, hδ, C, hC, ?_⟩
  intro u a b ha hb hbρ hu hsm hCR hLabel hImage hi hE w₁ hw₁ w₂ hw₂
  let O := ball (0 : ℂ) 1 ∩ u ⁻¹' ψ.source
  have hO : IsOpen O := isOpen_ball.inter (ψ.open_source.preimage hu)
  have hSO : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b} ⊆ O := by
    intro z hz
    have hz' : 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by simpa only [mem_ofPred_eq, sub_zero] using hz
    exact ⟨by simpa only [mem_ball, dist_zero_right] using
      hz'.2.2.trans_lt (hbρ.trans_lt X.radius_lt_one), (hRU (hImage hz')).1⟩
  have hsub : boundaryHalfPlane ∩ O ⊆ boundaryHalfPlane ∩ ball (0 : ℂ) 1 :=
    fun z hz ↦ ⟨hz.1, hz.2.1⟩
  have hK (z : ℂ) (hz : 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b) :
      ψ (u z) ∈ closedBall 0 X.radius := by
    have hz' : 0 ≤ z.im ∧ a ≤ ‖z‖ ∧ ‖z‖ ≤ b := by simpa only [sub_zero] using hz
    exact ball_subset_closedBall (hRU (hImage hz')).2
  have h := hneck ha hb hbρ hO hSO (hsm.mono hsub)
    (fun z hz ↦ hz.2.2) (fun z hz ↦ hCR z (hsub hz))
    (fun z hz ↦ hLabel z hz.1) hK
    (by simpa only [sub_zero] using hi) (by simpa only [sub_zero] using hE)
    w₁ (by simpa only [sub_zero] using hw₁) w₂ (by simpa only [sub_zero] using hw₂)
  simpa only [sub_zero] using h

end JainFirst.StripCompactness
