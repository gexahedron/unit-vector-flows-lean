module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckMass
import all JainFirst.HamiltonianFirstBubbleData
import all JainFirst.StripBubble3Boundary

/-! # Elementary geometry of the retained first-bubble footprint

These estimates concern only the actual physical centre, scale, fixed
footprint and the original upper/lower boundary affine map. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}
  {u : ℕ → Floer.Strip D input output} {e : M → W}
  {upper : Bool} {z₀ : ℂ} {A : ℝ}

/-- A fixed normalized window has its literal physical radius about
the retained centre, for both signs of the boundary chart. -/
theorem fixedFootprint_dist_center_le
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) (R : ℝ) (n : ℕ)
    {z : ℂ} (hz : z ∈ w.fixedFootprint R n) :
    dist z (w.center n) ≤ w.scale n * R := by
  obtain ⟨x, hx, rfl⟩ := hz
  have hnorm : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx.2
  have hrad := mul_le_mul_of_nonneg_left hnorm (w.scale_pos n).le
  cases w.component with
  | inl s =>
      simpa [PhysicalFirstBubbleComponent.chart, dist_eq_norm, norm_smul,
        Real.norm_eq_abs, abs_of_pos (w.scale_pos n)] using hrad
  | inr d =>
      cases upper <;>
        simpa [PhysicalFirstBubbleComponent.chart, dist_eq_norm, norm_smul,
          Real.norm_eq_abs, sub_sub_cancel_left, abs_of_pos (w.scale_pos n)] using hrad

/-- A quarter-radius source ball about a neck point avoids the actual
fixed bubble footprint. Its intersection with the strip can be taken later. -/
theorem ball_quarter_dist_subset_fixedFootprint_compl
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) {R : ℝ} (hR : 0 < R)
    (n : ℕ) {z : ℂ} (hz : 2 * w.scale n * R ≤ dist z (w.center n)) :
    ball z (dist z (w.center n) / 4) ⊆ (w.fixedFootprint R n)ᶜ := by
  intro y hy hyF
  have hrad := (PhysicalNeckGeometry.fixedFootprint_dist_center_le w) R n hyF
  have hd : dist y z < dist z (w.center n) / 4 := mem_ball.1 hy
  have hpos : 0 < w.scale n * R := mul_pos (w.scale_pos n) hR
  have htri := dist_triangle z y (w.center n)
  rw [dist_comm z y] at htri
  nlinarith

end JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}
  {u : ℕ → Floer.Strip D input output} {e : M → W}
  {upper : Bool} {z₀ : ℂ} {A : ℝ}

/-- Unit coordinates about the retained physical boundary centre
measure precisely the distance in the original source. -/
theorem disc_unit_boundaryAffine_dist_center
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (d : Floer.HolomorphicDisc I (if upper then L₁ else L₀)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) (n : ℕ) (z : ℂ) :
    dist (boundaryAffine upper (w.center n).re 1 z) (w.center n) = ‖z‖ := by
  have hc := w.boundary_center d hd n
  rw [dist_eq_norm]
  cases upper with
  | false =>
      have heq : boundaryAffine false (w.center n).re 1 z - w.center n = z := by
        apply Complex.ext <;> simp [boundaryAffine, hc]
      rw [heq]
  | true =>
      have heq : boundaryAffine true (w.center n).re 1 z - w.center n = -z := by
        apply Complex.ext <;> simp [boundaryAffine, hc]
      rw [heq, norm_neg]

end JainFirst.Pairwise.NativeSelectedStageFirstDisc.PhysicalNeckGeometry

