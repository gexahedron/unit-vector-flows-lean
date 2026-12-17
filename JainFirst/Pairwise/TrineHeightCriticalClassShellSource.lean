module

public import JainFirst.Pairwise.TrineHeightCriticalClassShell

/-!
# Uniform small shell images on the retained first-disc sequence

The physical witness fixes the centre, scale and boundary orientation.
The chart-free derivative estimate supplies the shell hypothesis of
the metric first-exit argument, directly for that original sequence.
No chart containment, node matching or neck estimate is assumed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.StripCompactness.PhysicalFirstBubbleWitness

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

end JainFirst.StripCompactness.PhysicalFirstBubbleWitness

namespace JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Every fixed-modulus shell of the entire retained physical neck has
arbitrarily small image, uniformly in its radius and in the source index.
This is the shell input to the metric first-exit theorem. -/
theorem physicalFirstDisc_shell_image_small
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) {η : ℝ} (hη : 0 < η) :
    ∃ b > 0, b ≤ 1 / 2 ∧ ∃ R > 0, ∀ᶠ n in atTop,
      ∀ r ∈ Icc (2 * w.scale n * R) b,
      ∀ x ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * w.scale n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
      ∀ y ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * w.scale n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        r / 2 ≤ ‖y‖ → ‖y‖ ≤ r →
        dist ((P.shiftedSource (w.sub n)).complexMap (boundaryAffine upper (w.center n).re 1 x))
          ((P.shiftedSource (w.sub n)).complexMap (boundaryAffine upper (w.center n).re 1 y)) < η := by
  let κ := η / (4 * (Real.pi + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨b₀, hb₀, R, hR, hgrad⟩ := P.physicalFirstBubble_scaled_gradient_small w hκ
  let b := min b₀ (1 / 2)
  have hb : 0 < b := lt_min hb₀ (by norm_num)
  have hbb₀ : b ≤ b₀ := min_le_left _ _
  have hbhalf : b ≤ 1 / 2 := min_le_right _ _
  refine ⟨b, hb, hbhalf, R, hR, hgrad.mono fun n hn r hr x hx hxr hxr' y hy hyr hyr' ↦ ?_⟩
  let a := max (2 * w.scale n * R) (r / 2)
  have ha₀ : 0 < 2 * w.scale n * R := by
    have hs := w.scale_pos n
    positivity
  have ha : 0 < a := ha₀.trans_le (le_max_left _ _)
  have har : r ≤ 2 * a := by
    have h := le_max_right (2 * w.scale n * R) (r / 2)
    change r / 2 ≤ a at h
    linarith
  let f := trineSpatialInclusion ∘ (P.shiftedSource (w.sub n)).complexMap ∘
    boundaryAffine upper (w.center n).re 1
  have hread (z : ℂ) (hz : 0 ≤ z.im) (hzr : ‖z‖ ≤ r) :=
    boundaryAffine_unit_readout_derivative (P.shiftedSource (w.sub n))
      (trineSpatialInclusion_isImmersion.contMDiff.of_le (by simp))
      upper (w.center n).re hz (show ‖z‖ < 1 by linarith [hr.2])
  have hder (z : ℂ) (hz : 0 ≤ z.im) (hza : a ≤ ‖z‖) (hzr : ‖z‖ ≤ r) :
      ‖z‖ * ‖fderivWithin ℝ f boundaryHalfPlane z‖ ≤ κ := by
    have hmap : boundaryAffine upper (w.center n).re 1 z ∈ complexStrip :=
      boundaryAffine_mem_strip upper (w.center n).re zero_le_one (by norm_num)
        ⟨hz, mem_closedBall_zero_iff.2 (show ‖z‖ ≤ (1 : ℝ) by linarith [hr.2])⟩
    have hdist := w.disc_unit_boundaryAffine_dist_center d hd n z
    have hzmin : 2 * w.scale n * R ≤ ‖z‖ := (le_max_left _ _).trans hza
    have h := hn _ hmap (by rw [hdist]; exact hzmin)
      (by rw [hdist]; exact hzr.trans (hr.2.trans hbb₀))
    change ‖z‖ * ‖fderivWithin ℝ
      (trineSpatialInclusion ∘ (P.shiftedSource (w.sub n)).complexMap ∘
        boundaryAffine upper (w.center n).re 1) boundaryHalfPlane z‖ ≤ κ
    rw [(hread z hz hzr).2]
    simpa only [hdist] using h.le
  have h := halfAnnulus_norm_sub_le_of_scaled_derivative ha hκ.le har
    (fun z hz _ hzr ↦ (hread z hz hzr).1) hder
    (show 0 ≤ x.im ∧ a ≤ ‖x‖ ∧ ‖x‖ ≤ r from ⟨hx.1, max_le hx.2.1 hxr, hxr'⟩)
    (show 0 ≤ y.im ∧ a ≤ ‖y‖ ∧ ‖y‖ ≤ r from ⟨hy.1, max_le hy.2.1 hyr, hyr'⟩)
  have hsmall : 2 * (Real.pi + 1) * κ < η := by
    have heq : 2 * (Real.pi + 1) * κ = η / 2 := by dsimp [κ]; field_simp; ring
    rw [heq]
    linarith
  rw [← trineSpatialInclusion_isometry.dist_eq, dist_eq_norm]
  exact h.trans_lt hsmall

end JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile
