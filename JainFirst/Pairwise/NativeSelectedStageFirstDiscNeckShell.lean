module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckGradient
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckShellGeometry

/-! # Small images of every original neck shell

This applies the previously proved geometric neck engine to the same actual
ordinary-stage critical source, original branes and physical first-disc witness.
No target containment, neck estimate or marked-node identity is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open PhysicalNeckGeometry

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "I₃" => sphereProductModel (Dart E)

include φ in
/-- Every fixed-modulus shell of the entire retained physical neck has
arbitrarily small image, uniformly in its radius and in the source index.
This is the shell input to the metric first-exit theorem. -/
theorem physicalFirstDisc_shell_image_small
    {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
    {u : ℕ → Strip D input output} (P : CriticalBoundaryProfile G u)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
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
  obtain ⟨b₀, hb₀, R, hR, hgrad⟩ := P.physicalFirstBubble_scaled_gradient_small (φ := φ) w hκ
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
  let f := (sphereProductInclusion (Dart E)) ∘ (P.shiftedSource (w.sub n)).complexMap ∘
    boundaryAffine upper (w.center n).re 1
  have hread (z : ℂ) (hz : 0 ≤ z.im) (hzr : ‖z‖ ≤ r) :=
    boundaryAffine_unit_readout_derivative (P.shiftedSource (w.sub n))
      ((sphereProductInclusion_isImmersion (Dart E)).contMDiff.of_le (by simp))
      upper (w.center n).re hz (show ‖z‖ < 1 by linarith [hr.2])
  have hder (z : ℂ) (hz : 0 ≤ z.im) (hza : a ≤ ‖z‖) (hzr : ‖z‖ ≤ r) :
      ‖z‖ * ‖fderivWithin ℝ f boundaryHalfPlane z‖ ≤ κ := by
    have hmap : boundaryAffine upper (w.center n).re 1 z ∈ complexStrip :=
      boundaryAffine_mem_strip upper (w.center n).re zero_le_one (by norm_num)
        ⟨hz, mem_closedBall_zero_iff.2 (show ‖z‖ ≤ (1 : ℝ) by linarith [hr.2])⟩
    have hdist := (PhysicalNeckGeometry.disc_unit_boundaryAffine_dist_center w) d hd n z
    have hzmin : 2 * w.scale n * R ≤ ‖z‖ := (le_max_left _ _).trans hza
    have h := hn _ hmap (by rw [hdist]; exact hzmin)
      (by rw [hdist]; exact hzr.trans (hr.2.trans hbb₀))
    change ‖z‖ * ‖fderivWithin ℝ
      ((sphereProductInclusion (Dart E)) ∘ (P.shiftedSource (w.sub n)).complexMap ∘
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
  rw [← (sphereProductInclusion_isometry (Dart E)).dist_eq, dist_eq_norm]
  exact h.trans_lt hsmall


end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
