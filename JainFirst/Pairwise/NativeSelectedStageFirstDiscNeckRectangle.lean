module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRadial
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckRectangleGeometry

/-! # The literal original rectangular neck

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

open JainFirst.Pairwise.TrineAmbient
local notation "Square" => ChordInterval × ChordInterval



local notation "I₃" => sphereProductModel (Dart E)

variable {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
  {u : ℕ → Strip D input output} (P : CriticalBoundaryProfile G u)

/-- The actual shrinking rectangular exterior stays uniformly near the
marked value of this same physical first-disc witness. -/
def PhysicalDiscNeckControl {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0))) : Prop :=
  ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ z ∈ trineCriticalDiscExterior upper (w.center n).re (w.scale n) R,
      dist z (stripParameter P.point.re, chordParameter P.point.im) < ρ →
        dist ((P.shiftedSource (w.sub n)).map z) (d.val 1) < η

omit [Fintype V] [DecidableEq E] in
/-- Physical radial control produces the actual compact-square exterior
neck estimate, on the original centres, scales, and source sequence. -/
theorem physicalFirstDisc_neckControl_of_radial {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d)
    (hNeck : P.PhysicalRadialNeckControl w (d.val 1)) :
    P.PhysicalDiscNeckControl w d := by
  intro η hη
  obtain ⟨b, hb, R, hR, hN⟩ := hNeck η hη
  let t₀ := chordParameter P.point.im
  let z₀ : Square := (stripParameter P.point.re, t₀)
  have him : P.point.im = if upper then 1 else 0 := w.disc_point_im d hd
  have htime : (t₀ : ℝ) = P.point.im := by
    dsimp only [t₀]
    rw [him]
    cases upper <;> norm_num [chordParameter]
  have hread : trineCriticalSquareRead z₀ = P.point := by
    rw [trineCriticalSquareRead_node]
    apply Complex.ext
    · rfl
    · exact htime
  obtain ⟨ρ₀, hρ₀, hlocal⟩ := Metric.continuousAt_iff.1
    (trineCriticalSquareRead_continuousAt P.point.re t₀) (b / 2) (half_pos hb)
  have hfinite : ∀ᶠ z : Square in 𝓝 z₀, (z.1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (stripParameter_val_mem_Ioo P.point.re))
  obtain ⟨ρ₁, hρ₁, hlocalFinite⟩ := Metric.mem_nhds_iff.1 hfinite
  have hcenter : ∀ᶠ n in atTop, dist (w.center n) P.point < b / 2 :=
    w.center_tendsto.eventually (ball_mem_nhds _ (half_pos hb))
  have hscale : ∀ᶠ n in atTop, w.scale n * (2 * R) < 1 :=
    (show Tendsto (fun n ↦ w.scale n * (2 * R)) atTop (𝓝 0) by
      simpa only [zero_mul] using w.scale_tendsto_zero.mul_const (2 * R)).eventually
      (gt_mem_nhds zero_lt_one)
  refine ⟨min ρ₀ ρ₁, lt_min hρ₀ hρ₁, 2 * R, by positivity, ?_⟩
  filter_upwards [hN, hcenter, hscale] with n hn hc hs
  intro z hz hzz
  have hzFinite : (z.1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    hlocalFinite (hzz.trans_le (min_le_right _ _))
  let s := finiteStripParameter (z.1 : ℝ)
  have hsread : stripParameter s = z.1 := stripParameter_finiteStripParameter z.1 hzFinite
  let ξ := trineCriticalUnitCoordinate upper (w.center n).re s z.2
  have hξH : ξ ∈ boundaryHalfPlane := trineCriticalUnitCoordinate_halfPlane _ _ _ _
  have hξR : 2 * w.scale n * R ≤ ‖ξ‖ := by
    have h := trineCriticalDiscExterior_radius_le
      (mul_nonneg (w.scale_pos n).le (by positivity : 0 ≤ 2 * R)) hs.le
      (show (stripParameter s, z.2) ∈ trineCriticalDiscExterior upper
        (w.center n).re (w.scale n) (2 * R) by simpa only [hsread] using hz)
    nlinarith only [h]
  have hξnorm : ‖ξ‖ = dist (trineCriticalSquareRead z) (w.center n) := by
    rw [trineCriticalUnitCoordinate_norm]
    congr 1
    apply Complex.ext
    · rfl
    · exact (w.boundary_center d hd n).symm
  have hξb : ‖ξ‖ ≤ b := by
    rw [hξnorm]
    have hnear := hlocal (hzz.trans_le (min_le_left _ _))
    rw [hread] at hnear
    have htri := dist_triangle (trineCriticalSquareRead z) P.point (w.center n)
    rw [dist_comm (w.center n)] at hc
    linarith
  have h := hn ξ hξH hξR hξb
  rw [trineCriticalUnitCoordinate_read] at h
  have hvalue : (P.shiftedSource (w.sub n)).complexMap (⟨s, (z.2 : ℝ)⟩ : ℂ) =
      (P.shiftedSource (w.sub n)).map z := by
    change (P.shiftedSource (w.sub n)).map (stripParameter s, chordParameter (z.2 : ℝ)) = _
    rw [hsread, show chordParameter (z.2 : ℝ) = z.2 from
      projIcc_of_mem zero_le_one z.2.property]
  exact hvalue ▸ h


end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
