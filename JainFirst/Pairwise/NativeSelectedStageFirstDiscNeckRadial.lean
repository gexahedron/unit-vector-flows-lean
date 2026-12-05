module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckAnchor
import all JainFirst.Floer.NativeStripBoundaryScaleDiscClass
import all JainFirst.StripBubble3Boundary
import all JainFirst.Floer.StripCore

/-! # Physical radial control and the actual marked node

This applies the previously proved geometric neck engine to the same actual
ordinary-stage critical source, original branes and physical first-disc witness.
No target containment, neck estimate or marked-node identity is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "I₃" => sphereProductModel (Dart E)

variable {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
  {u : ℕ → Strip D input output} (P : CriticalBoundaryProfile G u)

/-- The literal original radial neck image condition, with the physical
centre and scale of the actual first-disc witness. -/
def PhysicalRadialNeckControl {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi)) (q : (Dart E → UnitSphere)) : Prop :=
  ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ z ∈ boundaryHalfPlane, 2 * w.scale n * R ≤ ‖z‖ → ‖z‖ ≤ b →
      dist ((P.shiftedSource (w.sub n)).complexMap
        (boundaryAffine upper (w.center n).re 1 z)) q < η

omit [Fintype V] [DecidableEq E] in
/-- The actual forward time map returns homogeneous radial neck
control to the original physical principal chord value. -/
theorem physicalRadialNeckControl_of_homogeneous {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (hNeck : ∀ η > (0 : ℝ), ∃ b > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ boundaryHalfPlane, 2 * w.scale n * R ≤ ‖z‖ → ‖z‖ ≤ b →
        dist ((P.homogeneousSource (w.sub n)).complexMap
          (boundaryAffine upper (w.center n).re 1 z)) (input.val chordStart) < η) :
    P.PhysicalRadialNeckControl w (input.val (if upper then chordFinish else chordStart)) := by
  intro η hη
  let F : ChordInterval × (Dart E → UnitSphere) → (Dart E → UnitSphere) := fun q ↦ chordFlow D 0 q.1 q.2
  have hF : Continuous F := (chordFlow_contMDiff D (sphereProductForm_isSymplectic (Dart E)).isNondegenerate).continuous.comp
    ((continuous_const.prodMk (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hF) η hη
  obtain ⟨b₀, hb₀, R, hR, hN⟩ := hNeck δ hδ
  let b := min (min b₀ (1 / 2)) (δ / 2)
  have hb : 0 < b := lt_min (lt_min hb₀ (by norm_num)) (half_pos hδ)
  have hbb₀ : b ≤ b₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hb1 : b ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hbδ : b ≤ δ / 2 := min_le_right _ _
  let t₀ : ChordInterval := if upper then chordFinish else chordStart
  have hchord : F (t₀, input.val chordStart) = input.val t₀ :=
    chord_eq_flow D (sphereProductForm_isSymplectic (Dart E)).isNondegenerate input t₀
  refine ⟨b, hb, R, hR, hN.mono fun n hn z hz hzR hzb ↦ ?_⟩
  let g := boundaryAffine upper (w.center n).re 1
  have hmap : g z ∈ complexStrip :=
    boundaryAffine_mem_strip upper (w.center n).re (R := 1) zero_le_one (by norm_num)
      ⟨hz, mem_closedBall_zero_iff.2 (show ‖z‖ ≤ (1 : ℝ) by linarith)⟩
  let t : ChordInterval := ⟨(g z).im, hmap⟩
  have htime : dist t t₀ < δ := by
    change |(g z).im - (t₀ : ℝ)| < δ
    have heq : |(g z).im - (t₀ : ℝ)| = |z.im| := by
      cases upper <;> simp [g, t₀, boundaryAffine, chordStart, chordFinish]
    rw [heq]
    exact ((abs_im_le_norm z).trans hzb).trans_lt (by linarith)
  have hp := hn z hz hzR (hzb.trans hbb₀)
  have h := huc (show dist
      (t, (P.homogeneousSource (w.sub n)).complexMap (g z))
      (t₀, input.val chordStart) < δ by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨htime, hp⟩)
  rw [hchord] at h
  change dist (chordFlow D 0 (g z).im ((P.homogeneousSource (w.sub n)).complexMap (g z)))
    (input.val t₀) < η at h
  dsimp only [homogeneousSource] at h
  rw [chordFlowStraightenedStrip_complexMap_recover (sphereProductForm_isSymplectic (Dart E))
    (P.shiftedSource (w.sub n)) hmap] at h
  exact h

omit [Fintype V] [DecidableEq E] in
/-- A radial neck estimate identifies the marked value of the actual
disc, using its original affine rescaling convergence at one fixed large
normalized radius. No marked-point identity is assumed. -/
theorem physicalFirstDisc_marked_node_of_radial {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) {q : (Dart E → UnitSphere)}
    (hNeck : P.PhysicalRadialNeckControl w q) : q = d.val 1 := by
  apply eq_of_forall_dist_le
  intro η hη
  have hthird : 0 < η / 3 := div_pos hη (by norm_num)
  obtain ⟨b, hb, R, hR, hN⟩ := hNeck (η / 3) hthird
  obtain ⟨T, hT, hTail⟩ := eventually_small_disc_exterior d.val.closedMap hthird
  let Z := max (2 * R) T + 1
  have hZ : 0 < Z := by dsimp [Z]; positivity
  have hZR : 2 * R ≤ Z := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hZT : T ≤ Z := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hz : (Z : ℂ) ∈ boundaryHalfPlane := by simp [boundaryHalfPlane]
  have hnorm : ‖(Z : ℂ)‖ = Z := by simp [abs_of_pos hZ]
  have hExt : boundaryScaleCayley (Z : ℂ) hz ∈ boundaryScaleExterior T := by
    change T * ‖1 - (boundaryScaleCayley (Z : ℂ) hz).val‖ ≤
      ‖1 + (boundaryScaleCayley (Z : ℂ) hz).val‖
    rw [boundaryScaleCayley_radius, hnorm]
    exact mul_le_mul_of_nonneg_right hZT (norm_nonneg _)
  have htail := hTail _ hExt
  change dist (d.val (boundaryScaleCayley (Z : ℂ) hz).val) (d.val 1) < η / 3 at htail
  rw [boundaryScaleCayley_coe] at htail
  have hconv := (w.disc_rescaling_convergence (sphereProductInclusion_isometry (Dart E)) d hd).tendsto_at hz
  have hClose := hconv.eventually (ball_mem_nhds _ hthird)
  have hsmall : ∀ᶠ n in atTop, w.scale n * Z < b :=
    (show Tendsto (fun n ↦ w.scale n * Z) atTop (𝓝 0) by
      simpa only [zero_mul] using w.scale_tendsto_zero.mul_const Z).eventually (gt_mem_nhds hb)
  obtain ⟨n, hnN, hnC, hnS⟩ := (hN.and (hClose.and hsmall)).exists
  have hscaledNorm : ‖((w.scale n * Z : ℝ) : ℂ)‖ = w.scale n * Z := by
    simp [abs_of_pos (w.scale_pos n), abs_of_pos hZ]
  have hRadius : 2 * w.scale n * R ≤ ‖((w.scale n * Z : ℝ) : ℂ)‖ := by
    rw [hscaledNorm]
    nlinarith [mul_le_mul_of_nonneg_left hZR (w.scale_pos n).le]
  have hN' := hnN ((w.scale n * Z : ℝ) : ℂ) (by simp [boundaryHalfPlane]) hRadius
    (by rw [hscaledNorm]; exact hnS.le)
  have heq : boundaryAffine upper (w.center n).re 1 ((w.scale n * Z : ℝ) : ℂ) =
      boundaryAffine upper (w.center n).re (w.scale n) (Z : ℂ) := by
    cases upper <;> simp [boundaryAffine, Complex.ofReal_mul]
  rw [heq] at hN'
  have h₁ := dist_triangle q
    ((P.shiftedSource (w.sub n)).complexMap
      (boundaryAffine upper (w.center n).re (w.scale n) (Z : ℂ))) (d.val 1)
  have h₂ := dist_triangle
    ((P.shiftedSource (w.sub n)).complexMap
      (boundaryAffine upper (w.center n).re (w.scale n) (Z : ℂ)))
    (d.val (((Z : ℂ) - Complex.I) / ((Z : ℂ) + Complex.I))) (d.val 1)
  change dist ((P.shiftedSource (w.sub n)).complexMap
    (boundaryAffine upper (w.center n).re (w.scale n) (Z : ℂ)))
    (d.val (((Z : ℂ) - Complex.I) / ((Z : ℂ) + Complex.I))) < η / 3 at hnC
  rw [dist_comm _ q] at hN'
  linarith


end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
