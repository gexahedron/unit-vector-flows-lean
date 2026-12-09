module

public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckAnchor
public import JainFirst.Pairwise.TrineHeightCriticalNodeConfinement
public import JainFirst.Pairwise.TrineHeightCriticalNodeSource
public import JainFirst.Pairwise.NativeSelectedStageFirstDiscNeckArea
public import JainFirst.Pairwise.TrineHeightCriticalChartWindow
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart

/-! # Whole-neck convergence from actual graph branes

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

local notation "hω" => (sphereProductForm_isSymplectic (Dart E))
local notation "I₃" => sphereProductModel (Dart E)

variable {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}
  {u : ℕ → Strip D input output} (P : CriticalBoundaryProfile G u)

include φ in
private theorem homogeneousSource_neck_small_of_chart
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d)
    {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : N → (Dart E → UnitSphere)) (p : N)
    (X : ActualBoundaryNeckChart (F := F) (chordFlowStraightenedData D hω) upper i p)
    (hp : i p = input.val chordStart)
    (hLabel : range i = if upper then chordFlow D 0 1 ⁻¹' (edgeStage stage) else G.vertexConstraint)
    {η : ℝ} (hη : 0 < η) :
    ∃ b > 0, b ≤ 1 / 2 ∧ ∃ R > 0, ∀ᶠ n in atTop,
      ∀ z : ℂ, 0 ≤ z.im → 2 * w.scale n * R ≤ ‖z‖ → ‖z‖ ≤ b →
        dist ((P.homogeneousSource (w.sub n)).complexMap
          (boundaryAffine upper (w.center n).re 1 z)) (input.val chordStart) < η := by
  obtain ⟨R₀, hR₀, δ, hδ, C, hC, hChart⟩ :=
    X.exists_physicalBall_middle_estimate (sphereProductInclusion_isometry (Dart E))
      (sphereProductInclusion_isImmersion (Dart E)).contMDiff
  let r₀ := min R₀ η
  have hr₀ : 0 < r₀ := lt_min hR₀ hη
  have hrR : r₀ ≤ R₀ := min_le_left _ _
  have hrη : r₀ ≤ η := min_le_right _ _
  let θ := r₀ / 20
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθr : 10 * θ < r₀ := by dsimp [θ]; linarith
  let τ := min (δ / 4) ((θ / C) ^ 2 / 4)
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτδ : τ ≤ δ / 4 := min_le_left _ _
  have hτθ : τ ≤ (θ / C) ^ 2 / 4 := min_le_right _ _
  obtain ⟨b₀, hb₀, hb₀half, R₁, hR₁, hShell⟩ :=
    P.homogeneousSource_shell_image_small (φ := φ) w d hd hθ
  obtain ⟨R₂, hR₂, hArea⟩ := (PhysicalNeckGeometry.exists_homogeneous_annulus_area_small w) hω d hd
    (P.physicalFirstBubble_full_area (φ := φ) w) hτ
  let b := min b₀ (min X.radius (Real.sqrt τ))
  have hb : 0 < b := lt_min hb₀ (lt_min X.radius_pos (Real.sqrt_pos.2 hτ))
  have hbb₀ : b ≤ b₀ := min_le_left _ _
  have hbX : b ≤ X.radius := (min_le_right _ _).trans (min_le_left _ _)
  have hbτ : b ≤ Real.sqrt τ := (min_le_right _ _).trans (min_le_right _ _)
  have hbhalf : b ≤ 1 / 2 := hbb₀.trans hb₀half
  have hb1 : b < 1 := hbhalf.trans_lt (by norm_num)
  have hbSq : b ^ 2 ≤ τ := by
    have hs := Real.sq_sqrt hτ.le
    nlinarith [Real.sqrt_nonneg τ]
  let R := max R₁ R₂
  have hR : 0 < R := hR₁.trans_le (le_max_left _ _)
  have hR₁R : R₁ ≤ R := le_max_left _ _
  have hR₂R : R₂ ≤ R := le_max_right _ _
  have hsmall : ∀ᶠ n in atTop, 2 * w.scale n * R < b := by
    have ht : Tendsto (fun n ↦ 2 * w.scale n * R) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (w.scale_tendsto_zero.const_mul 2).mul_const R
    exact ht.eventually (gt_mem_nhds hb)
  have hAnchor : ∀ᶠ n in atTop,
      dist ((P.homogeneousSource (w.sub n)).complexMap
        (boundaryAffine upper (w.center n).re 1 (b : ℂ))) (input.val chordStart) < θ :=
    (P.homogeneousSource_outer_anchor_tendsto w hb).eventually (ball_mem_nhds _ hθ)
  refine ⟨b, hb, hbhalf, R, hR, ?_⟩
  filter_upwards [hShell, hArea, hsmall, hAnchor] with n hnShell hnArea hnSmall hnAnchor
  let v := (P.homogeneousSource (w.sub n)).complexMap ∘ boundaryAffine upper (w.center n).re 1
  let a := 2 * w.scale n * R
  have ha : 0 < a := by have hs := w.scale_pos n; dsimp [a]; positivity
  have ha₁ : 2 * w.scale n * R₁ ≤ a :=
    mul_le_mul_of_nonneg_left hR₁R (by have hs := w.scale_pos n; positivity)
  have ha₂ : 2 * w.scale n * R₂ ≤ a :=
    mul_le_mul_of_nonneg_left hR₂R (by have hs := w.scale_pos n; positivity)
  have hg : Continuous (boundaryAffine upper (w.center n).re 1) := by
    cases upper
    · change Continuous (fun z : ℂ ↦ ((w.center n).re : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change Continuous (fun z : ℂ ↦ ((w.center n).re : ℂ) + Complex.I - (1 : ℂ) * z)
      fun_prop
  have hv : Continuous v := (P.homogeneousSource (w.sub n)).complexMap_continuous.comp hg
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) I₃ 3 v (boundaryHalfPlane ∩ ball 0 1) :=
    ((P.homogeneousSource (w.sub n)).boundaryAffine_unit_smooth upper (w.center n).re).of_le
      (by simp)
  have hCR (z : ℂ) (hz : z ∈ boundaryHalfPlane ∩ ball 0 1) :
      mfderivWithin 𝓘(ℝ, ℂ) I₃ v boundaryHalfPlane z Complex.I =
        ((chordFlowStraightenedData D hω).complexStructure.freezeSmooth
          (if upper then 1 - z.im else z.im)) (v z)
          (mfderivWithin 𝓘(ℝ, ℂ) I₃ v boundaryHalfPlane z (1 : ℂ)) := by
    simpa only [v, Function.comp_apply] using
      (P.homogeneousSource (w.sub n)).boundaryAffine_unit_equationWithin
        (fun _ _ ↦ rfl) upper (w.center n).re hz
  have hvL (z : ℂ) (_hz : z ∈ ball (0 : ℂ) 1) (him : z.im = 0) : v z ∈ range i := by
    rw [hLabel]
    exact (P.homogeneousSource (w.sub n)).boundaryAffine_boundary upper (w.center n).re 1 him
  have hconfine : MapsTo v {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ b}
      (ball (input.val chordStart) (r₀ / 2)) := by
    apply halfAnnulus_mapsTo_ball_of_shell_and_confined_middle ha hnSmall.le rfl hθ hθr
      hv.continuousOn
    · simpa only [v, zero_add, Function.comp_apply] using hnAnchor
    · intro r hr x hx hxr hxr' y hy hyr hyr'
      simp only [sub_zero] at hx hxr hxr' hy hyr hyr'
      exact (hnShell r ⟨ha₁.trans hr.1, hr.2.trans hbb₀⟩
        x ⟨hx.1, ha₁.trans hx.2.1, hx.2.2.trans hbb₀⟩ hxr hxr'
        y ⟨hy.1, ha₁.trans hy.2.1, hy.2.2.trans hbb₀⟩ hyr hyr').le
    · intro r hr hImage x hx y hy
      have hr0 : 0 < r := ha.trans_le hr.1
      let S := {z : ℂ | 0 ≤ z.im ∧ r ≤ ‖z‖ ∧ ‖z‖ ≤ b}
      let massE := ∫ z in S, boundaryAreaDensity (sphereProductForm (Dart E)) v boundaryHalfPlane z
      have hAE := hnArea r b (ha₂.trans hr.1) hb1
      have hi : IntegrableOn (boundaryAreaDensity (sphereProductForm (Dart E)) v boundaryHalfPlane) S := hAE.1
      have hE : massE < τ := hAE.2
      have hsmallE : b ^ 2 + massE < δ := by linarith only [hbSq, hE, hτδ, hδ]
      have hImage' : MapsTo v S (ball (i p) R₀) := by
        intro z hz
        rw [hp]
        exact (hImage (by simpa only [sub_zero] using hz)).trans_le hrR
      have hc := hChart hr0 hb hbX hv hsm hCR hvL hImage' hi hsmallE
        x (by simpa only [sub_zero] using hx) y (by simpa only [sub_zero] using hy)
      have hq : b ^ 2 + massE ≤ (θ / C) ^ 2 := by
        nlinarith only [hbSq, hE, hτθ, sq_nonneg (θ / C)]
      have hsqrt : Real.sqrt (b ^ 2 + massE) ≤ θ / C :=
        (Real.sqrt_le_left (div_nonneg hθ.le hC.le)).2 hq
      have hprod : C * Real.sqrt (b ^ 2 + massE) ≤ θ := by
        simpa only [mul_comm] using (le_div_iff₀ hC).1 hsqrt
      exact hc.trans hprod
  intro z hz hza hzb
  exact (hconfine ⟨hz, by simpa only [sub_zero] using hza,
    by simpa only [sub_zero] using hzb⟩).trans_le (by linarith only [hrη, hr₀])

include φ in
/-- The actual homogeneous critical neck converges uniformly to the
retained initial chord point on its entire exterior annulus. The chart,
mass and image estimates are produced from the same physical first disc. -/
theorem homogeneousSource_neck_small
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource (sphereProductInclusion (Dart E))
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then (edgeStage stage) else G.vertexConstraint)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) {η : ℝ} (hη : 0 < η) :
    ∃ b > 0, b ≤ 1 / 2 ∧ ∃ R > 0, ∀ᶠ n in atTop,
      ∀ z : ℂ, 0 ≤ z.im → 2 * w.scale n * R ≤ ‖z‖ → ‖z‖ ≤ b →
        dist ((P.homogeneousSource (w.sub n)).complexMap
          (boundaryAffine upper (w.center n).re 1 z)) (input.val chordStart) < η := by
  let B := graphBranes G φ Floer.V2.Label.vertex
  let S := nativeStageBrane stage
  let : B.model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : IsManifold B.model ∞ B.carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : S.model.Boundaryless := by change (nativeStageModel stage).Boundaryless; infer_instance
  let : IsManifold S.model ∞ S.carrier := (nativeStageBrane_valid stage).1
  cases upper with
  | false =>
      let i := vertexBraneParam G φ
      have hLabel : range i = G.vertexConstraint := range_vertexBraneParam G φ
      obtain ⟨p, hp⟩ : input.val chordStart ∈ range i := hLabel.symm ▸ input.property.1
      obtain ⟨X⟩ := exists_actualBoundaryNeckChart (chordFlowStraightenedData D hω) false
        (sphereProductForm_isSymplectic (Dart E)).isNondegenerate (graphBranes_valid G φ Floer.V2.Label.vertex).2.1 p
      exact homogeneousSource_neck_small_of_chart (φ := φ) P w d hd i p X hp hLabel hη
  | true =>
      let i := chordFlow D 1 0 ∘ nativeStageParam stage
      have hLabel : range i = chordFlow D 0 1 ⁻¹' (edgeStage stage) := by
        have hRange : range (nativeStageParam stage) = (edgeStage stage) := range_nativeStageParam stage
        rw [chordFlowReverse_range D hω, hRange]
      have hq : input.val chordStart ∈ chordFlow D 0 1 ⁻¹' (edgeStage stage) := by
        change chordFlow D 0 1 (input.val chordStart) ∈ (edgeStage stage)
        exact chord_eq_flow D (sphereProductForm_isSymplectic (Dart E)).isNondegenerate input chordFinish ▸ input.property.2.1
      obtain ⟨p, hp⟩ : input.val chordStart ∈ range i := hLabel.symm ▸ hq
      obtain ⟨X⟩ := exists_actualBoundaryNeckChart (chordFlowStraightenedData D hω) true
        (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
          (chordFlowReverse_lagrangianEmbedding D hω (nativeStageBrane_valid stage).2.1 1) p
      exact homogeneousSource_neck_small_of_chart (φ := φ) P w d hd i p X hp hLabel hη


end JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile
