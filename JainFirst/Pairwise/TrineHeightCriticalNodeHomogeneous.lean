module

public import JainFirst.Pairwise.TrineHeightCriticalNodeConfinement
public import JainFirst.Pairwise.TrineHeightCriticalNodeSource
public import JainFirst.Pairwise.TrineHeightCriticalNeckAnnularArea
public import JainFirst.Pairwise.TrineHeightCriticalChartWindow
public import JainFirst.Pairwise.TrineHeightCriticalClassAnchor
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary

/-!
# Whole-neck convergence in the actual homogeneous frame

The original critical first-disc witness produces a small image on the
entire annulus between a fixed bubble radius and a fixed outer radius.
The adapted chart, shell bounds, area bounds and outer anchor are all
constructed. A first-exit argument establishes chart confinement before
the long-annulus estimate is used. No new subsequence is selected.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "hω" => isSymplectic_trineProductForm
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

private theorem homogeneousSource_neck_small_of_chart
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d)
    {F N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : N → TrineProduct) (p : N)
    (X : ActualBoundaryNeckChart (F := F) (chordFlowStraightenedData D hω) upper i p)
    (hp : i p = input.val chordStart)
    (hLabel : range i = if upper then chordFlow D 0 1 ⁻¹' globalEquators else globalTrine)
    {η : ℝ} (hη : 0 < η) :
    ∃ b > 0, b ≤ 1 / 2 ∧ ∃ R > 0, ∀ᶠ n in atTop,
      ∀ z : ℂ, 0 ≤ z.im → 2 * w.scale n * R ≤ ‖z‖ → ‖z‖ ≤ b →
        dist ((P.homogeneousSource (w.sub n)).complexMap
          (boundaryAffine upper (w.center n).re 1 z)) (input.val chordStart) < η := by
  obtain ⟨R₀, hR₀, δ, hδ, C, hC, hChart⟩ :=
    X.exists_physicalBall_middle_estimate trineSpatialInclusion_isometry
      contMDiff_trineSpatialInclusion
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
    P.homogeneousSource_shell_image_small w d hd hθ
  obtain ⟨R₂, hR₂, hArea⟩ := w.exists_homogeneous_annulus_area_small hω d hd
    (P.physicalFirstBubble_full_area w) hτ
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
      let E := ∫ z in S, boundaryAreaDensity trineProductForm v boundaryHalfPlane z
      have hAE := hnArea r b (ha₂.trans hr.1) hb1
      have hi : IntegrableOn (boundaryAreaDensity trineProductForm v boundaryHalfPlane) S := hAE.1
      have hE : E < τ := hAE.2
      have hsmallE : b ^ 2 + E < δ := by linarith only [hbSq, hE, hτδ, hδ]
      have hImage' : MapsTo v S (ball (i p) R₀) := by
        intro z hz
        rw [hp]
        exact (hImage (by simpa only [sub_zero] using hz)).trans_le hrR
      have hc := hChart hr0 hb hbX hv hsm hCR hvL hImage' hi hsmallE
        x (by simpa only [sub_zero] using hx) y (by simpa only [sub_zero] using hy)
      have hq : b ^ 2 + E ≤ (θ / C) ^ 2 := by
        nlinarith only [hbSq, hE, hτθ, sq_nonneg (θ / C)]
      have hsqrt : Real.sqrt (b ^ 2 + E) ≤ θ / C :=
        (Real.sqrt_le_left (div_nonneg hθ.le hC.le)).2 hq
      have hprod : C * Real.sqrt (b ^ 2 + E) ≤ θ := by
        simpa only [mul_comm] using (le_div_iff₀ hC).1 hsqrt
      exact hc.trans hprod
  intro z hz hza hzb
  exact (hconfine ⟨hz, by simpa only [sub_zero] using hza,
    by simpa only [sub_zero] using hzb⟩).trans_le (by linarith only [hrη, hr₀])

/-- The actual homogeneous critical neck converges uniformly to the
retained initial chord point on its entire exterior annulus. The chart,
mass and image estimates are produced from the same physical first disc. -/
theorem homogeneousSource_neck_small
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) {η : ℝ} (hη : 0 < η) :
    ∃ b > 0, b ≤ 1 / 2 ∧ ∃ R > 0, ∀ᶠ n in atTop,
      ∀ z : ℂ, 0 ≤ z.im → 2 * w.scale n * R ≤ ‖z‖ → ‖z‖ ≤ b →
        dist ((P.homogeneousSource (w.sub n)).complexMap
          (boundaryAffine upper (w.center n).re 1 z)) (input.val chordStart) < η := by
  cases upper with
  | false =>
      let i := (B false).embedding
      have hLabel : range i = globalTrine := trineArcBrane_support false
      obtain ⟨p, hp⟩ : input.val chordStart ∈ range i := hLabel.symm ▸ input.property.1
      obtain ⟨X⟩ := exists_actualBoundaryNeckChart (chordFlowStraightenedData D hω) false
        ambientForm_nondegenerate (trineArcBrane_lagrangian false) p
      exact homogeneousSource_neck_small_of_chart P w d hd i p X hp hLabel hη
  | true =>
      let i := chordFlow D 1 0 ∘ (B true).embedding
      have hLabel : range i = chordFlow D 0 1 ⁻¹' globalEquators := by
        have hRange : range (B true).embedding = globalEquators := trineArcBrane_support true
        rw [chordFlowReverse_range D hω, hRange]
      have hq : input.val chordStart ∈ chordFlow D 0 1 ⁻¹' globalEquators := by
        change chordFlow D 0 1 (input.val chordStart) ∈ globalEquators
        exact chord_eq_flow D ambientForm_nondegenerate input chordFinish ▸ input.property.2.1
      obtain ⟨p, hp⟩ : input.val chordStart ∈ range i := hLabel.symm ▸ hq
      obtain ⟨X⟩ := exists_actualBoundaryNeckChart (chordFlowStraightenedData D hω) true
        ambientForm_nondegenerate
          (chordFlowReverse_lagrangianEmbedding D hω (trineArcBrane_lagrangian true) 1) p
      exact homogeneousSource_neck_small_of_chart P w d hd i p X hp hLabel hη

end JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile
