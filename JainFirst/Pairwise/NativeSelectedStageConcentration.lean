module

public import JainFirst.Pairwise.NativeSelectedStageProfileMatching
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Floer.GraphStageDiscEnergy
public import JainFirst.Floer.GraphStageSphereArea
public import JainFirst.HamiltonianFirstBubble
public import JainFirst.Floer.ScaledStripData
public import JainFirst.StripBubbleLocalSphere
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripNativeConcentration
import all JainFirst.StripCompactnessRescaling

/-!
# Actual graph-stage boundary concentration costs

The original density near either graph-stage boundary pays at least `2π`
for every concentration point. The literal ambient sphere inclusion and
actual vertex/stage branes produce the first physical bubble; the retained
shrinking footprint pays for its full area. No mass budget or bubble tree
is assumed, and the compatible datum may be arbitrary.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeStageConcentration

open Floer Floer.V4 StripCompactness NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "form" => sphereProductForm Dt
local notation "hω" => sphereProductForm_isSymplectic Dt
local notation "incl" => sphereProductInclusion Dt
local notation "B" => NativeInterface.V2.graphBranes G φ Floer.V2.Label.vertex
local notation "SB" s => nativeStageBrane s

variable {s : Finset E} {datum : StripData (sphereProductForm (Dart E))}
  {input output : HamiltonianChord datum G.vertexConstraint (edgeStage s)}

/-- Positive original-density mass in every small ball at one source point. -/
def Concentrates (u : ℕ → Strip datum input output) (z : ℂ) : Prop :=
  ∃ χ > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ n in atTop,
    χ ≤ ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w

omit [Fintype V] [DecidableEq E] in
/-- Concentration is retained on every cofinal source subsequence. -/
theorem Concentrates.subsequence
    {u : ℕ → Strip datum input output} {z : ℂ} (h : Concentrates u z)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    Concentrates (u ∘ σ) z := by
  obtain ⟨χ, hχ, hm⟩ := h
  exact ⟨χ, hχ, fun r hr ↦ hσ.eventually (hm r hr)⟩

include φ in
/-- Boundary concentration constructs the complete physical first-bubble
witness using the fixed actual sphere-product inclusion and the original labels. -/
theorem exists_physicalFirstBubble_of_concentration
    (u : ℕ → Strip datum input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (upper : Bool) {z : ℂ} (hz : z.im = if upper then 1 else 0)
    (hm : Concentrates u z) :
    Nonempty (PhysicalFirstBubbleWitness u incl upper z A) := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (SB s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (SB s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (SB s).model ∞ (SB s).carrier := (nativeStageBrane_valid s).1
  obtain ⟨χ, hχ, hm⟩ := hm
  cases upper with
  | false =>
      exact exists_physicalFirstBubble_of_boundary_concentration hω
        (sphereProductInclusion_isometry Dt).isEmbedding (sphereProductInclusion_isImmersion Dt)
        (graphBranes_valid G φ Floer.V2.Label.vertex).2.1 false (range_vertexBraneParam G φ).symm
        u hz hχ hm hA
  | true =>
      exact exists_physicalFirstBubble_of_boundary_concentration hω
        (sphereProductInclusion_isometry Dt).isEmbedding (sphereProductInclusion_isImmersion Dt)
        (nativeStageBrane_valid s).2.1 true (range_nativeStageParam s).symm
        u hz hχ hm hA

include φ in
omit [DecidableEq E] in
/-- Each actual first component at either graph boundary costs at least
`2π`, using its own frozen tame structure and original native support. -/
theorem physicalFirstBubble_two_pi_le_area
    {upper : Bool} {z : ℂ} {A : ℝ} {u : ℕ → Strip datum input output}
    (w : PhysicalFirstBubbleWitness u incl upper z A) :
    2 * Real.pi ≤ w.component.area form := by
  have hQ := datum.freezeSmooth_tames (if upper then 1 else 0)
  cases hcomponent : w.component with
  | inl v =>
    have hnc : ∃ x y, v.val x ≠ v.val y := by
      simpa only [hcomponent, PhysicalFirstBubbleComponent.Nonconstant] using w.nonconstant
    have hv := graphStageSphere_four_pi_le_area_of_tame hQ v hnc
    have htwo : 2 * Real.pi ≤ v.area form :=
      (by linarith [Real.pi_pos] : 2 * Real.pi ≤ 4 * Real.pi).trans hv
    simpa only [hcomponent, PhysicalFirstBubbleComponent.area] using htwo
  | inr d =>
    have hnc : d.val.Nonconstant := by
      simpa only [hcomponent, PhysicalFirstBubbleComponent.Nonconstant] using w.nonconstant
    have hd : 2 * Real.pi ≤ d.val.area form := by
      cases upper with
      | false => exact GraphCoefficients.graphVertexDisc_two_pi_le_area_of_tame G φ hQ d hnc
      | true => exact graphStageDisc_two_pi_le_area_of_tame s hQ d hnc
    simpa only [hcomponent, PhysicalFirstBubbleComponent.area] using hd

omit [Fintype V] [DecidableEq E] in
private theorem physicalFirstBubble_chart_dist
    {upper : Bool} {z₀ : ℂ} {A : ℝ} {u : ℕ → Strip datum input output}
    (w : PhysicalFirstBubbleWitness u incl upper z₀ A)
    (n : ℕ) (z : ℂ) :
    dist (w.component.chart upper (w.center n) (w.scale n) z) (w.center n) =
      |w.scale n| * ‖z‖ := by
  cases h : w.component <;> cases upper <;>
    simp [PhysicalFirstBubbleComponent.chart, dist_eq_norm, Real.norm_eq_abs]

omit [Fintype V] [DecidableEq E] in
/-- The retained full-area footprint lies in every fixed ball about its
actual attaching point eventually. No additional footprint selection is made. -/
theorem physicalFirstBubble_eventually_footprint_subset_ball
    {upper : Bool} {z₀ : ℂ} {A : ℝ} {u : ℕ → Strip datum input output}
    (w : PhysicalFirstBubbleWitness u incl upper z₀ A)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, w.component.chart upper (w.center n) (w.scale n) ''
      (w.component.locus ∩ closedBall 0 ((n : ℝ) + 1)) ⊆ ball z₀ r := by
  have hsmall : Tendsto (fun n ↦ |w.scale n| * ((n : ℝ) + 1) + dist (w.center n) z₀)
      atTop (𝓝 0) := by
    simpa only [add_zero] using w.shrinking.add
      (tendsto_iff_dist_tendsto_zero.1 w.center_tendsto)
  filter_upwards [hsmall.eventually (gt_mem_nhds hr)] with n hn z hz
  obtain ⟨a, ha, rfl⟩ := hz
  apply mem_ball.2
  calc
    dist (w.component.chart upper (w.center n) (w.scale n) a) z₀ ≤
        dist (w.component.chart upper (w.center n) (w.scale n) a) (w.center n) +
          dist (w.center n) z₀ := dist_triangle _ _ _
    _ ≤ |w.scale n| * ((n : ℝ) + 1) + dist (w.center n) z₀ := by
      rw [physicalFirstBubble_chart_dist]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.1 ha.2) (abs_nonneg _)) le_rfl
    _ < r := hn

omit [Fintype V] [DecidableEq E] in
/-- The same actual bubble area is paid inside every neighborhood of its
attaching point, whenever that original local mass has an eventual upper bound. -/
theorem physicalFirstBubble_area_le_eventual_local_mass
    {upper : Bool} {z₀ : ℂ} {A : ℝ} {u : ℕ → Strip datum input output}
    (w : PhysicalFirstBubbleWitness u incl upper z₀ A)
    {r C : ℝ} (hr : 0 < r)
    (hC : ∀ᶠ n in atTop, ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z ≤ C) :
    w.component.area form ≤ C := by
  apply le_of_tendsto w.full_mass
  filter_upwards [w.strictMono.tendsto_atTop.eventually hC,
    physicalFirstBubble_eventually_footprint_subset_ball w hr] with n hn hsub
  have hle := setIntegral_mono_set (u (w.sub n)).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u (w.sub n)).complexDensity_nonneg) (Eventually.of_forall hsub)
  rw [native_mass_inter_strip _ measurableSet_ball] at hle
  exact hle.trans hn

include φ in
/-- Every fixed neighborhood of an actual boundary concentration eventually
contains more than any prescribed number strictly below the sharp disc cost. -/
theorem boundary_concentration_eventually_local_mass
    (u : ℕ → Strip datum input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (upper : Bool) {z : ℂ} (hz : z.im = if upper then 1 else 0)
    (hm : Concentrates u z) {r C : ℝ} (hr : 0 < r)
    (hC : C < 2 * Real.pi) :
    ∀ᶠ n in atTop, C < ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w := by
  by_contra hb
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
  obtain ⟨w⟩ := exists_physicalFirstBubble_of_concentration φ (u ∘ σ)
    (fun n ↦ hA (σ n)) upper hz (hm.subsequence hσ.tendsto_atTop)
  have hbound := physicalFirstBubble_area_le_eventual_local_mass w hr
    (Eventually.of_forall fun n ↦ le_of_not_gt (hbad n))
  exact hC.not_ge ((physicalFirstBubble_two_pi_le_area φ w).trans hbound)

end JainFirst.Pairwise.NativeStageConcentration
