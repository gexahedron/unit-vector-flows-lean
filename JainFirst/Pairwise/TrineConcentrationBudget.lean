module

public import JainFirst.Pairwise.TrineHeightSelectedBubbleFree
public import JainFirst.StripBubbleLocalSphere
import all JainFirst.StripNativeConcentration
import all JainFirst.StripCompactnessRescaling

/-!
# Sharp local costs of actual trine concentration

The original density near a boundary concentration point pays at least
`2π` in the lower-limit sense. At an interior concentration point it pays
at least `4π`. These local costs are obtained from the actual first-bubble
footprints and the local-mass sphere extraction, without an energy-accounting
or bubble-tree hypothesis. They apply to arbitrary native trine data.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "hω" => isSymplectic_trineProductForm
local notation "B" => trineArcBrane

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- Positive original-density mass in every small ball at one source point. -/
def TrineStripConcentration (u : ℕ → Strip D input output) (z : ℂ) : Prop :=
  ∃ χ > (0 : ℝ), ∀ r > (0 : ℝ), ∀ᶠ n in atTop,
    χ ≤ ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w

/-- Concentration is retained on every cofinal source subsequence. -/
theorem TrineStripConcentration.subsequence
    {u : ℕ → Strip D input output} {z : ℂ} (h : TrineStripConcentration u z)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    TrineStripConcentration (u ∘ σ) z := by
  obtain ⟨χ, hχ, hm⟩ := h
  exact ⟨χ, hχ, fun r hr ↦ hσ.eventually (hm r hr)⟩

/-- Boundary concentration constructs the complete physical first-bubble
witness using the fixed actual trine inclusion and the original labels. -/
theorem exists_trinePhysicalFirstBubble_of_concentration
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (upper : Bool) {z : ℂ} (hz : z.im = if upper then 1 else 0)
    (hm : TrineStripConcentration u z) :
    Nonempty (PhysicalFirstBubbleWitness u trineSpatialInclusion upper z A) := by
  obtain ⟨χ, hχ, hm⟩ := hm
  cases upper with
  | false =>
      exact exists_physicalFirstBubble_of_boundary_concentration hω
        trineSpatialInclusion_isometry.isEmbedding trineSpatialInclusion_isImmersion
        (trineArcBrane_lagrangian false) false (trineArcBrane_support false).symm
        u hz hχ hm hA
  | true =>
      exact exists_physicalFirstBubble_of_boundary_concentration hω
        trineSpatialInclusion_isometry.isEmbedding trineSpatialInclusion_isImmersion
        (trineArcBrane_lagrangian true) true (trineArcBrane_support true).symm
        u hz hχ hm hA

private theorem physicalFirstBubble_chart_dist
    {upper : Bool} {z₀ : ℂ} {A : ℝ} {u : ℕ → Strip D input output}
    (w : PhysicalFirstBubbleWitness u trineSpatialInclusion upper z₀ A)
    (n : ℕ) (z : ℂ) :
    dist (w.component.chart upper (w.center n) (w.scale n) z) (w.center n) =
      |w.scale n| * ‖z‖ := by
  cases h : w.component <;> cases upper <;>
    simp [PhysicalFirstBubbleComponent.chart, dist_eq_norm, Real.norm_eq_abs]

/-- The retained full-area footprint lies in every fixed ball about its
actual attaching point eventually. No additional footprint selection is made. -/
theorem trinePhysicalFirstBubble_eventually_footprint_subset_ball
    {upper : Bool} {z₀ : ℂ} {A : ℝ} {u : ℕ → Strip D input output}
    (w : PhysicalFirstBubbleWitness u trineSpatialInclusion upper z₀ A)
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

/-- The same actual bubble area is paid inside every neighborhood of its
attaching point, whenever that original local mass has an eventual upper bound. -/
theorem trinePhysicalFirstBubble_area_le_eventual_local_mass
    {upper : Bool} {z₀ : ℂ} {A : ℝ} {u : ℕ → Strip D input output}
    (w : PhysicalFirstBubbleWitness u trineSpatialInclusion upper z₀ A)
    {r C : ℝ} (hr : 0 < r)
    (hC : ∀ᶠ n in atTop, ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z ≤ C) :
    w.component.area trineProductForm ≤ C := by
  apply le_of_tendsto w.full_mass
  filter_upwards [w.strictMono.tendsto_atTop.eventually hC,
    trinePhysicalFirstBubble_eventually_footprint_subset_ball w hr] with n hn hsub
  have hle := setIntegral_mono_set (u (w.sub n)).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u (w.sub n)).complexDensity_nonneg) (Eventually.of_forall hsub)
  rw [native_mass_inter_strip _ measurableSet_ball] at hle
  exact hle.trans hn

/-- Every fixed neighborhood of an actual boundary concentration eventually
contains more than any prescribed number strictly below the sharp disc cost. -/
theorem trine_boundary_concentration_eventually_local_mass
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (upper : Bool) {z : ℂ} (hz : z.im = if upper then 1 else 0)
    (hm : TrineStripConcentration u z) {r C : ℝ} (hr : 0 < r)
    (hC : C < 2 * Real.pi) :
    ∀ᶠ n in atTop, C < ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w := by
  by_contra hb
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
  obtain ⟨w⟩ := exists_trinePhysicalFirstBubble_of_concentration (u ∘ σ)
    (fun n ↦ hA (σ n)) upper hz (hm.subsequence hσ.tendsto_atTop)
  have hbound := trinePhysicalFirstBubble_area_le_eventual_local_mass w hr
    (Eventually.of_forall fun n ↦ le_of_not_gt (hbad n))
  exact hC.not_ge ((trinePhysicalFirstBubble_two_pi_le_area w).trans hbound)

end JainFirst.Pairwise.TrineAmbient
