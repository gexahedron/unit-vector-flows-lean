module

public import JainFirst.Pairwise.TrineHeightCriticalClassSource
public import JainFirst.StripBubble3Footprints
import all JainFirst.HamiltonianFirstBubbleData
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Small original exterior mass at a fixed bubble radius

When an actual first component exhausts the source energy, a sufficiently
large fixed compact window in its own coordinates leaves arbitrarily
little original strip energy outside its physical image. The radius is
chosen before the source index and no further subsequence is taken.
This gives the energy input for the entire annulus between the bubble
scale and a fixed neighbourhood of the concentration point.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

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

namespace PhysicalFirstBubbleWitness

/-- A fixed compact bubble window, on the same original physical source. -/
def fixedFootprint (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (R : ℝ) (n : ℕ) : Set ℂ :=
  w.component.chart upper (w.center n) (w.scale n) ''
    (w.component.locus ∩ closedBall 0 R)

theorem isClosed_component_locus (w : PhysicalFirstBubbleWitness u e upper z₀ A) :
    IsClosed w.component.locus := by
  cases w.component with
  | inl s => exact isClosed_univ
  | inr d => exact isClosed_le continuous_const Complex.continuous_im

theorem isCompact_fixedFootprint
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) (R : ℝ) (n : ℕ) :
    IsCompact (w.fixedFootprint R n) := by
  apply ((isCompact_closedBall (0 : ℂ) R).inter_left w.isClosed_component_locus).image
  cases w.component with
  | inl s =>
      change Continuous (fun z : ℂ ↦ w.center n + w.scale n • z)
      fun_prop
  | inr d =>
      cases upper
      · change Continuous (fun z : ℂ ↦ w.center n + w.scale n • z)
        fun_prop
      · change Continuous (fun z : ℂ ↦ w.center n - w.scale n • z)
        fun_prop

/-- Exact energy subtraction holds at every fixed bubble radius. -/
theorem fixedFootprint_complement_mass
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) (R : ℝ) (n : ℕ) :
    (∫ z in (w.fixedFootprint R n)ᶜ, (u (w.sub n)).complexDensity z) =
      (u (w.sub n)).energy - ∫ z in w.fixedFootprint R n, (u (w.sub n)).complexDensity z := by
  have h := integral_add_compl (w.isCompact_fixedFootprint R n).measurableSet
    (u (w.sub n)).integrable_complexDensity
  rw [(u (w.sub n)).integral_complexDensity] at h
  linarith

/-- The actual component area is exhausted by fixed compact normalized windows. -/
theorem compact_window_area_tendsto
    (w : PhysicalFirstBubbleWitness u e upper z₀ A) :
    Tendsto (fun m : ℕ ↦ ∫ z in w.component.locus ∩ closedBall 0 ((m : ℝ) + 1),
      boundaryAreaDensity form w.limit w.component.locus z)
      atTop (𝓝 (w.component.area form)) := by
  have hL := w.isClosed_component_locus.measurableSet
  have h := tendsto_integral_closedBall_nat (w.area_integrable.integrable_indicator hL)
  simpa only [setIntegral_indicator hL, integral_indicator hL, inter_comm, ← w.area_eq] using h

/-- A sufficiently large fixed bubble window leaves arbitrarily little
original source energy, uniformly on all its complementary subsets. -/
theorem exists_fixedFootprint_uniform_small_complement
    (w : PhysicalFirstBubbleWitness u e upper z₀ A)
    (hFull : ∀ n, (u (w.sub n)).energy ≤ w.component.area form)
    {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ S : Set ℂ, S ⊆ (w.fixedFootprint R n)ᶜ →
      (∫ z in S, (u (w.sub n)).complexDensity z) < η := by
  have harea := w.compact_window_area_tendsto.eventually
    (lt_mem_nhds (show w.component.area form - η / 2 < w.component.area form by linarith))
  obtain ⟨m, hm⟩ := harea.exists
  let R : ℝ := (m : ℝ) + 1
  have hK : IsCompact (w.component.locus ∩ closedBall (0 : ℂ) R) :=
    (isCompact_closedBall _ _).inter_left w.isClosed_component_locus
  have hmass := (w.compact_mass _ hK inter_subset_left).eventually
    (lt_mem_nhds (show w.component.area form - η <
      ∫ z in w.component.locus ∩ closedBall 0 R,
        boundaryAreaDensity form w.limit w.component.locus z by dsimp [R]; linarith))
  refine ⟨R, by dsimp [R]; positivity, hmass.mono fun n hn S hS ↦ ?_⟩
  have hle : (∫ z in S, (u (w.sub n)).complexDensity z) ≤
      ∫ z in (w.fixedFootprint R n)ᶜ, (u (w.sub n)).complexDensity z :=
    setIntegral_mono_set (u (w.sub n)).integrable_complexDensity.integrableOn
      (Eventually.of_forall (u (w.sub n)).complexDensity_nonneg) (Eventually.of_forall hS)
  rw [w.fixedFootprint_complement_mass R n] at hle
  change w.component.area form - η <
    ∫ z in w.fixedFootprint R n, (u (w.sub n)).complexDensity z at hn
  linarith [hFull n]

end PhysicalFirstBubbleWitness

end JainFirst.StripCompactness

namespace JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile

open Floer StripCompactness

/-- The critical profile produces small physical neck energy at one
fixed normalized radius, on the original first-disc subsequence. -/
theorem physicalFirstBubble_small_fixed_exterior
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)
    {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi)) {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ S : Set ℂ, S ⊆ (w.fixedFootprint R n)ᶜ →
      (∫ z in S, (P.shiftedSource (w.sub n)).complexDensity z) < η :=
  w.exists_fixedFootprint_uniform_small_complement (P.physicalFirstBubble_full_area w) hη

end JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile
