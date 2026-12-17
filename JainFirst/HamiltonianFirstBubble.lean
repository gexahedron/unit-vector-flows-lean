module

public import JainFirst.HamiltonianDiscFirstBubble
public import JainFirst.HamiltonianSphereFirstBubble
public import JainFirst.NativeStripDensityBound
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripCompactnessRescaling
import all JainFirst.StripBubbleAccounting

/-!
# An actual physical first bubble from boundary concentration

The original native concentration mass yields genuine blow-up centers in the
straightened equation. Closed-source Hofer normalization and its trichotomy then
construct a physical sphere or disc, with its actual original-source charts,
all jets and full-area footprints. No scales, limiting map or convergence are
supplied to the concentration theorem.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}


/-- Actual boundary derivative blow-up constructs the physical first component
and all its geometric readouts. Hofer scales and the branch are selected here. -/
theorem exists_physicalFirstBubble_of_boundary_derivative_blowup
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    (u : ℕ → Strip P input output)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hz₀ : z₀.im = if upper then 1 else 0) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ
      (e ∘ (chordFlowStraightenedStrip hω (u n)).complexMap) complexStrip (z n)‖)
      atTop atTop)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    Nonempty (PhysicalFirstBubbleWitness u e upper z₀ A) := by
  let u₀ (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ (u₀ n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (u₀ n).complexMap_smooth)
  have hzS : z₀ ∈ complexStrip := isClosed_complexStrip.mem_of_tendsto hlim
    (Eventually.of_forall hz)
  obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, _, hscale⟩ :=
    exists_normalized_strip_scales
      (fun n ↦ ((hf n).continuousOn_fderivWithin uniqueDiffOn_complexStrip (by simp)).norm)
      (fun _ _ _ ↦ norm_nonneg _) hz hzS hlim hblow
  obtain ⟨τ, hτ, hp | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
  · obtain ⟨w⟩ := exists_physicalFirstBubble_of_infinite_boundary_distances
      (u := fun n ↦ u (τ n)) (upper := upper) hω he he'
      (hc.comp hτ.tendsto_atTop) hz₀ hp.1 hp.2
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
      (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (τ n))
    exact ⟨w.precompose hτ⟩
  · obtain ⟨b, hb, hgap, _⟩ := hl
    have hi := im_eq_zero_of_finite_lower_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) hgap
    have hu : upper = false := by
      cases upper with
      | false => rfl
      | true => have hz₁ : z₀.im = 1 := hz₀; linarith
    subst upper
    obtain ⟨w⟩ := exists_physicalFirstBubble_of_finite_boundary_distance hω he he' hL false hlabel
      (fun n ↦ u (τ n)) (fun n ↦ hcS (τ n)) (hc.comp hτ.tendsto_atTop) hz₀
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
      hb hgap (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (τ n))
    exact ⟨w.precompose hτ⟩
  · obtain ⟨b, hb, hgap, _⟩ := ht
    have hi := im_eq_one_of_finite_upper_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) hgap
    have hu : upper = true := by
      cases upper with
      | false => have hz₁ : z₀.im = 0 := hz₀; linarith
      | true => rfl
    subst upper
    obtain ⟨w⟩ := exists_physicalFirstBubble_of_finite_boundary_distance hω he he' hL true hlabel
      (fun n ↦ u (τ n)) (fun n ↦ hcS (τ n)) (hc.comp hτ.tendsto_atTop) hz₀
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
      hb hgap (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (τ n))
    exact ⟨w.precompose hτ⟩

/-- A positive native concentration mass at the actual selected boundary point
constructs a genuine first bubble for arbitrary Hamiltonian perturbation, including
all physical rescaling jets and original-density full-area footprints. -/
theorem exists_physicalFirstBubble_of_boundary_concentration
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    (u : ℕ → Strip P input output) {z₀ : ℂ}
    (hz₀ : z₀.im = if upper then 1 else 0) {δ : ℝ} (hδ : 0 < δ)
    (hmass : ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    Nonempty (PhysicalFirstBubbleWitness u e upper z₀ A) := by
  let u₀ (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  have hmass₀ : ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u₀ n).complexDensity z := by
    simpa only [u₀, chordFlowStraightenedStrip_complexDensity] using hmass
  obtain ⟨τ, z, hτ, hz, hlim, hblow⟩ :=
    exists_native_blowup_centers_of_concentrated_mass he he' (fun _ _ ↦ rfl) u₀ hδ hmass₀
  obtain ⟨w⟩ := exists_physicalFirstBubble_of_boundary_derivative_blowup hω he he' hL upper hlabel
    (fun n ↦ u (τ n)) hz hz₀ hlim hblow (fun n ↦ hA (τ n))
  exact ⟨w.precompose hτ⟩

end JainFirst.StripCompactness
