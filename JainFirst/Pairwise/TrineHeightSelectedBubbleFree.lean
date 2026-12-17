module

public import JainFirst.Pairwise.TrineHeightSelectedConservation
public import JainFirst.Pairwise.TrineHeightSelectedNonempty
public import JainFirst.Pairwise.TrineFirstBubbleEnergy
public import JainFirst.StripBubble3Sphere
public import JainFirst.NativeStripDensityBound
import all JainFirst.StripCompactnessRescaling

/-!
# No concentration below the actual trine disc threshold

Interior concentration produces a genuine sphere for the original frozen
structure: straighten the Hamiltonian equation, extract its native sphere,
and return by the actual time map. Its area is at most the original energy
bound. The sphere and boundary-disc bounds therefore remove every selected
concentration point below twice pi.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000

local notation "hω" => isSymplectic_trineProductForm

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}

/-- Positive original-density mass at an interior point constructs a
nonconstant sphere for the actual frozen structure. Its area is bounded by
the original sequence's energy, for any native trine datum. -/
theorem exists_trine_sphere_of_interior_concentration
    (u : ℕ → Strip D input output) {z₀ : ℂ}
    (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ)
    (hmass : ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ s : HolomorphicSphere (D.complexStructure.freezeSmooth z₀.im),
      (∃ x y, s.val x ≠ s.val y) ∧ s.area trineProductForm ≤ A := by
  let u₀ (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  have hmass₀ : ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u₀ n).complexDensity z := by
    simpa only [u₀, chordFlowStraightenedStrip_complexDensity] using hmass
  obtain ⟨σ, z, _, hz, hlim, hblow⟩ :=
    exists_native_blowup_centers_of_concentrated_mass trineSpatialInclusion_isometry.isEmbedding
      trineSpatialInclusion_isImmersion (fun _ _ ↦ rfl) u₀ hδ hmass₀
  obtain ⟨s₀, hnc, harea⟩ := exists_sphere_of_native_interior_derivative_blowup
    hω trineSpatialInclusion_isometry.isEmbedding trineSpatialInclusion_isImmersion
    (fun n ↦ u₀ (σ n)) (fun _ _ ↦ rfl) hz hz₀ hlim hblow
    (fun n ↦ (chordFlowStraightenedStrip_energy hω (u (σ n))).trans_le (hA (σ n)))
  exact ⟨chordFlowBubbleSphere D hω z₀.im s₀,
    (chordFlowBubbleSphere_nonconstant_iff D hω z₀.im s₀).2 hnc,
    (chordFlowBubbleSphere_area D hω z₀.im s₀).trans_le harea⟩

/-- The actual sphere area bound excludes interior concentration below
four pi without a product or time-independent structure assumption. -/
theorem not_trine_interior_concentration_of_energy_lt_four_pi
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hsmall : A < 4 * Real.pi) {z₀ : ℂ} (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) :
    ¬ ∃ δ > 0, ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z := by
  rintro ⟨δ, hδ, hmass⟩
  obtain ⟨s, hnc, harea⟩ := exists_trine_sphere_of_interior_concentration u hz₀ hδ hmass hA
  have hbound := globalTrineProductTame_four_pi_le_sphere_area (D.freezeSmooth_tames z₀.im) s hnc
  exact hbound.not_gt (harea.trans_lt hsmall)

/-- Every finite point of the original closed strip is free of positive
concentration mass below the smaller of the actual sphere and disc costs. -/
theorem not_trine_concentration_of_energy_lt_two_pi
    (u : ℕ → Strip D input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hsmall : A < 2 * Real.pi) {z₀ : ℂ} (hz₀ : z₀ ∈ complexStrip) :
    ¬ ∃ δ > 0, ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z := by
  by_cases h₀ : z₀.im = 0
  · exact not_trine_boundary_concentration_of_energy_lt_two_pi u hA hsmall false h₀
  by_cases h₁ : z₀.im = 1
  · exact not_trine_boundary_concentration_of_energy_lt_two_pi u hA hsmall true h₁
  apply not_trine_interior_concentration_of_energy_lt_four_pi u hA
    (hsmall.trans (by linarith [Real.pi_pos]))
  have hz : z₀.im ∈ Icc (0 : ℝ) 1 := hz₀
  exact ⟨lt_of_le_of_ne hz.1 (Ne.symm h₀), lt_of_le_of_ne hz.2 h₁⟩

/-- A selected profile below twice pi has no concentration points. Its
translated-footprint mass is exactly the original mass of the actual
longitudinally shifted sequence. -/
theorem trineSelectedStripProfile_concentration_eq_empty_of_energy_lt_two_pi
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : TrineSelectedStripProfile u c χ) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hsmall : A < 2 * Real.pi) : p.concentration = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.2
  intro z hz
  apply not_trine_concentration_of_energy_lt_two_pi
    (fun n ↦ (u n).longitudinalShift (c n))
    (fun n ↦ ((u n).longitudinalShift_energy (c n)).trans_le (hA n)) hsmall
    (p.concentration_subset hz)
  refine ⟨χ, hχ, fun r hr ↦ ?_⟩
  filter_upwards [p.concentration_mass z hz r hr] with n hn
  rw [(u n).longitudinalShift_mass (c n)
    (isOpen_ball.measurableSet.inter isClosed_complexStrip.measurableSet)]
  exact hn

end JainFirst.Pairwise.TrineAmbient
