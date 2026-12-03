module

public import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness
import all JainFirst.HamiltonianFirstBubbleData

/-!
# The physical first disc in the critical concentration alternative

The actual source concentration constructs a physical first-bubble
witness. At source energy `2π` its component is a nonconstant disc of
area `2π`, since an actual sphere would cost at least `4π`. The witness
retains the original source subsequence, affine rescalings, all jets and
the footprint carrying the full component area.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- A physical first-bubble witness with the critical total bound has an
actual disc component of exactly the first relative-disc area. -/
theorem trinePhysicalFirstBubble_critical_disc
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {upper : Bool} {z : ℂ}
    (w : PhysicalFirstBubbleWitness u trineSpatialInclusion upper z (2 * Real.pi)) :
    ∃ d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
        (D.complexStructure.freezeSmooth (if upper then 1 else 0)),
      w.component = Sum.inr d ∧ d.val.Nonconstant ∧ d.val.area trineProductForm = 2 * Real.pi := by
  have hArea : w.component.area trineProductForm = 2 * Real.pi :=
    le_antisymm w.area_le (trinePhysicalFirstBubble_two_pi_le_area w)
  cases hcomponent : w.component with
  | inl s =>
      have hnc : ∃ x y, s.val x ≠ s.val y := by
        simpa only [hcomponent, PhysicalFirstBubbleComponent.Nonconstant] using w.nonconstant
      have hs := globalTrineProductTame_four_pi_le_sphere_area
        (D.freezeSmooth_tames (if upper then 1 else 0)) s hnc
      have he : s.area trineProductForm = 2 * Real.pi := by
        simpa only [hcomponent, PhysicalFirstBubbleComponent.area] using hArea
      linarith [Real.pi_pos]
  | inr d =>
      refine ⟨d, rfl, ?_, ?_⟩
      · simpa only [hcomponent, PhysicalFirstBubbleComponent.Nonconstant] using w.nonconstant
      · simpa only [hcomponent, PhysicalFirstBubbleComponent.area] using hArea

/-- The critical selected profile constructs an actual physical first
disc and keeps all source and mass readouts in its first-bubble witness. -/
theorem TrineHeightCriticalBoundaryProfile.exists_physicalFirstDisc
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u) :
    ∃ (upper : Bool)
      (w : PhysicalFirstBubbleWitness
        (fun n ↦ (u (P.subsequence n)).longitudinalShift (P.shift n))
        trineSpatialInclusion upper P.point (2 * Real.pi)),
      P.point.im = (if upper then 1 else 0) ∧
      ∃ d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
          (D.complexStructure.freezeSmooth (if upper then 1 else 0)),
        w.component = Sum.inr d ∧ d.val.Nonconstant ∧ d.val.area trineProductForm = 2 * Real.pi := by
  obtain ⟨upper, hPoint⟩ : ∃ upper : Bool, P.point.im = (if upper then 1 else 0) := by
    rcases P.boundary with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let v (n : ℕ) := (u (P.subsequence n)).longitudinalShift (P.shift n)
  have hBound (n : ℕ) : (v n).energy ≤ 2 * Real.pi :=
    ((u (P.subsequence n)).longitudinalShift_energy (P.shift n)).trans_le
      (P.source_energy (P.subsequence n)).le
  have hMem : P.point ∈ P.profile.concentration := by
    rw [P.concentration_eq]
    exact Finset.mem_singleton_self P.point
  have hConcentration : TrineStripConcentration v P.point :=
    trineSelectedStripProfile_concentration P.cost_pos P.profile hMem
  obtain ⟨w⟩ := exists_trinePhysicalFirstBubble_of_concentration v hBound upper hPoint hConcentration
  exact ⟨upper, w, hPoint, trinePhysicalFirstBubble_critical_disc w⟩

end JainFirst.Pairwise.TrineAmbient
