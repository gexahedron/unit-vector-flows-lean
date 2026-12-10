module

public import JainFirst.Floer.CompactControlledSquareHomotopy
public import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Fixed-chord comparison near one compact reference image

Only the reference square is required to lie in the prescribed compact
set. Local compactness supplies a larger compact neighborhood, and a
uniform target tolerance forces every nearby comparison square into that
neighborhood. The existing actual-retraction construction then gives the
label-preserving homotopy, fixed on each full column where the two maps
agree.

In boundary-bubble surgery the prescribed compact set can be the image
of the original closed analytic disc. Every capped rectangle lands in
that same image, so no confinement premise for the surgically modified
comparison map is required.
-/

@[expose] public noncomputable section

open Function Metric Set Topology

namespace JainFirst.Floer.SquareNeighborhoodRetracts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Square" => ChordInterval × ChordInterval

variable {M F : Type} [MetricSpace M] [LocallyCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {L₀ L₁ : Set M}

/-- A compact reference image alone determines a uniform class-comparison
tolerance. The second square has no image-containment hypothesis. The
homotopy preserves both actual labels and every full column where the
squares agree. -/
theorem exists_pos_fixed_end_homotopy_near_compact
    (ret : SquareNeighborhoodRetracts M F L₀ L₁) {K : Set M}
    (hK : IsCompact K) (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁) :
    ∃ ε > 0, ∀ (u v : C(Square, M))
      (_huK : range u ⊆ K)
      (_hu₀ : ∀ s, u (s, 0) ∈ L₀) (_hu₁ : ∀ s, u (s, 1) ∈ L₁)
      (_hv₀ : ∀ s, v (s, 0) ∈ L₀) (_hv₁ : ∀ s, v (s, 1) ∈ L₁),
      (∀ z, dist (u z) (v z) < ε) →
      ∃ H : u.Homotopy v,
        (∀ τ s, H (τ, (s, 0)) ∈ L₀) ∧ (∀ τ s, H (τ, (s, 1)) ∈ L₁) ∧
          ∀ s, (∀ t, u (s, t) = v (s, t)) → ∀ τ t, H (τ, (s, t)) = u (s, t) := by
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open isOpen_interior hKK'
  obtain ⟨ε, hε, hCompare⟩ :=
    ret.exists_pos_fixed_end_homotopy_on_compact hK' hClosed₀ hClosed₁
  refine ⟨min δ ε, lt_min hδ hε, ?_⟩
  intro u v huK hu₀ hu₁ hv₀ hv₁ huv
  have huK' : range u ⊆ K' := huK.trans (hKK'.trans interior_subset)
  have hvK' : range v ⊆ K' := by
    rintro _ ⟨z, rfl⟩
    apply interior_subset
    apply hδK
    refine mem_thickening_iff.2 ⟨u z, huK ⟨z, rfl⟩, ?_⟩
    rw [dist_comm]
    exact (huv z).trans_le (min_le_left δ ε)
  exact hCompare u v huK' hvK' hu₀ hu₁ hv₀ hv₁
    (fun z ↦ (huv z).trans_le (min_le_right δ ε))

end JainFirst.Floer.SquareNeighborhoodRetracts

/-- info: 'JainFirst.Floer.SquareNeighborhoodRetracts.exists_pos_fixed_end_homotopy_near_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.SquareNeighborhoodRetracts.exists_pos_fixed_end_homotopy_near_compact
