module

public import JainFirst.Floer.ScaledStripConfinement
public import JainFirst.Pairwise.TrineCompactModelNeighborhood

/-! Direct confinement for every small real Hamiltonian scale of arbitrary
time-dependent trine data. The prescribed closed region and the two exact
local components are controlled on the entire compactified strip. -/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false

/-- Scaling a datum with the fixed global model Hamiltonian gives the exact
Hamiltonian used by the local vertex calculation, at every real time. -/
theorem scaleHamiltonian_trine_hamiltonian (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian 1 x)
    (ε t : ℝ) (x : TrineProduct) :
    (D.scaleHamiltonian ε).hamiltonian (t, x) = globalHamiltonian ε x := by
  rw [StripData.scaleHamiltonian_hamiltonian, hH]
  exact (globalHamiltonian_linear ε x).symm

/-- Native geometry and smoothness supply one parameter/energy radius for
all small scales; the structure can be time dependent and its two
boundary values may differ. -/
theorem exists_scaledTrine_confinement_radius (D : StripData trineProductForm)
    {U : Set TrineProduct} (hU : IsOpen U) (hinter : globalTrine ∩ globalEquators ⊆ U) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ →
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators)
        (u : Strip (D.scaleHamiltonian ε) x y),
        u.energy < δ → MapsTo (stripMap u.map) closedStrip U := by
  obtain ⟨V, hV, hVU⟩ := isEmbedding_globalEuclideanEmbedding.isInducing.isOpen_iff.1 hU
  have htrine : (range (Subtype.val : TrineLevel → TrineProduct)).Nonempty := by
    rw [range_globalTrineEmbedding]
    exact ⟨globalArcEndPoint false false, (globalArcEndPoint_boundaries false false).1⟩
  have htorus : (range globalTorusParam).Nonempty := by
    rw [range_globalTorusParam]
    exact ⟨globalArcEndPoint false false, (globalArcEndPoint_boundaries false false).2⟩
  have hsub : globalEuclideanEmbedding ''
      (range (Subtype.val : TrineLevel → TrineProduct) ∩ range globalTorusParam) ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    have hpU : p ∈ U := hinter (by
      simpa only [range_globalTrineEmbedding, range_globalTorusParam] using hp)
    rw [← hVU] at hpU
    exact hpU
  obtain ⟨δ, hδ, hconf⟩ := exists_fixedData_scaled_confinement_radius
    ambientForm_nondegenerate contMDiff_globalEuclideanEmbedding
    isEmbedding_globalEuclideanEmbedding isLagrangianEmbedding_trineLevel
    globalTorusParam_lagrangian htrine htorus D hV hsub
  rw [range_globalTrineEmbedding, range_globalTorusParam] at hconf
  refine ⟨δ, hδ, ?_⟩
  intro ε hε x y u hE z hz
  have h := hconf ε hε x y u hE hz
  change stripMap u.map z ∈ globalEuclideanEmbedding ⁻¹' V at h
  rwa [hVU] at h

/-- The full compactified image lies in the prescribed closed region and
in one exact local component. The only condition on that closed region is
that it contains an open neighbourhood of the clean intersection. -/
theorem exists_scaledTrine_prescribedModel_radius (D : StripData trineProductForm)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K) :
    ∃ δ > 0, ∀ ε : ℝ, |ε| < δ →
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators)
        (u : Strip (D.scaleHamiltonian ε) x y),
        u.energy < δ → (∀ z, u.map z ∈ K) ∧
          ((∀ z, u.map z ∈ localModelTube) ∨
            (∀ z, u.map z ∈ swapLast '' (localModelTube : Set TrineProduct))) := by
  let U : Set TrineProduct := interior K ∩ nestedModelNeighborhood
  have hU : IsOpen U := isOpen_interior.inter nestedModelNeighborhood.isOpen
  have hsub : globalTrine ∩ globalEquators ⊆ U :=
    subset_inter hinter globalIntersection_subset_nestedModelNeighborhood
  have hcl : closure U ⊆ K := closure_minimal
    (inter_subset_left.trans interior_subset) hK
  obtain ⟨δ, hδ, hconf⟩ := exists_scaledTrine_confinement_radius D hU hsub
  refine ⟨δ, hδ, ?_⟩
  intro ε hε x y u hE
  have hu := hconf ε hε x y u hE
  exact ⟨compactifiedMap_mem_of_closure u.map hcl hu,
    nativeStrip_compactified_model u (hu.mono_right inter_subset_right)⟩

/-- A bound linear in a positive Hamiltonian scale eventually lies below
the single confinement radius. This statement quantifies over every real
scale in the resulting interval, not merely a selected sequence. -/
theorem exists_scaledTrine_linearEnergy_prescribedModel (D : StripData trineProductForm)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hinter : globalTrine ∩ globalEquators ⊆ interior K) (C : ℝ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ (x y : HamiltonianChord (D.scaleHamiltonian ε) globalTrine globalEquators)
        (u : Strip (D.scaleHamiltonian ε) x y),
        u.energy ≤ C * ε → (∀ z, u.map z ∈ K) ∧
          ((∀ z, u.map z ∈ localModelTube) ∨
            (∀ z, u.map z ∈ swapLast '' (localModelTube : Set TrineProduct))) := by
  obtain ⟨δ, hδ, hconf⟩ := exists_scaledTrine_prescribedModel_radius D hK hinter
  refine ⟨min δ (δ / (|C| + 1)), lt_min hδ (by positivity), ?_⟩
  intro ε hε x y u hE
  have hscale : |ε| < δ := by
    rw [abs_of_pos hε.1]
    exact hε.2.trans_le (min_le_left _ _)
  have henergy : u.energy < δ := by
    have he := (lt_div_iff₀ (show 0 < |C| + 1 by positivity)).1
      (hε.2.trans_le (min_le_right _ _))
    have hC := mul_le_mul_of_nonneg_right (le_abs_self C) hε.1.le
    nlinarith [hε.1]
  exact hconf ε hscale x y u henergy

end JainFirst.Pairwise.TrineAmbient
