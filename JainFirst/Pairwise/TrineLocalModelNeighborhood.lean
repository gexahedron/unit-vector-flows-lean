module

public import JainFirst.Pairwise.TrineGlobalConfinement

/-! A concrete neighborhood on which all the local formulas hold at once:
the prescribed complex structure, the uncut balanced Hamiltonian, and the
exact two-boundary normal form. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open Floer

/-- The actual image of the specified pair-normal-form domain is open. -/
def pairImage : Opens TrineProduct :=
  ⟨ambientMap '' (pairDomain : Set ambientDomain),
    ambientMap_localDiffeomorph.isOpenMap _ pairDomain.isOpen⟩

/-- The fixed cutoff is identically one on this open height band. -/
def balancedBand : Opens TrineProduct :=
  ⟨{p | |sphereCoordinate 2 p.1| < 1/2},
    isOpen_lt (((contMDiff_sphereCoordinate 2).continuous.comp continuous_fst).abs)
      continuous_const⟩

/-- The simultaneous open domain of the three concrete local prescriptions. -/
def balancedPairTube : Opens TrineProduct := globalTube ⊓ balancedBand ⊓ pairImage

theorem cleanCircle_subset_balancedPairTube : cleanCircle ⊆ balancedPairTube := by
  intro p hp
  rw [cleanCircle_eq_axis_range] at hp
  obtain ⟨q,rfl⟩ := hp
  exact ⟨⟨axisPoint_mem_globalTube q,axisPoint_firstHeight q⟩,
    ⟨axisPoint q,axisPoint_mem_pairDomain q,rfl⟩⟩

/-- Antipodal intersection keeps the specified local neighborhood invariant. -/
def localModelTube : Opens TrineProduct :=
  balancedPairTube ⊓ ⟨ambientAntipode ⁻¹' (balancedPairTube : Set TrineProduct),
    balancedPairTube.isOpen.preimage contMDiff_ambientAntipode.continuous⟩

theorem localModelTube_subset_globalTube :
    (localModelTube : Set TrineProduct) ⊆ globalTube := fun _ h ↦ h.1.1.1

theorem localModelTube_height {p : TrineProduct} (hp : p ∈ localModelTube) :
    |sphereCoordinate 2 p.1| < 1/2 := hp.1.1.2

theorem localModelTube_pair_preimage {p : TrineProduct} (hp : p ∈ localModelTube) :
    ∃ z : ambientDomain, z ∈ pairDomain ∧ ambientMap z=p := hp.1.2

theorem localModelTube_invariant (p : TrineProduct) :
    ambientAntipode p ∈ localModelTube ↔ p ∈ localModelTube := by
  change (ambientAntipode p ∈ balancedPairTube ∧
    ambientAntipode (ambientAntipode p) ∈ balancedPairTube) ↔
      (p ∈ balancedPairTube ∧ ambientAntipode p ∈ balancedPairTube)
  rw [ambientAntipode_twice,and_comm]

theorem cleanCircle_subset_localModelTube : cleanCircle ⊆ localModelTube := by
  intro p hp
  refine ⟨cleanCircle_subset_balancedPairTube hp,?_⟩
  rw [cleanCircle_eq_axis_range] at hp
  obtain ⟨q,rfl⟩ := hp
  change ambientAntipode (ambientMap (axisPoint q)) ∈ balancedPairTube
  rw [← ambientMap_antipodalLift,antipodalLift_axisPoint]
  exact cleanCircle_subset_balancedPairTube (by
    rw [cleanCircle_eq_axis_range]
    exact mem_range_self _)

/-- The actual smaller model neighborhood around both clean components. -/
def localModelNeighborhood : Opens TrineProduct :=
  localModelTube ⊔ ⟨swapLast '' (localModelTube : Set TrineProduct),
    swapLast.toHomeomorph.isOpenMap _ localModelTube.isOpen⟩

theorem globalIntersection_subset_localModelNeighborhood :
    globalTrine ∩ globalEquators ⊆ localModelNeighborhood := by
  rw [globalIntersection_eq_cleanCircles]
  rintro p (hp|⟨q,hq,rfl⟩)
  · exact Or.inl (cleanCircle_subset_localModelTube hp)
  · exact Or.inr ⟨q,cleanCircle_subset_localModelTube hq,rfl⟩

theorem localModelTube_disjoint_swap :
    Disjoint (localModelTube : Set TrineProduct)
      (swapLast '' (localModelTube : Set TrineProduct)) :=
  globalTube_disjoint_swap.mono localModelTube_subset_globalTube
    (Set.image_mono localModelTube_subset_globalTube)

theorem localModelNeighborhood_invariant (p : TrineProduct) :
    ambientAntipode p ∈ localModelNeighborhood ↔ p ∈ localModelNeighborhood := by
  suffices h : ∀ p : TrineProduct, p ∈ localModelNeighborhood →
      ambientAntipode p ∈ localModelNeighborhood by
    exact ⟨fun hp ↦ by simpa only [ambientAntipode_twice] using h _ hp,h p⟩
  rintro p (hp|⟨q,hq,rfl⟩)
  · exact Or.inl ((localModelTube_invariant p).2 hp)
  · exact Or.inr ⟨ambientAntipode q,(localModelTube_invariant q).2 hq,rfl⟩

/-- Every sufficiently small-energy strip of the concrete sequence lies in
one of the smaller tubes, with every local formula valid there. -/
theorem reciprocal_globalData_localModel_confinement (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (globalData (reciprocalParameter n)) globalTrine globalEquators)
        (u : Strip (globalData (reciprocalParameter n)) x y),
        u.energy ≤ C * reciprocalParameter n →
          MapsTo (stripMap u.map) closedStrip localModelTube ∨
          MapsTo (stripMap u.map) closedStrip
            (swapLast '' (localModelTube : Set TrineProduct)) := by
  filter_upwards [reciprocal_globalData_scaledEnergy_confinement C
    localModelNeighborhood.isOpen globalIntersection_subset_localModelNeighborhood] with n hn
  intro x y u hE
  have hc := JainFirst.Unconditional.Extraction.SmallEnergy.convex_closedStrip.isPreconnected.image
    (stripMap u.map) u.smooth.continuousOn
  simpa only [mapsTo_iff_image_subset,Diffeomorph.coe_toHomeomorph] using
    hc.subset_or_subset localModelTube.isOpen
      (swapLast.toHomeomorph.isOpenMap _ localModelTube.isOpen)
      localModelTube_disjoint_swap (hn x y u hE).image_subset

end JainFirst.Pairwise.TrineAmbient
