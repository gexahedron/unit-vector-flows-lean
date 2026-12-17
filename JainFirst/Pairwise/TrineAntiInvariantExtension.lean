module

public import JainFirst.Native.CayleyAntiExtension
public import JainFirst.Native.SphereProductAntipodalStructure
public import JainFirst.Pairwise.TrineAntipodalGeometry
public import JainFirst.Pairwise.TrineCompactModelNeighborhood

/-! A global compatible anti-invariant structure agreeing with the actual
local trine models on a closed neighbourhood of both clean circles. -/

@[expose] public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The closure of the already constructed smaller full-model neighbourhood. -/
def closedModelNeighborhood : Set TrineProduct :=
  closure (nestedModelNeighborhood : Set TrineProduct)

theorem isClosed_closedModelNeighborhood : IsClosed closedModelNeighborhood := isClosed_closure

theorem nestedModelNeighborhood_subset_closed :
    (nestedModelNeighborhood : Set TrineProduct) ⊆ closedModelNeighborhood := subset_closure

/-- All common boundary points lie in the interior of the closed model region. -/
theorem globalIntersection_subset_interior_closedModelNeighborhood :
    globalTrine ∩ globalEquators ⊆ interior closedModelNeighborhood :=
  globalIntersection_subset_nestedModelNeighborhood.trans
    (nestedModelNeighborhood.isOpen.subset_interior_iff.mpr nestedModelNeighborhood_subset_closed)

private theorem nestedModelNeighborhood_invariant (p : TrineProduct) :
    ambientAntipode p ∈ nestedModelNeighborhood ↔ p ∈ nestedModelNeighborhood := by
  have h : MapsTo ambientAntipode nestedModelNeighborhood nestedModelNeighborhood := by
    intro x hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl ((nestedModelTube_invariant x).mpr hx)
    · exact Or.inr ⟨ambientAntipode y, (nestedModelTube_invariant y).mpr hy, rfl⟩
  constructor
  · intro hp
    have hh := h hp
    rw [ambientAntipode_twice] at hh
    exact hh
  · intro hp
    exact h hp

theorem closedModelNeighborhood_invariant (p : TrineProduct) :
    ambientAntipode p ∈ closedModelNeighborhood ↔ p ∈ closedModelNeighborhood := by
  have hm : MapsTo ambientAntipode (nestedModelNeighborhood : Set TrineProduct)
      (nestedModelNeighborhood : Set TrineProduct) :=
    fun x hx ↦ (nestedModelNeighborhood_invariant x).mpr hx
  have h : MapsTo ambientAntipode closedModelNeighborhood closedModelNeighborhood :=
    hm.closure contMDiff_ambientAntipode.continuous
  exact ⟨fun hp ↦ by simpa only [ambientAntipode_twice] using h hp, fun hp ↦ h hp⟩

/-- The closure still lies where the prescribed structure is anti-invariant. -/
theorem closedModelNeighborhood_subset_antipodal :
    closedModelNeighborhood ⊆ antipodalModelNeighborhood := by
  have hbase : closure (nestedModelTube : Set TrineProduct) ⊆ antipodalGlobalTube := by
    intro p hp
    have h := closure_nestedModelTube_subset hp
    exact ⟨h.1.1.1, h.2.1.1⟩
  change closure ((nestedModelTube : Set TrineProduct) ∪
    swapLast '' (nestedModelTube : Set TrineProduct)) ⊆ _
  rw [closure_union]
  have hc := swapLast.toHomeomorph.image_closure (nestedModelTube : Set TrineProduct)
  rw [Diffeomorph.coe_toHomeomorph] at hc
  rw [← hc]
  rintro p (hp | ⟨q, hq, rfl⟩)
  · exact Or.inl (hbase hp)
  · exact Or.inr ⟨q, hbase hq, rfl⟩

/-- The actual local trine models have a global anti-invariant compatible
extension, with the round product structure outside the larger model region. -/
theorem exists_antipodalStructure :
    ∃ J : SmoothAlmostComplexStructure I₃ TrineProduct,
      trineProductForm.Compatible J ∧
      (∀ p ∈ closedModelNeighborhood, J.toEndomorphism p = globalStructure.toEndomorphism p) ∧
      (∀ p ∉ antipodalModelNeighborhood,
        J.toEndomorphism p = triangleProductStructure.toEndomorphism p) ∧
      (∀ (p : TrineProduct) (v : TangentSpace I₃ p),
        J (ambientAntipode p) (mfderiv I₃ I₃ ambientAntipode p v) =
          -mfderiv I₃ I₃ ambientAntipode p (J p v)) := by
  exact exists_compatible_anti_extension triangleProductStructure_compatible
    globalStructure_compatible ambientAntipodeDiffeomorph ambientAntipode_twice
    isClosed_closedModelNeighborhood antipodalModelNeighborhood.isOpen
    closedModelNeighborhood_subset_antipodal closedModelNeighborhood_invariant
    antipodalModelNeighborhood_invariant triangleProductStructure_antipode globalStructure_antipodal

/-- One such global structure, constructed by the invariant Cayley cutoff. -/
def antipodalStructure : SmoothAlmostComplexStructure I₃ TrineProduct :=
  Classical.choose exists_antipodalStructure

theorem antipodalStructure_compatible : trineProductForm.Compatible antipodalStructure :=
  (Classical.choose_spec exists_antipodalStructure).1

theorem antipodalStructure_eq_model {p : TrineProduct} (hp : p ∈ closedModelNeighborhood) :
    antipodalStructure.toEndomorphism p = globalStructure.toEndomorphism p :=
  (Classical.choose_spec exists_antipodalStructure).2.1 p hp

theorem antipodalStructure_eq_round {p : TrineProduct} (hp : p ∉ antipodalModelNeighborhood) :
    antipodalStructure.toEndomorphism p = triangleProductStructure.toEndomorphism p :=
  (Classical.choose_spec exists_antipodalStructure).2.2.1 p hp

theorem antipodalStructure_anti (p : TrineProduct) (v : TangentSpace I₃ p) :
    antipodalStructure (ambientAntipode p) (mfderiv I₃ I₃ ambientAntipode p v) =
      -mfderiv I₃ I₃ ambientAntipode p (antipodalStructure p v) :=
  (Classical.choose_spec exists_antipodalStructure).2.2.2 p v

end JainFirst.Pairwise.TrineAmbient
