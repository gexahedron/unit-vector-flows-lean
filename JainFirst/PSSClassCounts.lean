module

public import JainFirst.Floer.ModuliCount
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Classwise boundary counts for the PSS comparison

This file separates the geometric input from its consequences. `BoundaryCompactification`
asks for an actual compact Hausdorff one-manifold, with its given unbroken moduli topology
and exactly the specified ends in each relative class. It is a proposition, not a structure
containing an assumed PSS theorem. No such compactification is constructed here.

Once that premise holds, the classwise boundary count vanishes. A class-preserving bijection
from analytic ends to broken pairs then turns the count into products in the group ring.
Applying any ring homomorphism preserves the resulting identities.
-/

public noncomputable section

open Function Set TauCeti Topology
open scoped BigOperators Manifold

namespace JainFirst.PSS

open Floer

variable {Λ A B : Type*}

private theorem classCount_eq_sum [Finite A] [Fintype A] (a : A → Λ) :
    modTwoClassCount a = ∑ x : A, AddMonoidAlgebra.single (a x) 1 := by
  unfold modTwoClassCount
  rw [Subsingleton.elim (Fintype.ofFinite A) (inferInstance : Fintype A)]

/-- Each total-class fibre of the boundary has even cardinality. -/
def ClasswiseBoundaryEven (label : A → Λ) : Prop :=
  ∀ C, Even (Nat.card {a : A // label a = C})

/-- The geometric ends are exactly the specified broken configurations, with the full
relative class conserved. Local collars and uniqueness must establish this bijection. -/
def ClassPreservingGluing (ends : A → Λ) (broken : B → Λ) : Prop :=
  ∃ e : A ≃ B, ∀ x, ends x = broken (e x)

/-- The exact compactification premise needed for a specified family of PSS ends.
The interior must be the supplied moduli space, with its supplied topology. -/
def BoundaryCompactification (Interior : Λ → Type*) [∀ C, TopologicalSpace (Interior C)]
    (label : A → Λ) : Prop :=
  ∀ C, let S := Interior C ⊕ {a : A // label a = C}
    ∃ top : TopologicalSpace S, letI := top
      ∃ charts : ChartedSpace (EuclideanHalfSpace 1) S, letI := charts
        CompactSpace S ∧ T2Space S ∧
        IsOpenEmbedding (Sum.inl : Interior C → S) ∧
        DenseRange (Sum.inl : Interior C → S) ∧
        (𝓡∂ 1).boundary S = range (Sum.inr : {a : A // label a = C} → S)

/-- A genuine classwise compactification supplies even boundary cardinality in every class. -/
theorem boundaryEven_of_compactification (Interior : Λ → Type*)
    [∀ C, TopologicalSpace (Interior C)] (label : A → Λ)
    (h : BoundaryCompactification Interior label) : ClasswiseBoundaryEven label := by
  intro C
  obtain ⟨top, charts, hcompact, hT2, _, _, hb⟩ := h C
  let S := Interior C ⊕ {a : A // label a = C}
  let : TopologicalSpace S := top
  let : ChartedSpace (EuclideanHalfSpace 1) S := charts
  let : CompactSpace S := hcompact
  let : T2Space S := hT2
  rw [Nat.card_congr (Equiv.ofInjective
    (Sum.inr : {a : A // label a = C} → S) Sum.inr_injective), Nat.card_coe_set_eq, ← hb]
  exact ModelWithCorners.even_ncard_boundary_euclideanHalfSpace_one

/-- Even boundary cardinality class by class is equality to zero in the entire group ring. -/
theorem classCount_zero_of_boundaryEven [Finite A] (label : A → Λ)
    (h : ClasswiseBoundaryEven label) : modTwoClassCount label = 0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext C
  rw [modTwoClassCount_apply]
  exact ZMod.natCast_eq_zero_iff_even.mpr (h C)

/-- A class-preserving gluing bijection transports the complete class-refined count. -/
theorem classCount_equiv [Finite A] [Finite B] (e : A ≃ B)
    (a : A → Λ) (b : B → Λ) (h : ∀ x, a x = b (e x)) :
    modTwoClassCount a = modTwoClassCount b := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [classCount_eq_sum]
  simp_rw [h]
  exact e.sum_comp (fun y ↦ AddMonoidAlgebra.single (b y) (1 : ZMod 2))

/-- Counts of disjoint types of ends add, including the identity end in a PSS homotopy. -/
theorem classCount_sum [Finite A] [Finite B] (a : A → Λ) (b : B → Λ) :
    modTwoClassCount (Sum.elim a b) = modTwoClassCount a + modTwoClassCount b := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [classCount_eq_sum]
  exact Fintype.sum_sum_type
    (fun x : A ⊕ B ↦ AddMonoidAlgebra.single (Sum.elim a b x) (1 : ZMod 2))

variable [AddCommMonoid Λ]

/-- The count of two glued rigid pieces is the convolution product of their class counts. -/
theorem classCount_product [Finite A] [Finite B] (a : A → Λ) (b : B → Λ) :
    modTwoClassCount (fun p : A × B ↦ a p.1 + b p.2) =
      modTwoClassCount a * modTwoClassCount b := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  simp only [classCount_eq_sum, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, one_mul]
  exact Finset.sum_comm

/-- Summing over the intermediate generator gives exactly the coefficient of a composite.
The class at the PSS junction is the sum of the two piece classes. -/
theorem classCount_twoStage {I : Type*} [Fintype I]
    {U V : I → Type*} [∀ i, Finite (U i)] [∀ i, Finite (V i)]
    (a : ∀ i, U i → Λ) (b : ∀ i, V i → Λ) :
    modTwoClassCount (fun p : Σ i, U i × V i ↦ a p.1 p.2.1 + b p.1 p.2.2) =
      ∑ i : I, modTwoClassCount (a i) * modTwoClassCount (b i) := by
  let (i : I) : Fintype (U i) := Fintype.ofFinite (U i)
  let (i : I) : Fintype (V i) := Fintype.ofFinite (V i)
  simp only [classCount_eq_sum, Fintype.sum_sigma, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

omit [AddCommMonoid Λ] in
/-- Opposite kinds of boundary ends have equal class-refined counts in characteristic two.
Apply this to the two sides of a chain-map or chain-homotopy equation. -/
theorem classCount_eq_of_boundaryEven [Finite A] [Finite B]
    (a : A → Λ) (b : B → Λ) (h : ClasswiseBoundaryEven (Sum.elim a b)) :
    modTwoClassCount a = modTwoClassCount b := by
  have hz := classCount_zero_of_boundaryEven _ h
  rw [classCount_sum] at hz
  apply AddMonoidAlgebra.coeff_injective
  ext C
  apply CharTwo.add_eq_zero.mp
  simpa using congrArg (fun v ↦ v.coeff C) hz

omit [AddCommMonoid Λ] in
/-- A genuine compactification and class-preserving gluing description prove a PSS
boundary equation over the complete relative-class coefficient ring. -/
theorem classCount_eq_of_compactification_gluing
    {E : Type*} [Finite E] [Finite A] [Finite B]
    (Interior : Λ → Type*) [∀ C, TopologicalSpace (Interior C)]
    (ends : E → Λ) (a : A → Λ) (b : B → Λ)
    (hc : BoundaryCompactification Interior ends)
    (hg : ClassPreservingGluing ends (Sum.elim a b)) :
    modTwoClassCount a = modTwoClassCount b := by
  obtain ⟨e, he⟩ := hg
  have hz : modTwoClassCount (Sum.elim a b) = 0 :=
    (classCount_equiv e ends (Sum.elim a b) he).symm.trans
      (classCount_zero_of_boundaryEven ends (boundaryEven_of_compactification Interior ends hc))
  rw [classCount_sum] at hz
  apply AddMonoidAlgebra.coeff_injective
  ext C
  apply CharTwo.add_eq_zero.mp
  simpa using congrArg (fun v ↦ v.coeff C) hz

/-- The preceding boundary equation survives every coefficient specialization, without a
flatness hypothesis. -/
theorem specialized_classCount_eq_of_boundaryEven [Finite A] [Finite B]
    {R : Type*} [CommRing R] (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)
    (a : A → Λ) (b : B → Λ) (h : ClasswiseBoundaryEven (Sum.elim a b)) :
    φ (modTwoClassCount a) = φ (modTwoClassCount b) :=
  congrArg φ (classCount_eq_of_boundaryEven a b h)

section Maps

variable {I J R : Type*} [Fintype J] [CommRing R]
  (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)
  (Moduli : I → J → Type*) [∀ i j, Finite (Moduli i j)]
  (label : ∀ i j, Moduli i j → Λ)

/-- The linear map defined by finite class-labelled PSS configurations. Use the identity
homomorphism for class-refined maps, or a character homomorphism for weighted maps.
The same definition applies to both inverse homotopies once their degree is fixed. -/
def countMap : (I →₀ R) →ₗ[R] (J →₀ R) :=
  Finsupp.linearCombination R (fun i ↦
    ∑ j : J, φ (modTwoClassCount (label i j)) • Finsupp.single j 1)

/-- The generator matrix entry of a PSS count map is its specialized class count. -/
theorem countMap_single_apply (i : I) (j : J) :
    countMap φ Moduli label (Finsupp.single i 1) j = φ (modTwoClassCount (label i j)) := by
  classical
  simp [countMap, Finsupp.linearCombination_single, Finsupp.single_apply]

/-- Before specialization, each PSS matrix entry records exactly the parity of the actual
configuration fibre in that relative class. -/
theorem countMap_classCoefficient (i : I) (j : J) (C : Λ) :
    (countMap (RingHom.id (AddMonoidAlgebra (ZMod 2) Λ)) Moduli label
      (Finsupp.single i 1) j).coeff C =
        (Nat.card {u : Moduli i j // label i j u = C} : ZMod 2) := by
  rw [countMap_single_apply]
  exact modTwoClassCount_apply (label i j) C

end Maps

end JainFirst.PSS
