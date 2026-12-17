module

public import JainFirst.SplitGeneration
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough

/-!
# The categorical deduction from the Cardy identity

On the relevant quantum summand, the open–closed map and the restricted closed–open map
are adjoint. The annulus identity compares the length-zero closed–open map of an open–closed
class with evaluation through the two-sided bar construction over the generating subcategory.
The finite bar calculation supplies factorization of this evaluation through the triangulated
envelope of that subcategory. An identity in the resulting factorization ideal exhibits
its object as a retract.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace JainFirst

section Duality

variable {K Q H T V B : Type*} [Field K]
  [AddCommGroup Q] [Module K Q] [AddCommGroup H] [Module K H]
  [AddCommGroup T] [Module K T] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

/-- An injective completed length-zero map detects injectivity of the categorical closed–open
map when the comparison diagram commutes and the comparison out of length zero is injective. -/
theorem closedOpen_injective_of_completed_comparison
    (completed : Q →ₗ[K] B) (intoComparison : B →ₗ[K] V)
    (CO : Q →ₗ[K] T) (comparison : T →ₗ[K] V)
    (hCompleted : Function.Injective completed) (hInto : Function.Injective intoComparison)
    (hComm : intoComparison ∘ₗ completed = comparison ∘ₗ CO) :
    Function.Injective CO := by
  intro q r h
  apply hCompleted
  apply hInto
  change (intoComparison ∘ₗ completed) q = (intoComparison ∘ₗ completed) r
  rw [hComm]
  exact congrArg comparison h

/-- Adjointness to an injective closed–open map makes the open–closed map surjective.
The pairing on the quantum summand is perfect, and the Hochschild pairing separates
classes in the image of closed–open. No finiteness of Hochschild homology is needed. -/
theorem openClosed_surjective_of_closedOpen_injective
    (OC : H →ₗ[K] Q) (CO : Q →ₗ[K] T)
    (quantumPairing : Q ≃ₗ[K] Module.Dual K Q)
    (hochPairing : T →ₗ[K] Module.Dual K H)
    (hAdj : ∀ q z, quantumPairing q (OC z) = hochPairing (CO q) z)
    (hCO : Function.Injective (hochPairing ∘ₗ CO)) :
    Function.Surjective OC := by
  have hcomp : OC.dualMap ∘ₗ quantumPairing.toLinearMap = hochPairing ∘ₗ CO := by
    ext q z
    exact hAdj q z
  apply LinearMap.dualMap_injective_iff.mp
  intro a b h
  obtain ⟨q, rfl⟩ := quantumPairing.surjective a
  obtain ⟨r, rfl⟩ := quantumPairing.surjective b
  have hh : (hochPairing ∘ₗ CO) q = (hochPairing ∘ₗ CO) r := by
    rw [← hcomp]
    exact h
  rw [hCO hh]

end Duality

section Generation

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasBinaryBiproducts C]

/-- If the identity of an object factors through the triangulated envelope of an object
property, the object belongs to the envelope by retract closure. The factorization ideal
also permits finite sums of such factorizations. -/
theorem mem_triangEnvelope_of_id_mem_factorIdeal
    (P : ObjectProperty C) [P.Nonempty] (X : C)
    (h : 𝟙 X ∈ P.triangEnvelope.factorIdeal.hom X X) : P.triangEnvelope X := by
  obtain ⟨Y, hY, i, p, hip⟩ := (ObjectProperty.factorsThrough_iff _ _).mp
    (ObjectProperty.factorsThrough_of_mem_factorIdeal h)
  exact ObjectProperty.IsStableUnderRetracts.of_retract ⟨i, p, hip.symm⟩ hY

variable {K Q H T : Type*} [Field K] [AddCommGroup Q] [Module K Q]
  [AddCommGroup H] [Module K H] [AddCommGroup T] [Module K T]
  [Linear K C]

/-- The geometric identity is imposed for the original objects `P`. The class `z`
is sent by the annular map to the homology of the two-sided bar complex at each such
object. Its evaluation compares to `COZero (OC z)` and lies in the ideal of morphisms
factoring through the envelope of `A`. Adjointness supplies a preimage of the quantum
summand unit, so every original object is a retract of an object in that envelope. -/
theorem splitGenerator_of_cardy
    (A : C) (P : ObjectProperty C) (hP : P.IsClassicalTriangulatedGenerator)
    (unit : Q) (CO : Q →ₗ[K] T) (OC : H →ₗ[K] Q)
    (quantumPairing : Q ≃ₗ[K] Module.Dual K Q) (hochPairing : T →ₗ[K] Module.Dual K H)
    (hCO : Function.Injective CO) (hPair : Set.InjOn hochPairing (Set.range CO))
    (hAdj : ∀ q z, quantumPairing q (OC z) = hochPairing (CO q) z)
    (Bar : C → Type*) [∀ X, AddCommGroup (Bar X)] [∀ X, Module K (Bar X)]
    (COZero : ∀ X : C, Q →ₗ[K] (X ⟶ X)) (annulus : ∀ X, H →ₗ[K] Bar X)
    (eval : ∀ X : C, Bar X →ₗ[K] (X ⟶ X))
    (hUnit : ∀ X, P X → COZero X unit = 𝟙 X)
    (hCardy : ∀ X, P X → ∀ z, eval X (annulus X z) = COZero X (OC z))
    (hFactors : ∀ X, P X → ∀ b : Bar X, eval X b ∈
      (ObjectProperty.singleton A).triangEnvelope.factorIdeal.hom X X) :
    (ObjectProperty.singleton A).IsClassicalTriangulatedGenerator := by
  have hComp : Function.Injective (hochPairing ∘ₗ CO) := by
    intro a b h
    exact hCO (hPair ⟨a, rfl⟩ ⟨b, rfl⟩ h)
  obtain ⟨z, hz⟩ :=
    openClosed_surjective_of_closedOpen_injective OC CO quantumPairing hochPairing hAdj
      hComp unit
  have hle : P ≤ (ObjectProperty.singleton A).triangEnvelope := by
    intro X hX
    apply mem_triangEnvelope_of_id_mem_factorIdeal (ObjectProperty.singleton A)
    rw [← hUnit X hX, ← hz, ← hCardy X hX]
    exact hFactors X hX (annulus X z)
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hP
  rw [← hP]
  exact (P.triangEnvelope_le_iff (Q := (ObjectProperty.singleton A).triangEnvelope)).mpr hle

end Generation

end JainFirst
