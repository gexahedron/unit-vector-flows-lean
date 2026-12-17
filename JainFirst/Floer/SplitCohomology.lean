module

public import JainFirst.FloerTensor
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Nonvanishing for finite split products

The argument applies the checked two-factor Künneth theorem recursively.
The empty product has the unit complex in even degree.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace JainFirst.Floer

variable {k : Type} [Field k]

/-- The split differential calculation in §5. The degreewise identifications
are induced by the product chord generators for split perturbations. The
identity is used with the pearl-to-Floer comparison of Biran–Cornea,
*Quantum structures*, Theorem 2.3.1(iii). -/
def SplitProductDifferential (A B P : FloerTensor.PeriodicComplex k) : Prop :=
  ∃ e : ∀ p, P.X p ≃ₗ[k] (tensorObj A B).X p,
    ∀ p (x : P.X p), e (p + 1) ((P.d p (p + 1)).hom x) =
      ((tensorObj A B).d p (p + 1)).hom (e p x)

/-- The differential identity gives the product cochain comparison of §5. -/
theorem splitProductIso {A B P : FloerTensor.PeriodicComplex k}
    (h : SplitProductDifferential A B P) : Nonempty (P ≅ tensorObj A B) := by
  obtain ⟨e, he⟩ := h
  exact ⟨FloerTensor.splitModelIso A B P e he⟩

/-- The finite tensor model in a fixed order of the factors. -/
def tensorSelfComplex : (n : ℕ) → (Fin n → FloerTensor.PeriodicComplex k) →
    FloerTensor.PeriodicComplex k
  | 0, _ => (single (ModuleCat k) (ComplexShape.up (ZMod 2)) 0).obj (ModuleCat.of k k)
  | n + 1, A => tensorObj (A 0) (tensorSelfComplex n (fun i ↦ A i.succ))

/-- If each factor has nonzero even cohomology, then so does the finite tensor model. -/
theorem tensorSelfComplex_even_nontrivial (n : ℕ) (A : Fin n → FloerTensor.PeriodicComplex k)
    (hA : ∀ i, Nontrivial ((A i).homology 0)) :
    Nontrivial ((tensorSelfComplex n A).homology 0) := by
  induction n with
  | zero =>
    let e := singleObjHomologySelfIso (ComplexShape.up (ZMod 2)) 0 (ModuleCat.of k k)
    exact e.symm.toLinearEquiv.injective.nontrivial
  | succ n ih =>
    let := hA 0
    let := ih (fun i ↦ A i.succ) fun i ↦ hA i.succ
    simpa only [tensorSelfComplex, add_zero] using
      (FloerTensor.nontrivial_homology_tensor (A 0)
        (tensorSelfComplex n (fun i ↦ A i.succ)) 0 0)

/-- A model identified with the split tensor complex has nonzero even cohomology. -/
theorem splitSelfComplex_even_nontrivial {n : ℕ} (A : Fin n → FloerTensor.PeriodicComplex k)
    (hA : ∀ i, Nontrivial ((A i).homology 0)) (P : FloerTensor.PeriodicComplex k)
    (e : P ≅ tensorSelfComplex n A) : Nontrivial (P.homology 0) := by
  let : Nontrivial (((homologyFunctor (ModuleCat k) (ComplexShape.up (ZMod 2)) 0).obj
      (tensorSelfComplex n A))) := tensorSelfComplex_even_nontrivial n A hA
  let eH := (homologyFunctor (ModuleCat k) (ComplexShape.up (ZMod 2)) 0).mapIso e
  exact eH.symm.toLinearEquiv.injective.nontrivial

end JainFirst.Floer
