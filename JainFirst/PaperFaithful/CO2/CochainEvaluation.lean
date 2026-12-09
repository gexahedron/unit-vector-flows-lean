module

public import JainFirst.PaperFaithful.CO2.SourceChains
public import Mathlib.LinearAlgebra.Finsupp.LSum
import all JainFirst.PaperFaithful.CO2.SourceChains
import all Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The coefficient evaluation pairing before taking homology

With a finite chord basis, a cochain with values in the chord module is equivalent
to a scalar functional on based chord words: pair its output coefficient with the
distinguished chord. Both empty Hochschild inputs and arbitrarily long finite
words are included. There is no finite-length truncation or cyclic quotient.

This is a vector-space statement. To use it as a Hochschild homology pairing one
must still compare the actual differentials, using the geometric cyclic duality
or its homotopy version. Such compatibility does not follow from a choice of basis.
-/

public noncomputable section

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

variable (k Γ : Type*) [CommRing k] [Fintype Γ]

/-- The input word of a cochain, with length zero included. -/
abbrev InputWord := Σ n : ℕ, Fin n → Γ

/-- Full cochains in the chord basis, without a restriction on their parity. -/
abbrev CoefficientCochains := InputWord Γ → (Γ →₀ k)

/-- Pairing the output coefficient with the distinguished input identifies the
full coefficient cochains with scalar functions on based words. -/
@[expose] def cochainValueEquiv :
    CoefficientCochains k Γ ≃ₗ[k] (BasedWord Γ → k) where
  toFun f v := f ⟨v.1, Fin.tail v.2⟩ (v.2 0)
  invFun g w := (Finsupp.linearEquivFunOnFinite k k Γ).symm
    (fun x ↦ g ⟨w.1, Fin.cons x w.2⟩)
  left_inv f := by
    funext w
    apply (Finsupp.linearEquivFunOnFinite k k Γ).injective
    ext x
    simp
  right_inv g := by
    funext v
    rcases v with ⟨n, v⟩
    change (Finsupp.linearEquivFunOnFinite k k Γ)
      ((Finsupp.linearEquivFunOnFinite k k Γ).symm
        (fun x ↦ g ⟨n, Fin.cons x (Fin.tail v)⟩)) (v 0) = g ⟨n, v⟩
    rw [LinearEquiv.apply_symm_apply]
    simp only [Fin.cons_self_tail]
  map_add' f g := by funext v; rfl
  map_smul' a f := by funext v; rfl

/-- The full algebraic dual evaluation pairing in the literal based-word presentation. -/
def cochainEvaluationEquiv :
    CoefficientCochains k Γ ≃ₗ[k] Module.Dual k (BasedWord Γ →₀ k) :=
  cochainValueEquiv k Γ ≪≫ₗ Finsupp.llift k k k (BasedWord Γ)

/-- On a basis word the pairing is its distinguished output coefficient. -/
theorem cochainEvaluationEquiv_single (f : CoefficientCochains k Γ) (v : BasedWord Γ) :
    cochainEvaluationEquiv k Γ f (Finsupp.single v 1) =
      f ⟨v.1, Fin.tail v.2⟩ (v.2 0) := by
  simp [cochainEvaluationEquiv, cochainValueEquiv, Finsupp.llift_apply,
    Finsupp.lift_apply]

/-- Evaluation on all finite chord words separates full coefficient cochains. -/
theorem cochainEvaluation_separates (f g : CoefficientCochains k Γ)
    (h : ∀ v, cochainEvaluationEquiv k Γ f (Finsupp.single v 1) =
      cochainEvaluationEquiv k Γ g (Finsupp.single v 1)) : f = g := by
  apply (cochainEvaluationEquiv k Γ).injective
  apply Finsupp.basisSingleOne.ext
  intro v
  simpa only [Finsupp.coe_basisSingleOne] using h v

end JainFirst.PaperFaithful.CO2
