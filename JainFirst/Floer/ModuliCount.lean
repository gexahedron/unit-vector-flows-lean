module

public import JainFirst.FloerCountData
public import Mathlib.Data.Fintype.Card

/-!
# From finite configuration spaces to Floer coefficients

Each configuration contributes one basis monomial in its integral class.
Taking the coefficient of a class is the mod-two cardinality of its fibre.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Floer

variable {Λ T : Type*}

/-- The class-refined mod-two count of a finite type of configurations. -/
def modTwoClassCount [Finite T] (relClass : T → Λ) : AddMonoidAlgebra (ZMod 2) Λ :=
  letI := Fintype.ofFinite T
  ∑ u : T, AddMonoidAlgebra.single (relClass u) 1

/-- The coefficient of one class counts exactly the configurations in that class. -/
theorem modTwoClassCount_apply [Finite T] (relClass : T → Λ) (B : Λ) :
    (modTwoClassCount relClass).coeff B = (Nat.card {u : T // relClass u = B} : ZMod 2) := by
  classical
  let := Fintype.ofFinite T
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [modTwoClassCount, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← Finset.sum_filter]
  simp

variable {O : Type*} {G : O → O → Type*}

/-- Take the finite count in each input-output fibre, with the class read from its solutions.
The arity-zero fibre is included in exactly the same formula. -/
def countModuli
    (Moduli : ∀ (n : ℕ) (X : Fin (n + 1) → O),
      (∀ i : Fin n, G (X i.castSucc) (X i.succ)) → G (X 0) (X (Fin.last n)) → Type*)
    (relClass : ∀ n X x z, Moduli n X x z → Λ)
    [∀ n X x z, Finite (Moduli n X x z)] :
    FloerCountData (AddMonoidAlgebra (ZMod 2) Λ) O G :=
  ⟨fun n X x z ↦ modTwoClassCount (relClass n X x z)⟩

end JainFirst.Floer
