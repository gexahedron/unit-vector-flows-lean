module

public import JainFirst.EquatorJacobianCompletion
public import JainFirst.PeriodicCohomologyBaseChange

/-!
# Completion of the length-zero closed–open comparison

The completed map is induced by the unit of scalar extension on cohomology.
After the Laurent Floer cohomology is identified with the Jacobian, this map
is an isomorphism because the Jacobian is already supported at the critical point.
-/

@[expose] public noncomputable section

open CategoryTheory JainFirst.EquatorJacobian
open scoped TensorProduct

namespace JainFirst.Floer

variable {k ι : Type} [Field k] [CharP k 2] [Fintype ι]
  (roots : ι → kˣ) {q : ι → k}

local notation "S" => Laurent ι k
local notation "R" => Completion roots

/-- The Laurent torus self-Floer complex is square zero because its two endpoint
potentials are equal. This type denotes the underlying two-periodic cochain model. -/
abbrev LaurentTorusComplex (ι k : Type) [Field k] :=
  CochainComplex (ModuleCat (Laurent ι k)) (ZMod 2)

/-- The scalar extension of a length-zero closed–open map, as used in §3.2. -/
def completedClosedOpen {Q : Type} (C : LaurentTorusComplex ι k)
    (co : Q → C.homology 0) (x : Q) :
    ((periodicBaseChange S R).obj C).homology 0 :=
  (completedPeriodicCohomologyIso roots C 0).hom (1 ⊗ₜ[S] co x)

/-- The universal Jacobian identification in §3.2, with the cohomology computed from
the universal torus complex. Smith, Proposition C.7 and Theorem C.8. -/
def HasLaurentJacobian (C : LaurentTorusComplex ι k) (q : ι → k) : Prop :=
  Nonempty ((C.homology 0) ≃ₗ[S] LaurentJacobian q) ∧ Subsingleton (C.homology 1)

/-- The length-zero isomorphism in §3.2. Smith, Proposition C.7 and Theorem C.8.
The odd target is handled by the separate Laurent Jacobian comparison. -/
def SmithLengthZeroComparison {Q : Type} (C : LaurentTorusComplex ι k)
    (co : Q → C.homology 0) : Prop :=
  Function.Bijective co

/-- The map adjoining the completed coefficients to the Laurent Jacobian is the
canonical map to the completed quotient under the tensor comparison. -/
theorem jacobianTensorEquiv_one_tmul_eq (hroot : ∀ i, (roots i : k) ^ 2 = q i)
    (a : LaurentJacobian q) :
    jacobianTensorEquiv roots q (1 ⊗ₜ[S] a) = jacobianBaseChangeEquiv roots hroot a := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [jacobianTensorEquiv_one_tmul, jacobianBaseChangeEquiv_mk]

/-- Flat base change and the support of the Laurent Jacobian make the completed
length-zero map bijective whenever the Laurent length-zero map is bijective. -/
theorem completedClosedOpen_bijective {Q : Type}
    (hroot : ∀ i, (roots i : k) ^ 2 = q i)
    (C : LaurentTorusComplex ι k) (co : Q → C.homology 0)
    (hJac : HasLaurentJacobian C q) (hCO : SmithLengthZeroComparison C co) :
    Function.Bijective (completedClosedOpen roots C co) := by
  obtain ⟨⟨e⟩, _⟩ := hJac
  let eR : (R ⊗[S] C.homology 0) ≃ₗ[R] (R ⊗[S] LaurentJacobian q) := e.baseChange S R _ _
  let eC := (completedPeriodicCohomologyIso roots C 0).toLinearEquiv
  let eJ := jacobianTensorEquiv roots q
  let h := eC.symm.trans (eR.trans eJ)
  have heq : h ∘ completedClosedOpen roots C co = jacobianBaseChangeEquiv roots hroot ∘ e ∘ co := by
    funext x
    change eJ (eR (eC.symm (eC (1 ⊗ₜ[S] co x)))) = _
    rw [LinearEquiv.symm_apply_apply]
    change eJ (e.baseChange S R _ _ (1 ⊗ₜ[S] co x)) = _
    rw [LinearEquiv.baseChange_tmul]
    exact jacobianTensorEquiv_one_tmul_eq roots hroot (e (co x))
  have hbij : Function.Bijective (h ∘ completedClosedOpen roots C co) := by
    rw [heq]
    exact (jacobianBaseChangeEquiv roots hroot).bijective.comp (e.bijective.comp hCO)
  have heq' : completedClosedOpen roots C co = h.symm ∘ (h ∘ completedClosedOpen roots C co) := by
    funext x
    exact (h.symm_apply_apply _).symm
  rw [heq']
  exact h.symm.bijective.comp hbij

end JainFirst.Floer
