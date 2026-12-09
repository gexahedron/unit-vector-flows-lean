module

public import JainFirst.PaperFaithful.CO2.QuantumBasis
public import JainFirst.CliffordInteriorDivisor
public import JainFirst.CliffordClosedOpenCompletion
import all JainFirst.PaperFaithful.CO2.QuantumBasis
import all JainFirst.CliffordInteriorDivisor
import all JainFirst.CliffordClosedOpenCompletion

/-!
# Explicit divisor incidence normalization

The finite pole-insertion fibres determine a linear map on every quantum incidence
cell by multiplying the computed one-factor contributions. This map is bijective and
agrees with the canonical quantum--Jacobian comparison. Completion retains its full
nonreduced target. These are statements about the explicit local calculation;
comparison with the global perturbed chord counts remains a separate obligation.
-/

public noncomputable section

open JainFirst.EquatorJacobian JainFirst.CliffordClosedOpen JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

section Divisors

variable {k : Type} [Field k] {n : ℕ}

/-- The explicit map on incidence cells, using the actual interior-marked disc counts. -/
def divisorIncidenceMap (q : Fin n → k) (p : Fin n → Circle) :
    (Finset (Fin n) →₀ k) →ₗ[k] LaurentJacobian q :=
  Finsupp.linearCombination k fun a ↦ ∏ i ∈ a,
    Ideal.Quotient.mk (laurentCriticalIdeal q) (interiorDivisorDiscCount q p (i, false))

/-- On each incidence cell this is precisely the product of its Laurent coordinates. -/
@[simp] theorem divisorIncidenceMap_single (q : Fin n → k) (p : Fin n → Circle)
    (a : Finset (Fin n)) :
    divisorIncidenceMap q p (Finsupp.single a 1) =
      ∏ i ∈ a, jacobianCoordinate q i := by
  simp [divisorIncidenceMap, interiorDivisorDiscCount_class]

/-- The computed incidence map equals the canonical quantum--Jacobian map in the
constructed source presentation; no multiplicativity hypothesis is supplied. -/
theorem divisorIncidenceMap_eq (q : Fin n → k) (p : Fin n → Circle) :
    divisorIncidenceMap q p = (quantumToJacobian q).toLinearMap ∘ₗ
      (quantumPresentation q).symm.toLinearMap := by
  apply Finsupp.basisSingleOne.ext
  intro a
  change divisorIncidenceMap q p (Finsupp.single a 1) =
    quantumToJacobian q ((quantumPresentation q).symm (Finsupp.single a 1))
  have he : (quantumPresentation q).symm (Finsupp.single a 1) =
      ∏ i ∈ a, pointClass q i :=
    (LinearEquiv.symm_apply_eq _).mpr (quantumPresentation_prod q a).symm
  rw [he, divisorIncidenceMap_single, map_prod]
  simp only [quantumToJacobian_pointClass]

/-- Nonzero weights make the explicit pole-incidence map bijective. -/
theorem divisorIncidenceMap_bijective (q : Fin n → k) (hq : ∀ i, q i ≠ 0)
    (p : Fin n → Circle) : Function.Bijective (divisorIncidenceMap q p) := by
  rw [divisorIncidenceMap_eq]
  exact (quantumToJacobian_bijective hq).comp (quantumPresentation q).symm.bijective

end Divisors

section Completion

variable {k ι : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]
  (q : ι → k) (roots : ι → kˣ) (hroot : ∀ i, (roots i : k) ^ 2 = q i)

/-- The complete, normalized local calculation in the fixed incidence presentation. -/
def completedIncidenceEquiv :
    (Finset ι →₀ k) ≃ₗ[k] CompletedJacobian roots q :=
  (quantumPresentation q).symm ≪≫ₗ
    (completedQuantumJacobianEquiv roots hroot).toLinearEquiv

/-- Each completed incidence value retains the full product of coordinate classes. -/
theorem completedIncidenceEquiv_single (a : Finset ι) :
    completedIncidenceEquiv q roots hroot (Finsupp.single a 1) =
      ∏ i ∈ a, Ideal.Quotient.mk _
        (algebraMap (Laurent ι k) (Completion roots)
          (laurentCoordinate (K := k) i : Laurent ι k)) := by
  change completedQuantumJacobianEquiv roots hroot
    ((quantumPresentation q).symm (Finsupp.single a 1)) = _
  rw [(LinearEquiv.symm_apply_eq _).mpr (quantumPresentation_prod q a).symm, map_prod]
  simp only [completedQuantumJacobianEquiv_pointClass]

/-- The explicit local count is bijective after completion, including at degenerate
critical points and in dimension zero. -/
theorem completedIncidenceEquiv_bijective :
    Function.Bijective (completedIncidenceEquiv q roots hroot) :=
  (completedIncidenceEquiv q roots hroot).bijective

end Completion

end JainFirst.PaperFaithful.CO2
