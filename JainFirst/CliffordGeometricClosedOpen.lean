module

public import JainFirst.CliffordInteriorRegularity
public import JainFirst.CliffordAInfinityTotal
import all JainFirst.CliffordSmithBridge

/-!
# The geometric insertion calculation in the completed Clifford comparison

The interior incidence formula is now proved for the actual two-mark hemisphere quotient.
The following conditional theorem uses that calculation in the actual total-module
normalization and bijectivity statements. Its remaining premises are the geometric
periodic cohomology identification, odd vanishing, the algebra law, identification of the
geometric divisor operation with the counted incidence fibres, and the chain equivalence
to the supplied completed total differential module with its map compatibility.

In particular, neither a Jacobian identification of the supplied total homology nor an
equality with the normalized completed map is assumed.
-/

public noncomputable section

open CategoryTheory LinearMap JainFirst.EquatorJacobian JainFirst.Floer

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

local notation "S" => Laurent (Fin n) K

/-- The ground-field structure of the actual Laurent cohomology map. -/
local instance (M : ModuleCat S) : Module K M :=
  Module.compHom M (algebraMap K S)

/-- The actual Laurent map uses the ground-field action induced by its coefficients. -/
local instance (M : ModuleCat S) : IsScalarTower K S M :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Completed geometric normalization and bijectivity, conditional only on the precise
remaining geometric comparisons. The divisor premise uses the actual interior-marked
fibres; their equality with intersection-weighted boundary counts is already proved. -/
theorem geometricCompletedTotalComparison_of_interiorInsertions
    (roots : Fin n → Kˣ) {q : Fin n → K}
    (hroot : ∀ i, (roots i : K) ^ 2 = q i) (p : Fin n → Circle)
    (C : LaurentTorusComplex (Fin n) K)
    (co : SphereQuantumPresentation q →ₗ[K] C.homology 0)
    (identify : C.homology 0 ≃ₗ[S] LaurentJacobian q)
    (hOdd : Subsingleton (C.homology 1))
    (COJac : SphereQuantumPresentation q →ₐ[K] LaurentJacobian q)
    (hAlg : ∀ a, identify (co a) = COJac a)
    (hInsertion : ∀ d : Fin n × Bool, identify (co (pointClass q d.1)) =
      Ideal.Quotient.mk (laurentCriticalIdeal q) (interiorDivisorDiscCount q p d))
    {M : Type} [AddCommGroup M] [Module (Completion roots) M]
    [Module K M] [IsScalarTower K (Completion roots) M]
    (d : Module.End (Completion roots) M) (hd : d ∘ₗ d = 0)
    (E : PeriodicTotal (completedTorusComplex roots C) ≃ₗ[Completion roots] M)
    (hE : E.toLinearMap ∘ₗ periodicTotalDifferential (completedTorusComplex roots C) =
      d ∘ₗ E.toLinearMap)
    (actualCO : SphereQuantumPresentation q →ₗ[K] d.homology hd)
    (hActual : ∀ a, actualCO a =
      E.homologyEquiv (periodicTotalDifferential_sq (completedTorusComplex roots C)) hd hE
        (completedTotalClosedOpen roots C co a)) :
    (actualCO =
      (LinearEquiv.restrictScalars K
        (transportedCompletedTarget roots C identify hOdd d hd E hE)).toLinearMap ∘ₗ
          (completedQuantumJacobianEquiv roots hroot).toLinearMap) ∧
      Function.Bijective actualCO := by
  have hcount := divisorDiscFormula_of_interiorInsertions q p (identify ∘ co) hInsertion
  have hNorm := cliffordLengthZeroNormalization_of_divisorDiscFormula q p C co identify hcount
  have hModel := actualCompletedTotalClosedOpen_eq_normalized roots hroot C co identify hOdd
    COJac hAlg hNorm d hd E hE actualCO hActual
  refine ⟨hModel, ?_⟩
  rw [hModel]
  exact (LinearEquiv.restrictScalars K
    (transportedCompletedTarget roots C identify hOdd d hd E hE)).bijective.comp
      (completedQuantumJacobianEquiv roots hroot).bijective

end JainFirst.CliffordClosedOpen
