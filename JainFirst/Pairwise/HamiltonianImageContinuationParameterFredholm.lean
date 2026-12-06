module

public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedParameter
public import TauCeti.Analysis.Fredholm.Stabilization
public import TauCeti.Analysis.Fredholm.Parametric

/-!
# Fredholm and index attachment for the actual finite Hamiltonian family

The finite-domain stabilization and index theorems already pinned in TauCeti
apply to the literal derivative used by `TrineContinuationParameterSectionOn`.
The state space, weight and Hamiltonian columns are unchanged. The PaperLib
Schur-reduction audit identified this missing attachment; the existing
`coprod` API supplies it without an additional dependency.

The operator is exactly `continuationStateFamilyLinearization L columns` and the
nonlinear map is exactly `continuationStateFamily Ψ columns`, at the reference
state and zero Hamiltonian parameter. No geometric continuation-time derivative,
uniform family, surjectivity, or off-reference identification is asserted.
-/

@[expose] public noncomputable section

namespace JainFirst.Floer

variable {X B : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] {n : ℕ}

/-- The literal parameter block of the finite Hamiltonian family at its reference
state. The columns are the same columns as in `continuationStateFamily`. -/
def continuationStateFamilyParameterLinearization (columns : Fin n → X → B) :
    (Fin n → ℝ) →L[ℝ] B :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (columns i 0)

omit [NormedSpace ℝ X] in
@[simp] theorem continuationStateFamilyParameterLinearization_apply
    (columns : Fin n → X → B) (a : Fin n → ℝ) :
    continuationStateFamilyParameterLinearization columns a = ∑ i, a i • columns i 0 := by
  simp [continuationStateFamilyParameterLinearization]

/-- The native simultaneous derivative is a finite-dimensional domain
stabilization of the original state derivative. -/
theorem continuationStateFamilyLinearization_eq_coprod (L : X →L[ℝ] B)
    (columns : Fin n → X → B) :
    continuationStateFamilyLinearization L columns =
      L.coprod (continuationStateFamilyParameterLinearization columns) := by
  apply ContinuousLinearMap.ext
  intro z
  simp

/-- Adjoining the literal Hamiltonian columns preserves Fredholmness, with no
surjectivity or linear-independence hypothesis on those columns. -/
theorem continuationStateFamilyLinearization_isFredholm (L : X →L[ℝ] B)
    (columns : Fin n → X → B) (hL : L.IsFredholm) :
    (continuationStateFamilyLinearization L columns).IsFredholm := by
  rw [continuationStateFamilyLinearization_eq_coprod]
  exact hL.coprod_of_finiteDimensional _

/-- Every added Hamiltonian parameter contributes one to the joint index,
including a zero or redundant column. -/
theorem continuationStateFamilyLinearization_index (L : X →L[ℝ] B)
    (columns : Fin n → X → B) (hL : L.IsFredholm) :
    (continuationStateFamilyLinearization L columns).index = L.index + (n : ℤ) := by
  rw [continuationStateFamilyLinearization_eq_coprod]
  have := hL.finite_ker
  have := hL.finite_coker
  have hn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  simpa only [hn] using L.index_coprod (continuationStateFamilyParameterLinearization columns)

/-- Fredholmness of the derivative of the actual nonlinear finite family at
the reference state and zero Hamiltonian parameter. -/
theorem fderiv_continuationStateFamily_isFredholm {Ψ : X → B}
    {columns : Fin n → X → B} {L : X →L[ℝ] B}
    (hΨ : HasFDerivAt Ψ L 0) (hc : ∀ i, DifferentiableAt ℝ (columns i) 0)
    (hL : L.IsFredholm) :
    (fderiv ℝ (continuationStateFamily Ψ columns) (0, 0)).IsFredholm := by
  rw [(hasFDerivAt_continuationStateFamily hΨ hc).fderiv]
  exact continuationStateFamilyLinearization_isFredholm L columns hL

/-- The actual nonlinear family has the state index plus the dimension of
its Hamiltonian parameter space at the same reference point. -/
theorem fderiv_continuationStateFamily_index {Ψ : X → B}
    {columns : Fin n → X → B} {L : X →L[ℝ] B}
    (hΨ : HasFDerivAt Ψ L 0) (hc : ∀ i, DifferentiableAt ℝ (columns i) 0)
    (hL : L.IsFredholm) :
    (fderiv ℝ (continuationStateFamily Ψ columns) (0, 0)).index = L.index + (n : ℤ) := by
  rw [(hasFDerivAt_continuationStateFamily hΨ hc).fderiv]
  exact continuationStateFamilyLinearization_index L columns hL

end JainFirst.Floer
