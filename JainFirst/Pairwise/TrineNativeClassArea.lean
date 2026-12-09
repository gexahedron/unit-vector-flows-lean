module

public import JainFirst.Pairwise.StripNativeAreaClass
public import JainFirst.Pairwise.TrineEndpointCharts
public import JainFirst.Pairwise.TrineLabelManifolds

/-! The native strip area evaluation specialized to the literal trine and equator labels. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem trineProductForm_closed : mextDeriv trineProductForm.val = 0 :=
  (SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed

/-- Symplectic area on the actual native relative class of the trine pair. -/
def trineNativeClassArea :
    PolygonClass (TopCat.of TrineProduct) (stripLabels globalTrine globalEquators) →ₗ[ℤ] ℝ :=
  let := trineLabelCharts
  have := trineLabel_isManifold
  have := trineLabel_sigmaCompact
  nativeClassArea trineProductForm_closed
    (fun j ↦ (trineLabel_isSmoothEmbedding j).contMDiff) trineLabel_mpullback_eq_zero

/-- At constant ends the actual trine strip uses the native labelled area identity.
The label embeddings and the two chart hypotheses come from the trine geometry. -/
theorem trineNativeClassArea_eq_energy_sub_hamiltonian {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
    trineNativeClassArea u.polygonClass =
      u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral) := by
  let := trineLabelCharts
  have := trineLabel_isManifold
  have := trineLabel_sigmaCompact
  have hxMinus : xMinus ∈ globalTrine ∩ globalEquators :=
    ⟨hendMinus chordStart ▸ output.property.1, hendMinus chordFinish ▸ output.property.2.1⟩
  have hxPlus : xPlus ∈ globalTrine ∩ globalEquators :=
    ⟨hendPlus chordStart ▸ input.property.1, hendPlus chordFinish ▸ input.property.2.1⟩
  obtain ⟨ψMinus, hsMinus, hzeroMinus, hMinus₀, hMinus₁, hfMinus⟩ := exists_trineEndpointChart hxMinus
  obtain ⟨ψPlus, hsPlus, hzeroPlus, hPlus₀, hPlus₁, hfPlus⟩ := exists_trineEndpointChart hxPlus
  exact u.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian
    isSymplectic_trineProductForm.isNondegenerate trineProductForm_closed
    trineLabel_isSmoothEmbedding trineLabel_mpullback_eq_zero ψMinus ψPlus hsMinus hsPlus
    hzeroMinus hzeroPlus hendMinus hendPlus hMinus₀ hMinus₁ hPlus₀ hPlus₁ hfMinus hfPlus

end JainFirst.Pairwise.TrineAmbient
