module

public import JainFirst.Pairwise.TrineHeightFlowStructure
public import JainFirst.Pairwise.GraphVertexProductData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-! Block projection commutes with the literal Hamiltonian flow of a
vertex product, directly by uniqueness of the local Hamiltonian ODE.
The result does not require the factors to be height Hamiltonians. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 TrineAmbient TrineReindex NativeTrineWeights
open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (D : V → StripData trineProductForm)

local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ

/-- The actual two-time flow of the graph product restricts to the actual
two-time flow of each indexed local datum. -/
theorem vertexProduct_chordFlow_block (s t : ℝ) (x : Dart E → UnitSphere) (v : V) :
    blockRestrict e v (chordFlow (vertexProductStripData G φ D) s t x) =
      chordFlow (piData (D v)) s t (blockRestrict e v x) := by
  let P := vertexProductStripData G φ D
  let B := piData (D v)
  let γ : ℝ → Fin 3 → UnitSphere := fun r ↦ blockRestrict e v (chordFlow P s r x)
  let hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  let hω := (sphereProductForm_isSymplectic (Fin 3)).isNondegenerate
  have hHam : ∀ t y, P.hamiltonian (t,y) =
      0 + ∑ j : V, (piData (D j)).hamiltonian (t, blockRestrict e j y) := by
    intro u y
    rw [zero_add]
    exact vertexProductStripData_hamiltonian G φ D u y
  have hγ (r : ℝ) : HasMFDerivAt 𝓘(ℝ) Iπ γ r
      ((1 : ℝ →L[ℝ] ℝ).smulRight (chordVectorField B r (γ r))) := by
    have hcurve := chordFlow_hasMFDerivAt P hσ s r x
    have hp := (contMDiff_blockRestrict e v).mdifferentiableAt (by simp)
      (x := chordFlow P s r x)
    have hd : MDifferentiableAt 𝓘(ℝ) Iπ γ r := hp.comp r hcurve.mdifferentiableAt
    have he : mfderiv 𝓘(ℝ) Iπ γ r =
        (1 : ℝ →L[ℝ] ℝ).smulRight (chordVectorField B r (γ r)) := by
      apply ContinuousLinearMap.ext_ring
      simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
      have h := mfderiv_comp_apply r hp hcurve.mdifferentiableAt (1 : ℝ)
      have hc : mfderiv 𝓘(ℝ) Iₛ (fun u ↦ chordFlow P s u x) r (1 : ℝ) =
          chordVectorField P r (chordFlow P s r x) := by
        rw [hcurve.mfderiv, ContinuousLinearMap.smulRight_apply]
        exact one_smul ℝ _
      rw [hc] at h
      refine h.trans ?_
      have hres := mfderiv_blockRestrict_apply e v (chordFlow P s r x)
        (chordVectorField P r (chordFlow P s r x))
      rw [hres]
      funext i
      exact stripData_hamiltonianVectorField_blocks e (fun j ↦ piData (D j)) P hHam
        r (chordFlow P s r x) v i
    rw [← he]
    exact hd.hasMFDerivAt
  have h := timeDependentFlowOf_eq_of_hasMFDerivAt
    ((chordVectorField_smooth B hω).of_le (by simp))
    (s := s) (t := t) (γ := γ) (a := min s t - 1) (b := max s t + 1)
    (fun r _ ↦ hγ r) ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩
  have hzero : γ s = blockRestrict e v x := by simp [γ]
  rw [hzero] at h
  exact h.symm

/-- The same identity in the exact local ordered triple. -/
theorem vertexProduct_chordFlow_tuple (s t : ℝ) (x : Dart E → UnitSphere) (v : V) :
    toTuple (blockRestrict e v (chordFlow (vertexProductStripData G φ D) s t x)) =
      chordFlow (D v) s t (toTuple (blockRestrict e v x)) := by
  rw [vertexProduct_chordFlow_block G φ D, toTuple_chordFlow]

end JainFirst.Pairwise.GraphCoefficients

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexProduct_chordFlow_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexProduct_chordFlow_block

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexProduct_chordFlow_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexProduct_chordFlow_tuple
