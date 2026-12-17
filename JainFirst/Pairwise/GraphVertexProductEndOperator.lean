module

public import JainFirst.Pairwise.GraphVertexProductFlow
public import JainFirst.Pairwise.OrdinaryStageBaseEndDifferential
public import JainFirst.Native.StripAnalysis.StripBlockEndOperator
public import JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum

/-! Block projection of the native graph-product asymptotic operator in
its actual Hamiltonian-flow frame. The local operator has the same
time, local datum and original chord start. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 TrineAmbient TrineReindex NativeTrineWeights
open JainFirst.Unconditional.PSS OrdinaryStageBase

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

/-- Bounded tangent projection into one original vertex, preserving its
chosen numbering. -/
def vertexEndRead (v : V) : W →L[ℝ] Z :=
  (ContinuousLinearMap.proj (e ⟨v,0⟩)).prod
    ((ContinuousLinearMap.proj (e ⟨v,1⟩)).prod (ContinuousLinearMap.proj (e ⟨v,2⟩)))

omit [Fintype V] [Fintype E] in
@[simp] theorem vertexEndRead_apply (v : V) (w : W) :
    vertexEndRead G φ v w = (w (e ⟨v,0⟩),(w (e ⟨v,1⟩),w (e ⟨v,2⟩))) := rfl

variable (D : V → StripData trineProductForm)
local notation "A" => vertexProductStripData G φ D

/-- Time-dependent transport of tangent vectors commutes with the literal
bounded vertex projection, in the same graph and local flow frames. -/
theorem vertexEndRead_chordFlowTangentTransport (x : Dart E → UnitSphere) (v : V)
    (t : ℝ) (w : W) :
    vertexEndRead G φ v (chordFlowTangentTransport A hσ x t w) =
      chordFlowTangentTransport (D v) ambientForm_nondegenerate
        (toTuple (blockRestrict e v x)) t (vertexEndRead G φ v w) := by
  rw [chordFlowTangentTransport_apply, chordFlowTangentTransport_apply]
  exact (base_chordFlow_mfderiv_tuple G φ A (D v) 0 t x v
    (fun p ↦ vertexProduct_chordFlow_tuple G φ D 0 t p v) w).symm


/-- The inverse of the native graph flow transport reads as the inverse
of the native local flow transport on this block. -/
theorem vertexEndRead_chordFlowTangentTransport_symm (x : Dart E → UnitSphere) (v : V)
    (t : ℝ) (w : W) :
    vertexEndRead G φ v ((chordFlowTangentTransport A hσ x t).symm w) =
      (chordFlowTangentTransport (D v) ambientForm_nondegenerate
        (toTuple (blockRestrict e v x)) t).symm (vertexEndRead G φ v w) := by
  let E₁ := chordFlowTangentTransport A hσ x t
  let E₂ := chordFlowTangentTransport (D v) ambientForm_nondegenerate
    (toTuple (blockRestrict e v x)) t
  change _ = E₂.symm _
  apply E₂.injective
  rw [← vertexEndRead_chordFlowTangentTransport G φ D x v t (E₁.symm w),
    E₁.apply_symm_apply, E₂.apply_symm_apply]

/-- The actual, not merely round-reference, compatible structure restricts
to the original local structure in native ordered coordinates. -/
theorem vertexEndRead_tangentEndomorphism (x : Dart E → UnitSphere) (v : V)
    (t : ℝ) (w : W) :
    vertexEndRead G φ v ((A).complexStructure.tangentEndomorphism (t,x) w) =
      (D v).complexStructure.tangentEndomorphism (t,toTuple (blockRestrict e v x))
        (vertexEndRead G φ v w) := by
  have hh := piData_structure (D v) t (blockRestrict e v x) (fun j ↦ w (e ⟨v,j⟩))
  rw [toTuple_derivative, toTuple_derivative] at hh
  change _ = _ at hh
  have h (i : Fin 3) : (A).complexStructure.tangentEndomorphism (t,x) w (e ⟨v,i⟩) =
      (piData (D v)).complexStructure.tangentEndomorphism (t,blockRestrict e v x)
        (fun j ↦ w (e ⟨v,j⟩)) i :=
    vertexProductStripData_structure G φ D t x w v i
  simp only [vertexEndRead_apply]
  rw [h 0, h 1, h 2]
  exact hh


/-- The flow-straightened complex structures act independently on the
actual vertex factors. Both inverse transports are the original ones. -/
theorem vertexEndRead_chordFlowPulledStructure (x : Dart E → UnitSphere) (v : V)
    (t : ℝ) (w : W) :
    vertexEndRead G φ v (chordFlowPulledStructure A hσ x t w) =
      chordFlowPulledStructure (D v) ambientForm_nondegenerate
        (toTuple (blockRestrict e v x)) t (vertexEndRead G φ v w) := by
  let R := vertexEndRead G φ v
  let E₁ := chordFlowTangentTransport A hσ x t
  let E₂ := chordFlowTangentTransport (D v) ambientForm_nondegenerate
    (toTuple (blockRestrict e v x)) t
  have hf (u : W) : R (E₁ u) = E₂ (R u) := vertexEndRead_chordFlowTangentTransport G φ D x v t u
  have hInv (z : TangentSpace Iₛ (chordFlow A 0 t x)) :
      R (E₁.symm z) = E₂.symm (R z) := by
    apply E₂.injective
    rw [← hf, E₁.apply_symm_apply, E₂.apply_symm_apply]
  have hActual (u : W) :
      R ((A).complexStructure.tangentEndomorphism (t, chordFlow A 0 t x) u) =
        (D v).complexStructure.tangentEndomorphism
          (t,chordFlow (D v) 0 t (toTuple (blockRestrict e v x))) (R u) := by
    have hh := vertexEndRead_tangentEndomorphism G φ D (chordFlow A 0 t x) v t u
    rw [vertexProduct_chordFlow_tuple] at hh
    exact hh
  change R (E₁.symm ((A).complexStructure.tangentEndomorphism (t,chordFlow A 0 t x) (E₁ w))) =
    E₂.symm ((D v).complexStructure.tangentEndomorphism
      (t,chordFlow (D v) 0 t (toTuple (blockRestrict e v x))) (E₂ (R w)))
  rw [hInv, hActual, hf]

/-- At each interior time the native, flow-straightened asymptotic
operator reads exactly as the corresponding native local end operator. -/
theorem vertexEndRead_asymptoticOperator (x : Dart E → UnitSphere) (v : V)
    (w : ℝ → W) (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    vertexEndRead G φ v (asymptoticOperator (chordFlowPulledStructure A hσ x) (fun _ ↦ 0) w t) =
      asymptoticOperator (chordFlowPulledStructure (D v) ambientForm_nondegenerate
        (toTuple (blockRestrict e v x))) (fun _ ↦ 0) (vertexEndRead G φ v ∘ w) t := by
  apply JainFirst.Native.StripAnalysis.asymptoticOperator_block_apply
  · exact (hw.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  · exact vertexEndRead_chordFlowPulledStructure G φ D x v t
  · intro u
    simp

end JainFirst.Pairwise.GraphCoefficients

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndRead

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndRead_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndRead_apply

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndRead_chordFlowTangentTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndRead_chordFlowTangentTransport

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndRead_chordFlowTangentTransport_symm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndRead_chordFlowTangentTransport_symm

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndRead_tangentEndomorphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndRead_tangentEndomorphism

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndRead_chordFlowPulledStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndRead_chordFlowPulledStructure

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndRead_asymptoticOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndRead_asymptoticOperator
