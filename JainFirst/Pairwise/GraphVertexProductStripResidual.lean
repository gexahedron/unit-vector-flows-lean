module

public import JainFirst.Pairwise.GraphVertexProductEndOperator
public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Unconditional.PSS.NarySplitStrips
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Strips

/-! The native, nonlinear graph residual itself, before taking its first
variation, restricts to the local native residual on each ordered vertex
block. This holds away from the zero set. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 TrineAmbient TrineReindex NativeTrineWeights NativeInterface.V2
open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (D : V → StripData trineProductForm)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "A" => vertexProductStripData G φ D
local notation "Square" => ChordInterval × ChordInterval

/-- All entries are from the same graph map; the real time and the
Hamiltonian term are those of the original selected vertex datum. -/
theorem vertexEndRead_stripResidual
    (f : C(Square,Dart E → UnitSphere))
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (stripMap f) JainFirst.Floer.closedStrip)
    (v : V) {z : ℝ × ℝ} (hz : z ∈ JainFirst.Floer.openStrip) :
    vertexEndRead G φ v (stripResidual A f z) =
      stripResidual (D v) (tupleMap (blockMapC e v f)) z := by
  let A₀ (j : V) := piData (D j)
  have hHam : ∀ t y, (A).hamiltonian (t,y) =
      0 + ∑ j : V, (A₀ j).hamiltonian (t, blockRestrict e j y) := by
    intro t y
    rw [zero_add]
    exact vertexProductStripData_hamiltonian G φ D t y
  have hb := blockMapC_smooth e v (f := f) hf
  have hx := mfderiv_stripMap_blockMap_apply e v (f := f) hf hz (1,0)
  have ht := stripTimeDerivative_blockMap e A₀ A hHam v (f := f) hf hz
  have hh := tupleMap_residual (D v) (f := blockMapC e v f) hb hz
  rw [hx, ht, toTuple_derivative] at hh
  unfold stripResidual
  rw [hh]
  simp only [vertexEndRead_apply]
  have h (i : Fin 3) : (A).complexStructure.tangentEndomorphism (z.2,stripMap f z)
        (stripTimeDerivative A f z) (e ⟨v,i⟩) =
      (A₀ v).complexStructure.tangentEndomorphism (z.2,blockRestrict e v (stripMap f z))
        (fun j ↦ stripTimeDerivative A f z (e ⟨v,j⟩)) i :=
    vertexProductStripData_structure G φ D z.2 (stripMap f z) (stripTimeDerivative A f z) v i
  change (_ + (A).complexStructure.tangentEndomorphism (z.2,stripMap f z)
      (stripTimeDerivative A f z) (e ⟨v,0⟩),
    _ + (A).complexStructure.tangentEndomorphism (z.2,stripMap f z)
      (stripTimeDerivative A f z) (e ⟨v,1⟩),
    _ + (A).complexStructure.tangentEndomorphism (z.2,stripMap f z)
      (stripTimeDerivative A f z) (e ⟨v,2⟩)) = _
  rw [h 0, h 1, h 2]
  rfl

end JainFirst.Pairwise.GraphCoefficients

/-- info: 'JainFirst.Pairwise.GraphCoefficients.vertexEndRead_stripResidual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.GraphCoefficients.vertexEndRead_stripResidual
