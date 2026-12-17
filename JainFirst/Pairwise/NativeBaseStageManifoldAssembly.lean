module

public import JainFirst.Pairwise.GraphVertexEndReadEquiv
public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Unconditional.PSS.NarySplitStrips
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import all JainFirst.Unconditional.PSS.NarySplitChords

/-! Actual manifold differentiation of the original physical finite product. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer GraphCoefficients TrineReindex NativeInterface.V2
open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "R" => vertexEndReadEquiv G φ
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ

/-- Actual original manifold differentiation commutes with the literal
assembly of all local curves. Empty products are included. -/
theorem hasMFDerivAt_baseAssembly (f : V → ℝ → TrineProduct) (a : V → Z)
    (hf : ∀ v, HasMFDerivAt 𝓘(ℝ) I₃ (f v) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (a v))) :
    HasMFDerivAt 𝓘(ℝ) Iₛ
      (fun t : ℝ ↦ blockAssemble e (fun v ↦ toPi (f v t))) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((R).symm a)) := by
  have hcomponent (v : V) (i : Fin 3) :
      HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun t : ℝ ↦ toPi (f v t) i) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((R).symm a (e ⟨v,i⟩))) := by
    have h := (TauCeti.hasMFDerivAt_apply i (toPi (f v 0))).comp 0
      ((contMDiff_toPi.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (hf v))
    convert h using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro t
      change t • ((R).symm a (e ⟨v,i⟩)) =
        mfderiv I₃ (sphereProductModel (Fin 3)) toPi (f v 0) (t • a v) i
      rw [map_smul,Pi.smul_apply,toPi_derivative]
      have hr := congrFun ((R).apply_symm_apply a) v
      rw [vertexEndReadEquiv_apply,vertexEndRead_apply] at hr
      fin_cases i
      · exact congrArg (fun w : Z ↦ t • w.1) hr
      · exact congrArg (fun w : Z ↦ t • w.2.1) hr
      · exact congrArg (fun w : Z ↦ t • w.2.2) hr
  have hd (d : Dart E) :
      HasMFDerivAt 𝓘(ℝ) (𝓡 2) (fun t : ℝ ↦ blockAssemble e (fun v ↦ toPi (f v t)) d) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((R).symm a d)) := by
    obtain ⟨⟨v,i⟩,rfl⟩ := (e).surjective d
    have hmap : (fun t : ℝ ↦ blockAssemble e (fun v ↦ toPi (f v t)) (e ⟨v,i⟩)) =
        (fun t : ℝ ↦ toPi (f v t) i) := by
      funext t
      exact blockAssemble_apply e (fun v ↦ toPi (f v t)) v i
    rw [hmap]
    exact hcomponent v i
  have h := TauCeti.hasMFDerivAt_pi hd
  convert h using 1
  rfl

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.hasMFDerivAt_baseAssembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.hasMFDerivAt_baseAssembly
