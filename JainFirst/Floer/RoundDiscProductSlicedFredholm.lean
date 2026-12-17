module

public import JainFirst.Floer.RoundDiscProductFredholm
public import TauCeti.Analysis.Fredholm.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-! Additive Fredholm indices on the native compact disc product and its true slice. -/

public noncomputable section

open Function MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ENNReal

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P : ℂ → Submodule ℝ E} {Q : ℂ → Submodule ℝ F}

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "R" => (fun z ↦ Submodule.prod (P z) (Q z))
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P
local notation:max "L(" E ")" => Lp E p μ
local notation "G" => roundDiscProductDomainEquiv (p := p) P Q
local notation "H" => roundDiscProductLpEquiv (E := E) (F := F) (p := p) μ
local notation "D" => (ℝ × ℝ)

/-- The literal derivative restricted to the true native marked slice. -/
def roundDiscProductSlicedDerivative (σ : W(P) →L[ℝ] D)
    (a : W(P) →L[ℝ] L(E)) (b : W(Q) →L[ℝ] L(F)) :
    (roundDiscProductSlice (Q := Q) σ).ker →L[ℝ] L(E × F) :=
  (roundDiscProductDerivative a b).comp (roundDiscProductSlice σ).ker.subtypeL

theorem roundDiscProductSlicedDerivative_eq (σ : W(P) →L[ℝ] D)
    (a : W(P) →L[ℝ] L(E)) (b : W(Q) →L[ℝ] L(F)) :
    roundDiscProductSlicedDerivative σ a b =
      (H).symm.toContinuousLinearMap.comp (((a.comp σ.ker.subtypeL).prodMap b).comp
        (roundDiscProductSliceEquiv σ).toContinuousLinearMap) := by
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun xy : W(P) × W(Q) ↦ (H).symm (a xy.1, b xy.2))
    (roundDiscProductSliceEquiv_val σ x).symm

/-- Additivity and surjectivity also hold on the exact marked kernel. -/
theorem roundDiscProductDerivative_sliced_regular (σ : W(P) →L[ℝ] D)
    (a : W(P) →L[ℝ] L(E)) (b : W(Q) →L[ℝ] L(F))
    (ha : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := σ.ker) (F := L(E))
      (a.comp σ.ker.subtypeL)) (hb : b.IsFredholm)
    (haS : Surjective (a.comp σ.ker.subtypeL)) (hbS : Surjective b) :
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ)
      (E := (roundDiscProductSlice (Q := Q) σ).ker) (F := L(E × F)) (roundDiscProductSlicedDerivative σ a b) ∧
    ContinuousLinearMap.index (𝕜 := ℝ)
      (E := (roundDiscProductSlice (Q := Q) σ).ker) (F := L(E × F)) (roundDiscProductSlicedDerivative σ a b) =
      ContinuousLinearMap.index (𝕜 := ℝ) (E := σ.ker) (F := L(E)) (a.comp σ.ker.subtypeL) + b.index ∧
    Surjective (roundDiscProductSlicedDerivative σ a b) := by
  let X := σ.ker
  let Y := W(Q)
  let U := (roundDiscProductSlice (Q := Q) σ).ker
  let e₀ : U ≃L[ℝ] (X × Y) := roundDiscProductSliceEquiv (Q := Q) σ
  let f₀ : (L(E) × L(F)) ≃L[ℝ] L(E × F) := (H).symm
  let a₀ : X →L[ℝ] L(E) := a.comp σ.ker.subtypeL
  let T : U →L[ℝ] L(E × F) := f₀.toContinuousLinearMap.comp ((a₀.prodMap b).comp e₀.toContinuousLinearMap)
  have he : roundDiscProductSlicedDerivative σ a b = T := roundDiscProductSlicedDerivative_eq σ a b
  have hFa : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := X) (F := L(E)) a₀ := ha
  have hSa : Function.Surjective (fun x : X ↦ a₀ x) := haS
  have h := roundDiscDirectSum_regular (W := U) (Z := L(E × F)) (X := X) (Y := Y)
    (E := L(E)) (F := L(F)) (a := a₀) (b := b) e₀ f₀ hFa hb hSa hbS
  let isF (c : U →L[ℝ] L(E × F)) : Prop :=
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := U) (F := L(E × F)) c
  let ind (c : U →L[ℝ] L(E × F)) : ℤ :=
    ContinuousLinearMap.index (𝕜 := ℝ) (E := U) (F := L(E × F)) c
  let onto (c : U →L[ℝ] L(E × F)) : Prop := Function.Surjective c
  refine ⟨?_, ?_, ?_⟩
  · exact (congrArg isF he).mpr h.1
  · exact (congrArg ind he).trans h.2.1
  · exact (congrArg onto he).mpr h.2.2

end JainFirst.NativeInterface.V2
