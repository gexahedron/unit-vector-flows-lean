module

public import JainFirst.Floer.RoundDiscProductLinearization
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
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 80000

private theorem index_prodMap_of_real_fredholm
    {X Y E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : X →L[ℝ] E} {b : Y →L[ℝ] F} (ha : a.IsFredholm) (hb : b.IsFredholm) :
    (a.prodMap b).index = a.index + b.index := by
  have := ha.finite_ker
  have := hb.finite_ker
  have := ha.finite_coker
  have := hb.finite_coker
  exact ContinuousLinearMap.index_prodMap a b

/-- Bounded conjugacy preserves the direct-sum Fredholm result on the exact
source and target coordinate carriers. -/
theorem roundDiscDirectSum_regular {W Z X Y E F : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : W ≃L[ℝ] (X × Y)) (f : (E × F) ≃L[ℝ] Z)
    {a : X →L[ℝ] E} {b : Y →L[ℝ] F} (ha : a.IsFredholm) (hb : b.IsFredholm)
    (haS : Surjective a) (hbS : Surjective b) :
    let T := f.toContinuousLinearMap.comp ((a.prodMap b).comp e.toContinuousLinearMap)
    T.IsFredholm ∧ T.index = a.index + b.index ∧ Surjective T := by
  refine ⟨((ha.prodMap hb).comp_equiv e).equiv_comp f, ?_, ?_⟩
  · rw [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv]
    exact index_prodMap_of_real_fredholm ha hb
  · exact f.surjective.comp ((haS.prodMap hbS).comp e.surjective)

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

/-- The direct-sum Fredholm index and onto statement in the literal Lp carrier. -/
theorem roundDiscProductDerivative_regular (a : W(P) →L[ℝ] L(E)) (b : W(Q) →L[ℝ] L(F))
    (ha : a.IsFredholm) (hb : b.IsFredholm) (haS : Surjective a) (hbS : Surjective b) :
    (roundDiscProductDerivative a b).IsFredholm ∧
      (roundDiscProductDerivative a b).index = a.index + b.index ∧
      Surjective (roundDiscProductDerivative a b) :=
  roundDiscDirectSum_regular G (H).symm ha hb haS hbS

end JainFirst.NativeInterface.V2
