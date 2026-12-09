module

public import JainFirst.Floer.RoundDiscProductZeroDomain
public import JainFirst.Floer.GraphDiscRightSliceNormalization
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductZeroDomain

/-! The exact right-active two-factor zero carrier. The original source
slots stay in their original order and the constant factor is unsliced. -/

public noncomputable section

open Function MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P : ℂ → Submodule ℝ E} {Q : ℂ → Submodule ℝ F}

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P
local notation "G" => roundDiscProductDomainEquiv (p := p) P Q

/-- Read the original right factor's marked slice, leaving its left
constant companion completely unrestricted. -/
@[expose] def graphStageActiveRightSlice (σ : W(Q) →L[ℝ] (ℝ × ℝ)) :
    W(fun z ↦ (P z).prod (Q z)) →L[ℝ] (ℝ × ℝ) :=
  σ.comp ((ContinuousLinearMap.snd ℝ W(P) W(Q)).comp (G).toContinuousLinearMap)

/-- The literal native right-active source decomposes continuously into
the unsliced left source and the actual right source slice. -/
@[expose] def graphStageActiveRightSliceEquiv (σ : W(Q) →L[ℝ] (ℝ × ℝ)) :
    (graphStageActiveRightSlice (P := P) σ).ker ≃L[ℝ] (W(P) × σ.ker) := by
  let S := (graphStageActiveRightSlice (P := P) σ).ker
  let c := (G).toContinuousLinearMap.comp S.subtypeL
  let fst := (ContinuousLinearMap.fst ℝ W(P) W(Q)).comp c
  let snd := ((ContinuousLinearMap.snd ℝ W(P) W(Q)).comp c).codRestrict σ.ker
    (fun x ↦ x.property)
  let j := (ContinuousLinearMap.id ℝ W(P)).prodMap σ.ker.subtypeL
  let r := ((G).symm.toContinuousLinearMap.comp j).codRestrict S (by
    intro x
    change σ (G ((G).symm (x.1, x.2.val))).2 = 0
    rw [(G).apply_symm_apply]
    exact x.2.property)
  refine ContinuousLinearEquiv.equivOfInverse (fst.prod snd) r ?_ ?_
  · intro x
    exact Subtype.ext ((G).symm_apply_apply x.val)
  · intro x
    have h := (G).apply_symm_apply (x.1, x.2.val)
    apply Prod.ext
    · change (G ((G).symm (x.1, x.2.val))).1 = x.1
      exact congrArg Prod.fst h
    · apply Subtype.ext
      change (G ((G).symm (x.1, x.2.val))).2 = x.2.val
      exact congrArg Prod.snd h

theorem graphStageActiveRightSliceEquiv_val (σ : W(Q) →L[ℝ] (ℝ × ℝ))
    (x : (graphStageActiveRightSlice (P := P) σ).ker) :
    let y := graphStageActiveRightSliceEquiv (P := P) σ x
    (y.1, y.2.val) = G x.val := rfl

/-- The right-active original nonlinear zero set is exactly the product
of the constant left zero set and the retained right slice zero set. -/
def graphStageActiveRightZeroHomeomorph (σ : W(Q) →L[ℝ] (ℝ × ℝ))
    (f : W(P) → Lp E p μ) (g : W(Q) → Lp F p μ) :
    {x : (graphStageActiveRightSlice (P := P) σ).ker //
      roundDiscProductResidual f g x.val = 0} ≃ₜ
      ({x : W(P) // f x = 0} × {y : σ.ker // g y.val = 0}) := by
  let e := graphStageActiveRightSliceEquiv (P := P) σ
  have he (x : (graphStageActiveRightSlice (P := P) σ).ker) :
      roundDiscProductResidual f g x.val = 0 ↔ f (e x).1 = 0 ∧ g (e x).2.val = 0 := by
    have h := roundDiscProductResidual_eq_zero f g x.val
    exact h.trans (Iff.of_eq (congrArg (fun y : W(P) × W(Q) ↦ f y.1 = 0 ∧ g y.2 = 0)
      (graphStageActiveRightSliceEquiv_val σ x).symm))
  let k := e.toHomeomorph.subtype
    (p := fun x : (graphStageActiveRightSlice (P := P) σ).ker ↦ roundDiscProductResidual f g x.val = 0)
    (q := fun w : W(P) × σ.ker ↦ f w.1 = 0 ∧ g w.2.val = 0) he
  let h : {x : W(P) × σ.ker // f x.1 = 0 ∧ g x.2.val = 0} ≃ₜ
      ({x : W(P) // f x = 0} × {y : σ.ker // g y.val = 0}) := {
    toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
    invFun := fun x ↦ ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
      (continuous_subtype_val.snd.subtype_mk _)
    continuous_invFun := (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk _ }
  exact k.trans h

theorem graphStageActiveRightZeroHomeomorph_val (σ : W(Q) →L[ℝ] (ℝ × ℝ))
    (f : W(P) → Lp E p μ) (g : W(Q) → Lp F p μ)
    (x : {x : (graphStageActiveRightSlice (P := P) σ).ker //
      roundDiscProductResidual f g x.val = 0}) :
    let y := graphStageActiveRightZeroHomeomorph σ f g x
    (y.1.val, y.2.val.val) = G x.val.val :=
  graphStageActiveRightSliceEquiv_val σ x.val

end JainFirst.NativeInterface.V2
