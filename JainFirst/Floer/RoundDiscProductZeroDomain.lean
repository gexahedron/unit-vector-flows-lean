module

public import JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductLinearization

/-! The exact topological zero domain in the native two-factor marked slice. -/

public noncomputable section

open Function MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 95000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {P : ℂ → Submodule ℝ E} {Q : ℂ → Submodule ℝ F}

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "R" => (fun z ↦ Submodule.prod (P z) (Q z))
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P
local notation "G" => roundDiscProductDomainEquiv (p := p) P Q

/-- The state slice uses one moving-factor condition. Its actual nonlinear
zero set is homeomorphic to the moving slice zeros and the unsliced other
zeros, with the original inherited topologies. -/
def roundDiscProductSlicedZeroHomeomorph (σ : W(P) →L[ℝ] (ℝ × ℝ))
    (f : W(P) → Lp E p μ) (g : W(Q) → Lp F p μ) :
    {x : (roundDiscProductSlice (Q := Q) σ).ker // roundDiscProductResidual f g x.val = 0} ≃ₜ
      ({x : σ.ker // f x.val = 0} × {y : W(Q) // g y = 0}) := by
  let e := roundDiscProductSliceEquiv (Q := Q) σ
  have he (x : (roundDiscProductSlice (Q := Q) σ).ker) :
      roundDiscProductResidual f g x.val = 0 ↔ f (e x).1.val = 0 ∧ g (e x).2 = 0 := by
    have h := roundDiscProductResidual_eq_zero f g x.val
    exact h.trans (Iff.of_eq (congrArg (fun y : W(P) × W(Q) ↦ f y.1 = 0 ∧ g y.2 = 0)
      (roundDiscProductSliceEquiv_val σ x).symm))
  let k := e.toHomeomorph.subtype
    (p := fun x : (roundDiscProductSlice (Q := Q) σ).ker ↦ roundDiscProductResidual f g x.val = 0)
    (q := fun w : σ.ker × W(Q) ↦ f w.1.val = 0 ∧ g w.2 = 0) he
  let h : {x : σ.ker × W(Q) // f x.1.val = 0 ∧ g x.2 = 0} ≃ₜ
      ({x : σ.ker // f x.val = 0} × {y : W(Q) // g y = 0}) := {
    toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
    invFun := fun x ↦ ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
      (continuous_subtype_val.snd.subtype_mk _)
    continuous_invFun := (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk _ }
  exact k.trans h

/-- The homeomorphism returns the original split physical state variables,
not abstract points of an unrelated Banach space. -/
theorem roundDiscProductSlicedZeroHomeomorph_val (σ : W(P) →L[ℝ] (ℝ × ℝ))
    (f : W(P) → Lp E p μ) (g : W(Q) → Lp F p μ)
    (x : {x : (roundDiscProductSlice (Q := Q) σ).ker // roundDiscProductResidual f g x.val = 0}) :
    let y := roundDiscProductSlicedZeroHomeomorph σ f g x
    (y.1.val.val, y.2.val) = G x.val.val :=
  roundDiscProductSliceEquiv_val σ x.val

end JainFirst.NativeInterface.V2
