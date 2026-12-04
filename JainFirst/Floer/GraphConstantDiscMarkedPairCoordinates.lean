module

public import JainFirst.Floer.GraphConstantDiscMarkedSection
public import JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductLinearization

/-! Exact kernel, zero-space and boundary-support coordinates for pairs
of constant discs. Every coordinate reads the original completed raw
source through the literal product domain equivalence. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti Topology
open JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) (fun _ : ℂ ↦ P)

/-- The product boundary plane is the product of the original planes,
with its inherited norm and the literal component values. -/
def graphConstantDiscPairTangentEquiv (P : Submodule ℝ E) (Q : Submodule ℝ F) :
    (P × Q) ≃L[ℝ] P.prod Q where
  toLinearEquiv := (Submodule.prodEquiv P Q).symm
  continuous_toFun := (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
    (continuous_subtype_val.snd.subtype_mk _)

/-- The actual paired derivative kernel splits into the two actual
factor kernels, without any abstract dimension identification. -/
def graphConstantDiscPairKernelEquiv (P : Submodule ℝ E) (Q : Submodule ℝ F)
    (a : W(P) →L[ℝ] Lp E p μ) (b : W(Q) →L[ℝ] Lp F p μ) :
    (roundDiscProductDerivative a b).ker ≃L[ℝ] (a.ker × b.ker) := by
  let G := roundDiscProductDomainEquiv (p := p) (fun _ ↦ P) (fun _ ↦ Q)
  let D := roundDiscProductDerivative a b
  have he (x : W(P.prod Q)) : D x = 0 ↔ a (G x).1 = 0 ∧ b (G x).2 = 0 :=
    roundDiscProductResidual_eq_zero a b x
  let L : D.ker →L[ℝ] W(P) × W(Q) := G.toContinuousLinearMap.comp D.ker.subtypeL
  let A := ((ContinuousLinearMap.fst ℝ W(P) W(Q)).comp L).codRestrict a.ker
    (fun x ↦ ((he x.val).1 x.property).1)
  let B := ((ContinuousLinearMap.snd ℝ W(P) W(Q)).comp L).codRestrict b.ker
    (fun x ↦ ((he x.val).1 x.property).2)
  let inv := (G.symm.toContinuousLinearMap.comp
    (a.ker.subtypeL.prodMap b.ker.subtypeL)).codRestrict D.ker (by
      intro x
      apply (he _).2
      change a (G (G.symm (x.1.val, x.2.val))).1 = 0 ∧
        b (G (G.symm (x.1.val, x.2.val))).2 = 0
      rw [G.apply_symm_apply]
      exact ⟨x.1.property, x.2.property⟩)
  refine ContinuousLinearEquiv.equivOfInverse (A.prod B) inv ?_ ?_
  · intro x
    exact Subtype.ext (G.symm_apply_apply x.val)
  · intro x
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (G.apply_symm_apply (x.1.val, x.2.val)))
    · exact Subtype.ext (congrArg Prod.snd (G.apply_symm_apply (x.1.val, x.2.val)))

/-- The kernel coordinates retain both original completed raw jets. -/
theorem graphConstantDiscPairKernelEquiv_val (P : Submodule ℝ E) (Q : Submodule ℝ F)
    (a : W(P) →L[ℝ] Lp E p μ) (b : W(Q) →L[ℝ] Lp F p μ)
    (x : (roundDiscProductDerivative a b).ker) :
    let y := graphConstantDiscPairKernelEquiv P Q a b x
    (y.1.val, y.2.val) = roundDiscProductDomainEquiv (fun _ ↦ P) (fun _ ↦ Q) x.val := rfl

/-- The unsliced nonlinear zero set is exactly the product of the
original nonlinear zero sets, with their inherited topologies. -/
def graphConstantDiscPairZeroHomeomorph (P : Submodule ℝ E) (Q : Submodule ℝ F)
    (f : W(P) → Lp E p μ) (g : W(Q) → Lp F p μ) :
    {x : W(P.prod Q) // roundDiscProductResidual f g x = 0} ≃ₜ
      ({x : W(P) // f x = 0} × {y : W(Q) // g y = 0}) := by
  let G := roundDiscProductDomainEquiv (p := p) (fun _ ↦ P) (fun _ ↦ Q)
  let H := G.toHomeomorph.subtype
    (p := fun x ↦ roundDiscProductResidual f g x = 0)
    (q := fun x : W(P) × W(Q) ↦ f x.1 = 0 ∧ g x.2 = 0)
    (roundDiscProductResidual_eq_zero f g)
  let K : {x : W(P) × W(Q) // f x.1 = 0 ∧ g x.2 = 0} ≃ₜ
      ({x : W(P) // f x = 0} × {y : W(Q) // g y = 0}) := {
    toFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
    invFun := fun x ↦ ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    continuous_toFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
      (continuous_subtype_val.snd.subtype_mk _)
    continuous_invFun := (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk _ }
  exact H.trans K

/-- The product nonlinear zero coordinates have their original source
values in the original order. -/
theorem graphConstantDiscPairZeroHomeomorph_val (P : Submodule ℝ E) (Q : Submodule ℝ F)
    (f : W(P) → Lp E p μ) (g : W(Q) → Lp F p μ)
    (x : {x : W(P.prod Q) // roundDiscProductResidual f g x = 0}) :
    let y := graphConstantDiscPairZeroHomeomorph P Q f g x
    (y.1.val, y.2.val) = roundDiscProductDomainEquiv (fun _ ↦ P) (fun _ ↦ Q) x.val := rfl

/-- The original product support is exactly the pair of its original
support points, with the subspace topology. -/
def graphConstantDiscPairSupportHomeomorph {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N] (S : Set M) (T : Set N) :
    (S × T) ≃ₜ (S ×ˢ T : Set (M × N)) where
  toFun := fun x ↦ ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  invFun := fun x ↦ (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  continuous_toFun := (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.fst.subtype_mk _).prodMk
    (continuous_subtype_val.snd.subtype_mk _)

end JainFirst.NativeInterface.V2
