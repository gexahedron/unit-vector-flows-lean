module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalDiagonal
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceConformalTarget
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# The closed span of the exact diagonally encoded first jets

The new completed source is the closed span of the literal encoded jets
of the very same smooth functions and moving trace condition. The
identification is a continuous linear equivalence at each fixed scale.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict JainFirst.Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Same smooth core, same weight and traces; only the three actual
coordinate slots are explicitly encoded. -/
def conformalEncodedCore (k : Point → ℝ) (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    Set (StripLp (E := E × E × E) 4) :=
  {v | ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ JainFirst.Floer.closedStrip ∧ HasCompactSupport ξ ∧
    (∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) ∧
    (v : Point → E × E × E) =ᵐ[ν] fun z ↦ faceJetDiagonal (k z) (stripJet δ ξ z)}

def ConformalEncodedW1p (k : Point → ℝ) (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    Submodule ℝ (StripLp (E := E × E × E) 4) :=
  (Submodule.span ℝ (conformalEncodedCore k δ planes)).topologicalClosure

theorem conformalJetLpEquiv_image_core {k : Point → ℝ} (hk : Continuous k)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ z, m ≤ k z) (hhi : ∀ z, k z ≤ M)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    faceJetLpEquiv hk hm hlo hhi '' stripCore δ planes 4 = conformalEncodedCore k δ planes := by
  ext v
  constructor
  · rintro ⟨u, ⟨ξ, hs, hc, hp, hu⟩, rfl⟩
    refine ⟨ξ, hs, hc, hp, ?_⟩
    filter_upwards [faceJetLpEquiv_ae hk hm hlo hhi u, hu] with z h₁ h₂
    exact h₁.trans (congrArg (faceJetDiagonal (k z)) h₂)
  · rintro ⟨ξ, hs, hc, hp, hv⟩
    let e := faceJetLpEquiv (E := E) hk hm hlo hhi
    refine ⟨e.symm v, ⟨ξ, hs, hc, hp, ?_⟩, e.apply_symm_apply v⟩
    filter_upwards [faceJetLpEquiv_symm_ae hk hm hlo hhi v, hv] with z h₁ h₂
    rw [h₁, h₂, faceJetDiagonal_inverse (hm.trans_le (hlo z)).ne']

/-- The immediate source equivalence of the two literal completed jet
spaces. The true regional chart is read through the inverse of this map. -/
def conformalSourceEquiv_of_factor {k : Point → ℝ} (hk : Continuous k)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ z, m ≤ k z) (hhi : ∀ z, k z ≤ M)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    StripW1p δ planes 4 ≃L[ℝ] ConformalEncodedW1p k δ planes := by
  let e := faceJetLpEquiv (E := E) hk hm hlo hhi
  have hMaps : (StripW1p δ planes 4).map e.toLinearEquiv.toLinearMap =
      ConformalEncodedW1p k δ planes := by
    apply SetLike.coe_injective
    change e.toHomeomorph '' closure ((Submodule.span ℝ (stripCore δ planes 4)) : Set _) =
      closure ((Submodule.span ℝ (conformalEncodedCore k δ planes)) : Set _)
    refine (e.toHomeomorph.image_closure _).trans (congrArg closure ?_)
    let V : Type := StripLp (E := E × E × E) 4
    let P : Submodule ℝ V := Submodule.span ℝ (stripCore δ planes 4)
    let Q : Submodule ℝ V := Submodule.span ℝ (conformalEncodedCore k δ planes)
    let g : V →ₗ[ℝ] V := e.toLinearEquiv.toLinearMap
    have hCore : g '' stripCore δ planes 4 = conformalEncodedCore k δ planes :=
      conformalJetLpEquiv_image_core hk hm hlo hhi δ planes
    have hSpan : P.map g = Q := by
      change (Submodule.span ℝ (stripCore δ planes 4)).map g =
        Submodule.span ℝ (conformalEncodedCore k δ planes)
      rw [Submodule.map_span, hCore]
    change g '' (P : Set V) = (Q : Set V)
    exact (Submodule.map_coe g P).symm.trans (congrArg (fun U : Submodule ℝ V ↦ (U : Set V)) hSpan)
  exact e.ofSubmodules _ _ hMaps

/-- The actual completed conformal jet source at the original positive
insertion scale. Each of the three native jet slots is encoded separately. -/
abbrev FaceConformalW1p (upper : Bool) (node ε δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ E) :=
  ConformalEncodedW1p (faceSqrtFactor upper node ε) δ planes

/-- Exact fixed-scale coordinates for the original completed source.
There is no scale-uniform assertion of norm equivalence. -/
def faceConformalSourceEquiv (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) :
    StripW1p δ planes 4 ≃L[ℝ] FaceConformalW1p upper node ε δ planes :=
  conformalSourceEquiv_of_factor (faceSqrtFactor_continuous upper node hε) (faceSqrtFactor_lower_pos hε)
    (fun z ↦ (faceSqrtFactor_bounds upper node hε z).1)
    (fun z ↦ (faceSqrtFactor_bounds upper node hε z).2) δ planes

/-- State and derivative slots in the encoded source: these are the
true original weak jet slots; no derivative of a reweighted state has
been substituted. -/
theorem faceConformalSourceEquiv_ae (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E) (v : StripW1p δ planes 4) :
    ((faceConformalSourceEquiv upper node hε δ planes v).val : Point → E × E × E) =ᵐ[ν]
      fun z ↦ faceJetDiagonal (faceSqrtFactor upper node ε z) (v.val z) := by
  change ((faceJetLpEquiv (faceSqrtFactor_continuous upper node hε)
    (faceSqrtFactor_lower_pos hε) (fun z ↦ (faceSqrtFactor_bounds upper node hε z).1)
    (fun z ↦ (faceSqrtFactor_bounds upper node hε z).2) v.val :
      Point → E × E × E)) =ᵐ[ν] _
  exact faceJetLpEquiv_ae _ _ _ _ v.val

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.conformalJetLpEquiv_image_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.conformalJetLpEquiv_image_core

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.faceConformalSourceEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.faceConformalSourceEquiv

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.faceConformalSourceEquiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.faceConformalSourceEquiv_ae
