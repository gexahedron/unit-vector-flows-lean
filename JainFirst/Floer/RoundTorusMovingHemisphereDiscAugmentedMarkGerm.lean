module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all JainFirst.DiscSobolevBoundaryChart

/-! A true nonlinear zero chart from an invertible linearization augmented
by the marked observation. The zero fibre is restricted after the inverse
function theorem, not replaced by a linearized fibre. -/

public noncomputable section

open Function Set Topology
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option maxHeartbeats 750000

variable {X Y R : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

/-- The literal marked observation is a local coordinate on the full
nonlinear zero set if its augmentation of the state derivative is invertible. -/
theorem exists_roundTorusMovingHemisphereDisc_augmentedMarkGerm
    (f : X → Y) (a : X →L[ℝ] Y) (e : X →L[ℝ] R) (hc : ContDiff ℝ ∞ f)
    (hf : HasFDerivAt f a 0) (h0 : f 0 = 0) (hD : Bijective (a.prod e)) :
    ∃ k : OpenPartialHomeomorph {x : X // f x = 0} R,
      (⟨0, h0⟩ : {x : X // f x = 0}) ∈ k.source ∧ k ⟨0, h0⟩ = 0 ∧
      ∀ x ∈ k.source, k x = e x.val := by
  let Aug : X → Y × R := fun x ↦ (f x, e x)
  let D := a.prod e
  let L : X ≃L[ℝ] (Y × R) := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.2 hD.1) (LinearMap.range_eq_top.2 hD.2)
  have hAug : ContDiff ℝ ∞ Aug := hc.prodMk e.contDiff
  have hder : HasFDerivAt Aug L.toContinuousLinearMap 0 := by
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hf.prodMk e.hasFDerivAt
  have hs : HasStrictFDerivAt Aug L.toContinuousLinearMap 0 :=
    hAug.contDiffAt.hasStrictFDerivAt hder (by simp)
  let O := hs.toOpenPartialHomeomorph Aug
  have hO : (O : X → Y × R) = Aug := hs.toOpenPartialHomeomorph_coe
  have ha : 0 ∈ O.source := hs.mem_toOpenPartialHomeomorph_source
  let X₀ : Set X := {x | f x = 0}
  let Y₀ : Set (Y × R) := {y | y.1 = 0}
  let z₀ : X₀ := ⟨0, h0⟩
  let y₀ : Y₀ := ⟨0, rfl⟩
  have heq : ∀ x ∈ O.source, x ∈ X₀ ↔ O x ∈ Y₀ := by
    intro x _
    rw [hO]
    rfl
  let O₀ := DiscSobolev.restrictBoundary O X₀ Y₀ z₀ y₀ heq
  let H : Y₀ ≃ₜ R :=
    { toFun := fun y ↦ y.val.2
      invFun := fun r ↦ ⟨(0, r), rfl⟩
      left_inv := fun y ↦ Subtype.ext (Prod.ext y.property.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  let k := O₀.trans H.toOpenPartialHomeomorph
  have hk : ∀ x ∈ k.source, k x = e x.val := by
    intro x hx
    have Hx := DiscSobolev.restrictBoundary_apply O X₀ Y₀ z₀ y₀ heq x hx.1
    rw [hO] at Hx
    exact congrArg (fun y : Y × R ↦ y.2) Hx
  have hk₀ : z₀ ∈ k.source := ⟨ha, trivial⟩
  exact ⟨k, hk₀, (hk z₀ hk₀).trans e.map_zero, hk⟩

end JainFirst.NativeInterface.V2
