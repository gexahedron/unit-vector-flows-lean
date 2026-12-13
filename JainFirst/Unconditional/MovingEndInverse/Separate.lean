module

public import JainFirst.Unconditional.MovingEndInverse.Local
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Split the actual joint derivative into its two partial derivatives on the original normed spaces. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.MovingEndInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem joint_derivative (f : X × ℝ → Y) (hf : DifferentiableAt ℝ f 0) :
    fderiv ℝ f 0 =
      (fderiv ℝ (fun x : X ↦ f (x,0)) 0).coprod (fderiv ℝ (fun t : ℝ ↦ f (0,t)) 0) := by
  let L := ContinuousLinearMap.inl ℝ X ℝ
  let R := ContinuousLinearMap.inr ℝ X ℝ
  have hx : HasFDerivAt (fun x ↦ f (x,0)) ((fderiv ℝ f 0).comp L) 0 :=
    (show HasFDerivAt f (fderiv ℝ f 0) (L 0) by rw [map_zero]; exact hf.hasFDerivAt).comp
      (0 : X) L.hasFDerivAt
  have ht : HasFDerivAt (fun t ↦ f (0,t)) ((fderiv ℝ f 0).comp R) 0 :=
    (show HasFDerivAt f (fderiv ℝ f 0) (R 0) by rw [map_zero]; exact hf.hasFDerivAt).comp
      (0 : ℝ) R.hasFDerivAt
  rw [hx.fderiv,ht.fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change _ = fderiv ℝ f 0 (L u.1) + fderiv ℝ f 0 (R u.2)
  rw [← map_add, show L u.1 + R u.2 = u by ext <;> simp [L,R]]


end JainFirst.Unconditional.MovingEndInverse
