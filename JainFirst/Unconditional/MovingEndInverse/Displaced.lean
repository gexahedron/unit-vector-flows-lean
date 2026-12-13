module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add

public import JainFirst.Unconditional.MovingEndInverse.Separate
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! The two partial maps at a displaced state, taking a length increment at fixed relative parameter. -/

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

theorem joint_at (f : X × ℝ → Y) (x : X) (t : ℝ)
    (hf : DifferentiableAt ℝ f (x,t)) :
    fderiv ℝ f (x,t) = (fderiv ℝ (fun y ↦ f (y,t)) x).coprod
      (fderiv ℝ (fun σ : ℝ ↦ f (x,t+σ)) 0) := by
  let L := ContinuousLinearMap.inl ℝ X ℝ
  let R := ContinuousLinearMap.inr ℝ X ℝ
  have hx : HasFDerivAt (fun y ↦ f (y,t)) ((fderiv ℝ f (x,t)).comp L) x :=
    hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  have he : HasFDerivAt (fun σ : ℝ ↦ (x,t+σ)) R 0 := by
    have hh := R.hasFDerivAt (x := (0:ℝ))
    refine (hh.const_add (x,t)).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun σ ↦ by simp [R]
  have ht : HasFDerivAt (fun σ : ℝ ↦ f (x,t+σ)) ((fderiv ℝ f (x,t)).comp R) 0 :=
    (show HasFDerivAt f (fderiv ℝ f (x,t)) (x,t+0) by rw [add_zero]; exact hf.hasFDerivAt).comp
      (0 : ℝ) he
  rw [hx.fderiv,ht.fderiv]
  apply ContinuousLinearMap.ext
  intro u
  change _ = fderiv ℝ f (x,t) (L u.1) + fderiv ℝ f (x,t) (R u.2)
  rw [← map_add, show L u.1 + R u.2 = u by ext <;> simp [L,R]]

end JainFirst.Unconditional.MovingEndInverse
