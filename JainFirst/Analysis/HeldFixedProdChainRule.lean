module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! A within-set first derivative of an outer map at a held-fixed
coordinate, valid on non-open source sets with the usual unique
derivative condition. -/

public noncomputable section

open Function Set

namespace JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 650000

variable {X Y V Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem fderivWithin_heldFixed_prod_comp
    {f : X → Y} {F : Y × V → Z} {s : Set X} {z : X} (v : V)
    (hf : DifferentiableWithinAt ℝ f s z) (hF : DifferentiableAt ℝ F (f z,v))
    (hs : UniqueDiffWithinAt ℝ s z) :
    fderivWithin ℝ (fun w ↦ F (f w,v)) s z =
      ((fderiv ℝ F (f z,v)).comp (ContinuousLinearMap.inl ℝ Y V)).comp
        (fderivWithin ℝ f s z) := by
  let q (w : X) := (f w,v)
  have hq : HasFDerivWithinAt q ((fderivWithin ℝ f s z).prod 0) s z :=
    hf.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const v z s)
  have h := (hF.hasFDerivAt.comp_hasFDerivWithinAt z hq).fderivWithin hs
  refine h.trans ?_
  apply ContinuousLinearMap.ext
  intro w
  rfl

end JainFirst.Analysis

/-- info: 'JainFirst.Analysis.fderivWithin_heldFixed_prod_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.fderivWithin_heldFixed_prod_comp
