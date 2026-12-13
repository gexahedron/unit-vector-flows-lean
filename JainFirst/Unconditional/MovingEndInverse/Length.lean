module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Add

public import JainFirst.Unconditional.MovingEndInverse.Displaced
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Fix the relative parameter while retaining the actual length variation. -/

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


theorem slice_length_derivative {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Ψ : X × (ℝ × P) → Y) (x : X) (t : ℝ) (c : P)
    (hd : DifferentiableAt ℝ Ψ (x,(t,c))) :
    DifferentiableAt ℝ (fun σ : ℝ ↦ Ψ (x,(t+σ,c))) 0 ∧
    fderiv ℝ (fun p : X × ℝ ↦ Ψ (p.1,(p.2,c))) (x,t) =
      (fderiv ℝ (fun y ↦ Ψ (y,(t,c))) x).coprod
        (fderiv ℝ (fun σ ↦ Ψ (x,(t+σ,c))) 0) := by
  let f (p : X × ℝ) := Ψ (p.1,(p.2,c))
  let g (p : X × ℝ) := (p.1,(p.2,c))
  have hg : DifferentiableAt ℝ g (x,t) := differentiableAt_fst.prodMk
    (differentiableAt_snd.prodMk (differentiableAt_const _))
  have hc : DifferentiableAt ℝ f (x,t) := hd.comp (x,t) hg
  refine ⟨?_,joint_at f x t hc⟩
  have he : DifferentiableAt ℝ f (x,t+(0:ℝ)) := by rwa [add_zero]
  have hσ : DifferentiableAt ℝ (fun σ : ℝ ↦ (x,t+σ)) 0 :=
    (differentiableAt_const _).prodMk (differentiableAt_id.const_add _)
  have h := he.comp (0:ℝ) hσ
  exact h

end JainFirst.Unconditional.MovingEndInverse
