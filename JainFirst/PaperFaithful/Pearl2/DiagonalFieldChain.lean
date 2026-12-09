module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveField
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! The chart chain rule at the zero-time velocity. -/

public noncomputable section

open Function TauCeti
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

theorem adaptiveField_chain_at_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ProjectiveTrine → E} {q : ProjectiveTrine}
    (hf : MDifferentiableAt 𝕀 𝓘(ℝ, E) f q) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ f (frozenRateAction t q)) 0 1 =
      mfderiv 𝕀 𝓘(ℝ, E) f q (adaptiveField q) := by
  have ht : MDifferentiableAt 𝓘(ℝ) 𝕀 (fun t : ℝ ↦ frozenRateAction t q) 0 :=
    ((frozenRateAction_contMDiff.contMDiffAt (x := (0, q))).comp (0 : ℝ)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (x := (0 : ℝ)) (g := f) (f := fun t : ℝ ↦ frozenRateAction t q)
    ((frozenRateAction_zero q).symm ▸ hf) ht
  let v : Fin 3 → ℝ := mfderiv 𝓘(ℝ) 𝕀 (fun t : ℝ ↦ frozenRateAction t q) 0 1
  have he := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hc
  change mfderiv 𝓘(ℝ) 𝓘(ℝ, E) (fun t : ℝ ↦ f (frozenRateAction t q)) 0 1 =
    (mfderiv 𝕀 𝓘(ℝ, E) f (frozenRateAction 0 q)) v at he
  let d : ProjectiveTrine → ((Fin 3 → ℝ) →L[ℝ] E) := fun p ↦ mfderiv 𝕀 𝓘(ℝ, E) f p
  have hBase : d (frozenRateAction 0 q) = d q := congrArg d (frozenRateAction_zero q)
  exact he.trans ((congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] E ↦ L v) hBase).trans
    (congrArg (fun u : Fin 3 → ℝ ↦ mfderiv 𝕀 𝓘(ℝ, E) f q u)
      (adaptiveField_eq_time_derivative q).symm))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
