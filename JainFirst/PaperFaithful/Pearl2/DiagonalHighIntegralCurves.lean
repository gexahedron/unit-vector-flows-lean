module

public import JainFirst.PaperFaithful.Pearl2.DiagonalHighCorridor
public import JainFirst.PaperFaithful.Pearl2.DiagonalAffineDerivative

/-! The three counted high arcs are actual integral curves of the specified field. -/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open HighUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀

private theorem diagonalPath_velocity_at (q : ProjectiveTrine) (t : ℝ)
    (hpatch : ∀ i, projectiveMass (diagonalFlow t q) i ≤ 100 / 101) :
    HasMFDerivAt 𝓘(ℝ) 𝕀 (fun s : ℝ ↦ diagonalFlow s q) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (adaptiveField (diagonalFlow t q))) := by
  let y := diagonalFlow t q
  let shift (s : ℝ) := s - t
  let γ (s : ℝ) := frozenRateAction s y
  have hγ : (fun s : ℝ ↦ diagonalFlow s q) = γ ∘ shift := by
    funext s
    change diagonalFlow s q = frozenRateAction (s - t) y
    rw [frozenRateAction_eq_diagonal hpatch, ← Flow.map_add, sub_add_cancel]
  have hshift : shift t = 0 := sub_self t
  have hγdiff : MDifferentiableAt 𝓘(ℝ) 𝕀 γ (shift t) :=
    ((frozenRateAction_contMDiff.contMDiffAt (x := (shift t, y))).comp (shift t)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have htd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) shift t :=
    ((hasDerivAt_id t).sub_const t).differentiableAt.mdifferentiableAt
  have hsd : mfderiv 𝓘(ℝ) 𝓘(ℝ) shift t (1 : ℝ) = 1 := by
    have hs : HasDerivAt shift 1 t := (hasDerivAt_id t).sub_const t
    simp [mfderiv_eq_fderiv, hs.hasFDerivAt.fderiv, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_symm_apply]
  have hc := mfderiv_comp t hγdiff htd
  have hd := congrArg (fun L : ℝ →L[ℝ] (Fin 3 → ℝ) ↦ L 1) hc
  change mfderiv 𝓘(ℝ) 𝕀 (γ ∘ shift) t 1 =
    mfderiv 𝓘(ℝ) 𝕀 γ (shift t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) shift t 1) at hd
  have hv : mfderiv 𝓘(ℝ) 𝕀 γ (shift t) (1 : ℝ) = adaptiveField y := by
    let f (s : ℝ) : Fin 3 → ℝ := mfderiv 𝓘(ℝ) 𝕀 γ s 1
    exact (congrArg f hshift).trans (adaptiveField_eq_time_derivative y).symm
  have hVel : mfderiv 𝓘(ℝ) 𝕀 (γ ∘ shift) t 1 = adaptiveField y :=
    hd.trans ((congrArg (fun r : ℝ ↦ mfderiv 𝓘(ℝ) 𝕀 γ (shift t) r) hsd).trans hv)
  have hLin : mfderiv 𝓘(ℝ) 𝕀 (γ ∘ shift) t =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (adaptiveField y)) := by
    let L : ℝ →L[ℝ] (Fin 3 → ℝ) := mfderiv 𝓘(ℝ) 𝕀 (γ ∘ shift) t
    let v : Fin 3 → ℝ := adaptiveField y
    have hOne : L 1 = v := hVel
    change L = ((1 : ℝ →L[ℝ] ℝ).smulRight v)
    apply ContinuousLinearMap.ext
    intro r
    change L r = r • v
    calc
      L r = r • L 1 := by simpa only [smul_eq_mul, mul_one] using (map_smul L r (1 : ℝ))
      _ = _ := congrArg (r • ·) hOne
  rw [hγ]
  exact hLin ▸ (hγdiff.comp t htd).hasMFDerivAt

/-- The computed positive-time paths are actual integral curves on
their full segments, including the two finite endpoint times. -/
theorem Match.diagonalPath_integral {i j : Fin 3} (a : Match i j) :
    IsMIntegralCurveOn (fun t : ℝ ↦ diagonalFlow t (lowerPoint i a.lowerPhase)) adaptiveField
      (Icc 0 a.duration.val) := by
  intro t ht
  exact (diagonalPath_velocity_at _ _ (a.diagonalPath_corridor ht).mass_small).hasMFDerivWithinAt

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
