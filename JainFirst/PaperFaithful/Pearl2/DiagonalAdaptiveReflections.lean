module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveField
import all JainFirst.PaperFaithful.Pearl2.DiagonalProjectiveRates
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveSigns

/-! The actual specified field commutes with each projective coordinate reflection. -/

public noncomputable section

open Function Matrix Projectivization Set TauCeti
open scoped BigOperators ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)

private theorem projectiveMass_moment (q : ProjectiveTrine) (i : Fin 4) :
    projectiveMass q i = projectiveMomentFunction ℝ (Pi.single i 1) q := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [projectiveMass, projector_mk, rankOneProjector_apply, projectiveMomentFunction_mk]
    simp [dotProduct, Pi.single_apply, Real.norm_eq_abs, pow_two]

theorem projectiveRate_signs (ε : Fin 4 → ℤˣ) (q : ProjectiveTrine) :
    projectiveRate (ε • q) = projectiveRate q := by
  have hMass : projectiveMass (ε • q) = projectiveMass q := by
    funext i
    rw [projectiveMass_moment, projectiveMass_moment, projectiveMomentFunction_signs]
  unfold projectiveRate
  rw [hMass]

theorem frozenRateAction_signs (ε : Fin 4 → ℤˣ) (t : ℝ) (q : ProjectiveTrine) :
    frozenRateAction t (ε • q) = ε • frozenRateAction t q := by
  unfold frozenRateAction
  simp only [projectiveRate_signs]
  induction q using Projectivization.ind with
  | h v hv =>
    simp only [smul_mk, map_mk, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext k
    simp [rateLinearMap, Pi.smul_apply', Units.smul_def, zsmul_eq_mul]
    ring

private theorem frozenRateAction_reflection (b : Fin 4) (t : ℝ) (q : ProjectiveTrine) :
    frozenRateAction t (projectiveReflection b q) = projectiveReflection b (frozenRateAction t q) := by
  simpa only [projectiveReflection_apply] using
    frozenRateAction_signs (Pi.mulSingle b (-1)) t q

theorem adaptiveField_reflection (b : Fin 4) (q : ProjectiveTrine) :
    mfderiv 𝕀 𝕀 (projectiveReflection b) q (adaptiveField q) =
      adaptiveField (projectiveReflection b q) := by
  let R := projectiveReflection b
  have he : (fun t : ℝ ↦ frozenRateAction t (R q)) =
      R ∘ (fun t : ℝ ↦ frozenRateAction t q) :=
    funext fun t ↦ frozenRateAction_reflection b t q
  have hR : MDifferentiableAt 𝕀 𝕀 R q := R.contMDiff.mdifferentiableAt (by simp)
  have hTime : MDifferentiableAt 𝓘(ℝ) 𝕀 (fun t : ℝ ↦ frozenRateAction t q) 0 :=
    ((frozenRateAction_contMDiff.contMDiffAt (x := (0, q))).comp (0 : ℝ)
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (x := (0 : ℝ)) (g := R) (f := fun t : ℝ ↦ frozenRateAction t q)
    ((frozenRateAction_zero q).symm ▸ hR) hTime
  have hv := congrArg (fun L : ℝ →L[ℝ] (Fin 3 → ℝ) ↦ L 1) hc
  let v : Fin 3 → ℝ := mfderiv 𝓘(ℝ) 𝕀 (fun t : ℝ ↦ frozenRateAction t q) 0 1
  change mfderiv 𝓘(ℝ) 𝕀 (R ∘ fun t : ℝ ↦ frozenRateAction t q) 0 1 =
    mfderiv 𝕀 𝕀 R (frozenRateAction 0 q) v at hv
  let d (p : ProjectiveTrine) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := mfderiv 𝕀 𝕀 R p
  have hBase := congrArg d (frozenRateAction_zero q)
  have hVel : adaptiveField (R q) = mfderiv 𝕀 𝕀 R (frozenRateAction 0 q) v := by
    have hm := adaptiveField_eq_time_derivative (R q)
    exact hm.trans ((congrArg (fun g : ℝ → ProjectiveTrine ↦
      (mfderiv 𝓘(ℝ) 𝕀 g 0 1 : Fin 3 → ℝ)) he).trans hv)
  calc
    mfderiv 𝕀 𝕀 (projectiveReflection b) q (adaptiveField q) = d q v :=
      congrArg (fun w : Fin 3 → ℝ ↦ d q w) (adaptiveField_eq_time_derivative q)
    _ = d (frozenRateAction 0 q) v :=
      (congrArg (fun m : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) ↦ m v) hBase).symm
    _ = adaptiveField (projectiveReflection b q) := hVel.symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
