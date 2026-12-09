module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighResidual
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighResidual
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighMatching
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighCount
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Transversality of the actual three-coordinate two-bead matching. -/

public noncomputable section

open Function

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local notation "E" => ℝ × ℝ × ℝ

private def lowerProjection : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def timeProjection : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def upperProjection : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def matchingJacobian (i j : Fin 3) (p : E) : E →L[ℝ] E :=
  ((Real.exp (2 * p.2.1) / axisA i) • lowerProjection +
      (2 * Real.exp (2 * p.2.1) * (p.1 / axisA i)) • timeProjection).prod
    (((Real.exp p.2.1 * lowerSlope i) • timeProjection).prod
      ((-(Real.exp (-p.2.1) * (axisB i / axisA i))) • timeProjection -
        (axisB j)⁻¹ • upperProjection))

private theorem explicitHighResidual_hasFDerivAt (i j : Fin 3) (p : E) :
    HasFDerivAt (explicitHighResidual i j) (matchingJacobian i j p) p := by
  have hr : HasFDerivAt (fun q : E ↦ q.1) lowerProjection p := lowerProjection.hasFDerivAt
  have ht : HasFDerivAt (fun q : E ↦ q.2.1) timeProjection p := timeProjection.hasFDerivAt
  have hs : HasFDerivAt (fun q : E ↦ q.2.2) upperProjection p := upperProjection.hasFDerivAt
  have h0 := (((ht.const_mul 2).exp).mul (hr.mul_const (axisA i)⁻¹)).add_const 1
  have h1 := (ht.exp.mul_const (lowerSlope i)).sub_const (upperSlope j)
  have h2 := (ht.neg.exp.mul_const (axisB i / axisA i)).sub
    ((hs.sub_const (axisA j)).mul_const (axisB j)⁻¹)
  have h := h0.prodMk (h1.prodMk h2)
  have hf : (fun q : E ↦
      (Real.exp (2 * q.2.1) * (q.1 * (axisA i)⁻¹) + 1,
       Real.exp q.2.1 * lowerSlope i - upperSlope j,
       Real.exp (-q.2.1) * (axisB i / axisA i) - (q.2.2 - axisA j) * (axisB j)⁻¹)) =
        explicitHighResidual i j := by
    funext q
    simp only [explicitHighResidual, div_eq_mul_inv]
  let D0 : E →L[ℝ] ℝ := Real.exp (2 * p.2.1) • (axisA i)⁻¹ • lowerProjection +
    (p.1 * (axisA i)⁻¹) • Real.exp (2 * p.2.1) • (2 : ℝ) • timeProjection
  let D1 : E →L[ℝ] ℝ := lowerSlope i • Real.exp p.2.1 • timeProjection
  let D2 : E →L[ℝ] ℝ := (axisB i / axisA i) • Real.exp (-p.2.1) • -timeProjection -
    (axisB j)⁻¹ • upperProjection
  have hD : HasFDerivAt (explicitHighResidual i j) (D0.prod (D1.prod D2)) p := by
    rw [← hf]
    simpa only [D0, D1, D2, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply] using h
  have hEq : matchingJacobian i j p = D0.prod (D1.prod D2) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [matchingJacobian, D0, D1, D2, ContinuousLinearMap.prod_apply,
      add_apply, sub_apply, smul_apply, neg_apply, smul_eq_mul, div_eq_mul_inv]
    congr 2 <;> ring
  rw [hEq]
  exact hD

private theorem matchingJacobian_surjective {i j : Fin 3} (a : Match i j) :
    Surjective (matchingJacobian i j (a.lowerPhase, a.duration.val, a.upperPhase)) := by
  let t := a.duration.val
  let α := Real.exp (2 * t) / axisA i
  let β := 2 * Real.exp (2 * t) * (a.lowerPhase / axisA i)
  let γ := Real.exp t * lowerSlope i
  let δ := -(Real.exp (-t) * (axisB i / axisA i))
  let ε := (axisB j)⁻¹
  have hα : α ≠ 0 := div_ne_zero (Real.exp_ne_zero _) a.axisA_ne_zero
  have hγ : γ ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) (lowerSlope_pos i a.axisA_ne_zero).ne'
  have hε : ε ≠ 0 := inv_ne_zero (axisB_ne_zero j)
  intro v
  let dT := v.2.1 / γ
  let dR := (v.1 - β * dT) / α
  let dS := (δ * dT - v.2.2) / ε
  have hT : γ * dT = v.2.1 := by rw [mul_comm]; exact div_mul_cancel₀ _ hγ
  have hR : α * dR = v.1 - β * dT := by rw [mul_comm]; exact div_mul_cancel₀ _ hα
  have hS : ε * dS = δ * dT - v.2.2 := by rw [mul_comm]; exact div_mul_cancel₀ _ hε
  refine ⟨(dR, dT, dS), ?_⟩
  simp only [matchingJacobian, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
    smul_apply, smul_eq_mul, lowerProjection, upperProjection, timeProjection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  change (α * dR + β * dT, γ * dT, δ * dT - ε * dS) = v
  rw [hR, hT, hS, sub_add_cancel, sub_sub_cancel]

/-- The actual finite-dimensional endpoint matching is transverse at every
true adapted match, in its actual lower-phase, time and upper-phase coordinates. -/
theorem AdaptiveMatch.actualHighResidual_transverse {i j : Fin 3} (a : AdaptiveMatch i j) :
    ∃ L : E →L[ℝ] E, HasFDerivAt (actualHighResidual i j) L (a.lowerPhase, a.duration.val, a.upperPhase) ∧
      Surjective L := by
  let m := adaptiveMatchEquiv i j a
  exact ⟨_, (explicitHighResidual_hasFDerivAt i j _).congr_of_eventuallyEq
    m.actualHighResidual_eventuallyEq, matchingJacobian_surjective m⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
