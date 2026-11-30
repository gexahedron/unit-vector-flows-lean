module

public import JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.TopUnaryFrames

/-!
# The actual transverse upper unary crossings

The unsquared coordinate with pivot two defines the true output flag.
Its derivative comes from the physical rotating second mark at each of
the three computed intersections.
-/

public noncomputable section

open Complex Filter Function Metric Projectivization Set TauCeti
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₂" => trineShearMorsePoint (2 : Fin 4)

private def coeffA : Fin 3 → ℝ := ![0, Real.sqrt 3, -Real.sqrt 3]
private def coeffB : Fin 3 → ℝ := ![1, -2, -2]

private theorem realProjector_swap (p : ℙ ℝ (Fin 4 → ℝ)) :
    projector p 3 2 = projector p 2 3 := by
  induction p using Projectivization.ind with
  | h v hv =>
    simp [projector_mk, rankOneProjector_apply, mul_comm]

private theorem topNormal_formula (i : Fin 3) (w : Circle) :
    affineChart (2 : Fin 4) (projectiveTrineHomeomorph.symm (topBoundary i w)) (2 : Fin 3) =
      (coeffA i * (1 - (w : ℂ).re) + coeffB i * (w : ℂ).im) / (1 - (w : ℂ).re) := by
  rw [affineChart_eq_projector_div]
  change topProj i w 3 2 / topProj i w 2 2 = _
  have hSwap : topProj i w 3 2 = topProj i w 2 3 :=
    realProjector_swap (projectiveTrineHomeomorph.symm (topBoundary i w))
  rw [hSwap, (topBoundary_projector i w).1, (topBoundary_projector i w).2.2]
  by_cases h : 1 - (w : ℂ).re = 0
  · fin_cases i <;> simp [h]
  · fin_cases i <;> simp [coeffA, coeffB] <;> field_simp [h] <;> ring

/-- The genuine degree-two unstable cell is cut out on the open pivot-two
chart by the unsquared last affine coordinate. -/
theorem unstable_two_iff_normal_zero (q : TrineLevel)
    (hq : projectiveTrineHomeomorph.symm q ∈ affineOpen 2) :
    q ∈ (Φ).unstableSet p₂ ↔
      affineChart (2 : Fin 4) (projectiveTrineHomeomorph.symm q) (2 : Fin 3) = 0 := by
  have h := affineChart_zero_iff_not_mem_affineOpen (2 : Fin 4) hq (2 : Fin 3)
  change affineChart (2 : Fin 4) (projectiveTrineHomeomorph.symm q) (2 : Fin 3) = 0 ↔
    projectiveTrineHomeomorph.symm q ∉ affineOpen 3 at h
  have h2 : projector (projectiveTrineHomeomorph.symm q) 2 2 ≠ 0 := fun he ↦
    (projector_apply_self_eq_zero_iff.1 he) hq
  rw [unstable_two_projector, and_iff_right h2, h, projector_apply_self_eq_zero_iff]

private def phaseAngle (i : Fin 3) (t : ℝ) : Circle := topPhase i * Circle.exp t

private theorem phaseAngle_re (i : Fin 3) (t : ℝ) :
    (phaseAngle i t : ℂ).re =
      (topPhase i : ℂ).re * Real.cos t - (topPhase i : ℂ).im * Real.sin t := by
  simp [phaseAngle, Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

private theorem phaseAngle_im (i : Fin 3) (t : ℝ) :
    (phaseAngle i t : ℂ).im =
      (topPhase i : ℂ).re * Real.sin t + (topPhase i : ℂ).im * Real.cos t := by
  simp [phaseAngle, Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- The derivatives in the actual oriented source phase, measured in
the genuine output normal coordinate. -/
@[expose] def topNormalDerivative : Fin 3 → ℝ := ![-1 / 2, 7 / 4, 7 / 4]

theorem topNormalDerivative_ne_zero (i : Fin 3) : topNormalDerivative i ≠ 0 := by
  fin_cases i <;> norm_num [topNormalDerivative]

theorem topNormal_hasDerivAt (i : Fin 3) :
    HasDerivAt (fun t : ℝ ↦ affineChart (2 : Fin 4)
      (projectiveTrineHomeomorph.symm (topBoundary i (topPhase i * Circle.exp t))) (2 : Fin 3))
      (topNormalDerivative i) 0 := by
  let x := (topPhase i : ℂ).re
  let y := (topPhase i : ℂ).im
  have hx : HasDerivAt (fun t : ℝ ↦ (phaseAngle i t : ℂ).re) (-y) 0 := by
    have h := ((Real.hasDerivAt_cos 0).const_mul x).sub ((Real.hasDerivAt_sin 0).const_mul y)
    convert h using 1
    · funext t
      exact phaseAngle_re i t
    · simp
  have hy : HasDerivAt (fun t : ℝ ↦ (phaseAngle i t : ℂ).im) x 0 := by
    have h := ((Real.hasDerivAt_sin 0).const_mul x).add ((Real.hasDerivAt_cos 0).const_mul y)
    convert h using 1
    · funext t
      exact phaseAngle_im i t
    · simp
  have hDen := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hx
  have hNum := (hDen.const_mul (coeffA i)).add (hy.const_mul (coeffB i))
  have hnz : 1 - (phaseAngle i 0 : ℂ).re ≠ 0 := by
    fin_cases i <;> norm_num [phaseAngle_re, topPhase, phaseValue]
  have h := hNum.div hDen hnz
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  convert h using 1
  · funext t
    exact topNormal_formula i (phaseAngle i t)
  · fin_cases i <;> norm_num [topNormalDerivative, x, y, phaseAngle_re, phaseAngle_im,
      coeffA, coeffB, topPhase, phaseValue] <;> nlinarith

end JainFirst.PaperFaithful.Pearl2.TopUnary
