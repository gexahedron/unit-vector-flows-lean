module

public import JainFirst.PaperFaithful.Pearl2.MiddleUnaryQuaternion
import all JainFirst.PaperFaithful.Pearl2.MiddleUnaryQuaternion
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceFrames
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse

/-!
# Exact homogeneous coordinates of the physical source phases

Stereographic coordinates on the boundary circle retain the actual
ordered mark. The missing phase is the coincident-mark degeneration.
-/

public noncomputable section

open Complex Function Matrix Metric Projectivization Set TauCeti
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.MiddleUnary

open Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private def phaseValue (r : ℝ) : ℂ :=
  ⟨(r ^ 2 - 1) / (r ^ 2 + 1), (2 * r) / (r ^ 2 + 1)⟩

private theorem phaseDen_pos (r : ℝ) : 0 < r ^ 2 + 1 := by positivity

private theorem phaseValue_norm (r : ℝ) : ‖phaseValue r‖ = 1 := by
  have h : Complex.normSq (phaseValue r) = 1 := by
    rw [Complex.normSq_apply]
    dsimp only [phaseValue]
    field_simp [(phaseDen_pos r).ne']
    ring
  rw [Complex.norm_def, h, Real.sqrt_one]

/-- The physical second mark in a finite stereographic source coordinate. -/
def sourcePhase (r : ℝ) : Circle :=
  ⟨phaseValue r, mem_sphere_zero_iff_norm.2 (phaseValue_norm r)⟩

theorem sourcePhase_ne_one (r : ℝ) : sourcePhase r ≠ 1 := by
  intro h
  have hRe := congrArg (fun w : Circle ↦ (w : ℂ).re) h
  change (r ^ 2 - 1) / (r ^ 2 + 1) = 1 at hRe
  have he := (div_eq_iff (phaseDen_pos r).ne').1 hRe
  linarith only [he]

/-- Every distinct marked phase has a finite stereographic coordinate. -/
theorem sourcePhase_exhaustive (w : Circle) (hw : w ≠ 1) : ∃ r : ℝ, sourcePhase r = w := by
  let x := (w : ℂ).re
  let y := (w : ℂ).im
  have hn : x ^ 2 + y ^ 2 = 1 := TopUnary.circle_square_coordinates w
  have hd : 1 - x ≠ 0 := by
    intro h
    have hx : x = 1 := by linarith only [h]
    have hy : y = 0 := sq_eq_zero_iff.1 (by nlinarith only [hn, hx])
    apply hw
    apply Circle.ext
    exact Complex.ext hx hy
  let r := y / (1 - x)
  have hr : r * (1 - x) = y := div_mul_cancel₀ y hd
  have hh : (r ^ 2 * (1 - x) - (1 + x)) * (1 - x) = 0 := by
    nlinarith only [congrArg (fun t : ℝ ↦ t ^ 2) hr, hn]
  have he : r ^ 2 * (1 - x) = 1 + x :=
    sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hd)
  refine ⟨r, Circle.ext (Complex.ext ?_ ?_)⟩
  · change (r ^ 2 - 1) / (r ^ 2 + 1) = x
    apply (div_eq_iff (phaseDen_pos r).ne').2
    nlinarith only [he]
  · change (2 * r) / (r ^ 2 + 1) = y
    apply (div_eq_iff (phaseDen_pos r).ne').2
    have hD : (r ^ 2 + 1) * (1 - x) = 2 := by nlinarith only [he]
    calc
      2 * r = r * ((r ^ 2 + 1) * (1 - x)) := by rw [hD]; ring
      _ = (r * (1 - x)) * (r ^ 2 + 1) := by ring
      _ = y * (r ^ 2 + 1) := by rw [hr]

abbrev axisA (i : Fin 3) : ℝ := axialAxis i 2
abbrev axisB (i : Fin 3) : ℝ := axialAxis i 3

theorem axis_unit (i : Fin 3) : axisA i ^ 2 + axisB i ^ 2 = 1 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> norm_num [axisA, axisB, axialAxis] <;> nlinarith only [hs]

theorem axisB_ne_zero (i : Fin 3) : axisB i ≠ 0 := by
  fin_cases i <;> norm_num [axisB, axialAxis]

theorem axisA_ne_axisB (i : Fin 3) : axisA i ≠ axisB i := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 3
  fin_cases i
  · norm_num [axisA, axisB, axialAxis]
  · intro h
    norm_num [axisA, axisB, axialAxis] at h
    nlinarith only [hs, hp, h]
  · intro h
    norm_num [axisA, axisB, axialAxis] at h

theorem axisA_add_axisB_ne_zero (i : Fin 3) : axisA i + axisB i ≠ 0 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 3
  fin_cases i
  · norm_num [axisA, axisB, axialAxis]
  · intro h
    norm_num [axisA, axisB, axialAxis] at h
    nlinarith only [hs, hp, h]
  · intro h
    norm_num [axisA, axisB, axialAxis] at h
    nlinarith only [hs, hp, h]

@[expose] def phaseVector (i : Fin 3) (r : ℝ) : Fin 4 → ℝ := ![r, 0, axisA i, axisB i]

theorem phaseVector_ne_zero (i : Fin 3) (r : ℝ) : phaseVector i r ≠ 0 := by
  intro h
  exact axisB_ne_zero i (congrFun h 3)

private theorem phaseVector_dot (i : Fin 3) (r : ℝ) :
    phaseVector i r ⬝ᵥ phaseVector i r = r ^ 2 + 1 := by
  simp [phaseVector, dotProduct, Fin.sum_univ_four]
  nlinarith only [axis_unit i]

/-- This homogeneous quaternion is the actual physically normalized
diagonal boundary at the prescribed source phase. -/
theorem axial_sourcePhase_projective (i : Fin 3) (r : ℝ) :
    projectiveTrineHomeomorph.symm (axialBoundary i (sourcePhase r)) =
      Projectivization.mk ℝ (phaseVector i r) (phaseVector_ne_zero i r) := by
  apply projectiveRotationHomeomorph.injective
  apply Subtype.ext
  simp only [projectiveRotation_trineInverse, actualFrame, axialBoundary_frame,
    referenceBoundary_frame, homogeneousFrame, phaseVector_dot]
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [sourcePhase, phaseValue, Matrix.mul_apply, Fin.sum_univ_three,
      frameNumerator, phaseVector, axisA, axisB, axialAxis, smul_eq_mul,
      Matrix.smul_apply] <;> field_simp [(phaseDen_pos r).ne'] <;>
    ring_nf <;> norm_num [hs] <;> ring

end JainFirst.PaperFaithful.Pearl2.MiddleUnary
