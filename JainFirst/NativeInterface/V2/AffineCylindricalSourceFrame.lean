module

public import JainFirst.NativeInterface.V2.AffineEndDifferential
public import JainFirst.NativeInterface.V2.AffineCollarCutoffs
import all JainFirst.NativeInterface.V2.AffineEndDifferential
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.Floer.UnaryStripPerturbations

/-! A nonvanishing source frame agreeing with each entire cylinder.
The upper half-plane displacements interpolate against the positive
imaginary vector on the core. -/

open Complex Function Set TauCeti
open scoped BigOperators ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- Smoothness of the finite Cayley coordinate at each point of a marked surface. -/
theorem outputHalfPlaneCoordinate_contDiffAt (d : Domain n) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (outputHalfPlaneCoordinate d) z :=
  contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℂ ↦ d) (z := id) contDiffAt_const contDiffAt_id hz

private theorem cylindricalFactor_contDiffAt (d : Domain n) {w : ℂ} (hw : 0 ≤ w.im) :
    ContDiffAt ℝ ∞ (cylindricalFactor d) w := by
  have hDen : ContDiff ℝ ∞ (fun x : ℂ ↦ (x + I)^2) := (contDiff_id.add contDiff_const).pow 2
  have hDen_ne : (w + I)^2 ≠ 0 := pow_ne_zero 2 (add_I_ne_zero_of_im_nonneg hw)
  have hFrac : ContDiffAt ℝ ∞ (fun x : ℂ ↦ (2 * I) / (x + I)^2) w :=
    UnaryStrip.contDiffAt_complex_div contDiffAt_const hDen.contDiffAt hDen_ne
  exact (contDiffAt_const.mul hFrac).mul contDiffAt_const

namespace AffineEndRadii

variable {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- Interpolate the exceptional end displacements against the fixed core vector. -/
def interpolatedDisplacement (w : ℂ) : ℂ :=
  I + ∑ i : Fin (n+1), (R.collarCutoff i w : ℂ) * (w - (R.center i : ℂ) - I)

private theorem interpolatedDisplacement_single (i : Fin (n+1)) {w : ℂ}
    (hi : R.collarCutoff i w ≠ 0) :
    R.interpolatedDisplacement w = I + (R.collarCutoff i w : ℂ) * (w - (R.center i : ℂ) - I) := by
  unfold interpolatedDisplacement
  congr 1
  apply Finset.sum_eq_single i
  · intro j _ hji
    rw [R.collarCutoff_other_zero hji.symm hi,ofReal_zero,zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

private theorem interpolatedDisplacement_one (i : Fin (n+1)) {w : ℂ}
    (hi : R.collarCutoff i w = 1) :
    R.interpolatedDisplacement w = w - (R.center i : ℂ) := by
  rw [R.interpolatedDisplacement_single i (by rw [hi]; exact one_ne_zero),hi,ofReal_one,one_mul]
  ring

private theorem interpolatedDisplacement_ne_zero {z : ℂ} (hz : z ∈ d.surface) :
    R.interpolatedDisplacement (outputHalfPlaneCoordinate d z) ≠ 0 := by
  classical
  let w := outputHalfPlaneCoordinate d z
  by_cases hZero : ∀ i, R.collarCutoff i w = 0
  · change R.interpolatedDisplacement w ≠ 0
    simp only [interpolatedDisplacement,hZero,ofReal_zero,zero_mul,Finset.sum_const_zero,add_zero]
    exact I_ne_zero
  · push Not at hZero
    obtain ⟨i,hi⟩ := hZero
    by_cases h : R.collarCutoff i w = 1
    · rw [R.interpolatedDisplacement_one i h]
      exact R.endDisplacement_ne_zero i hz
    · have hLT := lt_of_le_of_ne (R.collarCutoff_le_one i w) h
      have hP := mul_nonneg (R.collarCutoff_nonneg i w) (outputHalfPlaneCoordinate_im_nonneg d hz)
      have hIm : 0 < (R.interpolatedDisplacement w).im := by
        rw [R.interpolatedDisplacement_single i hi,add_im,mul_im]
        simp only [I_im,ofReal_re,ofReal_im,sub_im,zero_mul,add_zero,sub_zero]
        change 0 ≤ R.collarCutoff i w * w.im at hP
        nlinarith only [hLT,hP]
      exact fun he ↦ by
        change R.interpolatedDisplacement w = 0 at he
        rw [he,zero_im] at hIm
        exact (lt_irrefl 0 hIm)

private theorem interpolatedDisplacement_contDiff : ContDiff ℝ ∞ R.interpolatedDisplacement := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro i _
  exact (Complex.ofRealCLM.contDiff.comp (R.collarCutoff_contDiff i)).mul
    ((contDiff_id.sub contDiff_const).sub contDiff_const)

/-- The length vector of the extended frame, in the original disc. -/
def firstSourceVector (z : ℂ) : ℂ :=
  let w := outputHalfPlaneCoordinate d z
  cylindricalFactor d w * R.interpolatedDisplacement w

theorem firstSourceVector_ne_zero {z : ℂ} (hz : z ∈ d.surface) :
    R.firstSourceVector z ≠ 0 :=
  mul_ne_zero (cylindricalFactor_ne_zero d (outputHalfPlaneCoordinate_im_nonneg d hz))
    (R.interpolatedDisplacement_ne_zero hz)

theorem firstSourceVector_contDiffAt {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ R.firstSourceVector z := by
  have hW := outputHalfPlaneCoordinate_contDiffAt d hz
  exact ((cylindricalFactor_contDiffAt d (outputHalfPlaneCoordinate_im_nonneg d hz)).comp z hW).mul
    (R.interpolatedDisplacement_contDiff.contDiffAt.comp z hW)

theorem firstSourceVector_bijective {z : ℂ} (hz : z ∈ d.surface) :
    Bijective (fun v : ℝ × ℝ ↦ v.1 • R.firstSourceVector z + v.2 • (I * R.firstSourceVector z)) := by
  let a := R.firstSourceVector z
  have hEq : (fun v : ℝ × ℝ ↦ v.1 • a + v.2 • (I * a)) =
      (fun w : ℂ ↦ w * a) ∘ equivRealProdCLM.symm := by
    funext v
    rw [Function.comp_apply,equivRealProdCLM_symm_apply,Complex.real_smul,Complex.real_smul]
    ring
  change Bijective (fun v : ℝ × ℝ ↦ v.1 • a + v.2 • (I * a))
  rw [hEq]
  exact ((Equiv.mulRight₀ a (R.firstSourceVector_ne_zero hz)).bijective.comp equivRealProdCLM.symm.bijective)

theorem firstSourceVector_on_chart (i : Fin (n+1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    R.firstSourceVector ((R.chart i).toFun p) = R.cylindricalEndVector i ((R.chart i).toFun p) := by
  let w := outputHalfPlaneCoordinate d ((R.chart i).toFun p)
  change cylindricalFactor d w * R.interpolatedDisplacement w = cylindricalFactor d w * (w - (R.center i : ℂ))
  rw [R.interpolatedDisplacement_one i (R.collarCutoff_on_chart i hp)]

end AffineEndRadii
end JainFirst.NativeInterface.V2.MarkedAffineSplice
