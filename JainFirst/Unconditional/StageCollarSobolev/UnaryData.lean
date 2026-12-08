module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryFrame
public import JainFirst.Unconditional.StageCollarSobolev.UnaryMeasure
public import JainFirst.Unconditional.StageCollarSobolev.UnaryWeight
public import JainFirst.NativeInterface.Sobolev
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! The exact original source frame, inverse-Jacobian density and
normalized weight supply the analytic data on the native unary domain. -/

@[expose] public noncomputable section

open Complex Function Set MeasureTheory
open scoped ContDiff ENNReal

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

theorem unarySourceFrame_inverse_pair (d : PolygonDomain 1) {z : ℂ}
    (hz : z ∈ d.surface) :
    let A := originalUnarySourceFrame d z
    let B := fderiv ℝ (unaryStripCoordinate d) z
    B.comp A = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
      A.comp B = ContinuousLinearMap.id ℝ ℂ := by
  dsimp only
  have hh : LeftInverse (fderiv ℝ (unaryStripCoordinate d) z)
      (originalUnarySourceFrame d z) := by
    obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn d).surjOn hz
    rw [originalUnarySourceFrame_pullback d hp]
    exact unaryFullChart_differential_leftInverse d hp
  have hh' := hh.rightInverse_of_surjective (originalUnarySourceFrame_bijective d hz).2
  exact ⟨ContinuousLinearMap.ext hh, ContinuousLinearMap.ext hh'⟩

theorem originalUnarySourceFrame_smooth (d : PolygonDomain 1) :
    ContDiffOn ℝ ∞ (originalUnarySourceFrame d) d.surface := by
  let B (z : ℂ) := fderiv ℝ (unaryStripCoordinate d) z
  have hB (z : ℂ) (hz : z ∈ d.surface) : ContDiffAt ℝ ∞ B z :=
    (unaryStripCoordinate_contDiffAt d hz).fderiv_right (by simp)
  have heq (z : ℂ) (hz : z ∈ d.surface) : (B z).inverse = originalUnarySourceFrame d z := by
    obtain ⟨h₁,h₂⟩ := unarySourceFrame_inverse_pair d hz
    exact ContinuousLinearMap.inverse_eq h₁ h₂
  refine ContDiffOn.congr (f := fun z ↦ (B z).inverse) ?_ (fun z hz ↦ (heq z hz).symm)
  intro z hz
  obtain ⟨h₁,h₂⟩ := unarySourceFrame_inverse_pair d hz
  exact ((hB z hz).clm_inverse (ContinuousLinearMap.IsInvertible.of_inverse h₁ h₂)).contDiffWithinAt

theorem unaryComplexInverse_derivative (d : PolygonDomain 1) {z : ℂ}
    (hz : z ∈ d.surface) :
    fderiv ℝ (originalUnaryComplexCoordinate d) z =
      Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
        (fderiv ℝ (unaryStripCoordinate d) z) := by
  exact (Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp z
    (((unaryStripCoordinate_contDiffAt d hz).differentiableAt (by simp)).hasFDerivAt)).fderiv

theorem originalUnaryComplexJacobian_ne_zero (d : PolygonDomain 1) {z : ℂ}
    (hz : z ∈ d.surface) : (fderiv ℝ (originalUnaryComplexCoordinate d) z).det ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := unarySourceFrame_inverse_pair d hz
  rw [unaryComplexInverse_derivative d hz]
  obtain ⟨A,hA⟩ := (ContinuousLinearMap.isInvertible_equiv (f := Complex.equivRealProdCLM.symm)).comp
      (ContinuousLinearMap.IsInvertible.of_inverse h₁ h₂)
  rw [← hA]
  change LinearMap.det (A.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ≠ 0
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

private theorem realComplexDet_smooth :
    ContDiff ℝ ∞ (fun L : ℂ →L[ℝ] ℂ ↦ L.det) := by
  let b := Complex.basisOneI
  have heq (L : ℂ →L[ℝ] ℂ) :
      L.det = b.repr (L (b 0)) 0 * b.repr (L (b 1)) 1 -
        b.repr (L (b 1)) 0 * b.repr (L (b 0)) 1 := by
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  simp only [heq]
  have h (i j : Fin 2) :
      ContDiff ℝ ∞ (fun L : ℂ →L[ℝ] ℂ ↦ b.repr (L (b j)) i) := by
    let l := (LinearMap.toContinuousLinearMap (b.coord i))
    exact l.contDiff.comp (ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

/-- Genuine smooth positive source data on the complete native unary domain. -/
def originalUnarySobolevData (d : PolygonDomain 1) (δ : ℝ) : NativeInterface.SobolevData where
  first z := originalUnarySourceFrame d z (1, 0)
  second z := originalUnarySourceFrame d z (0, 1)
  density := originalUnaryAreaDensity d
  weight := unaryCollarWeight d δ

theorem originalUnarySobolevData_valid (d : PolygonDomain 1) (δ : ℝ) :
    (originalUnarySobolevData d δ).Valid d := by
  have hFrame (v : ℝ × ℝ) : ContDiffOn ℝ ∞
      (fun z ↦ originalUnarySourceFrame d z v) d.surface :=
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn (originalUnarySourceFrame_smooth d)
  refine ⟨hFrame _, hFrame _, unaryCollarWeight_smooth d δ, ?_, ?_, ?_⟩
  · intro z hz
    have hc : ContDiffAt ℝ ∞ (originalUnaryComplexCoordinate d) z :=
      Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z (unaryStripCoordinate_contDiffAt d hz)
    have hdet := realComplexDet_smooth.contDiffAt.comp z
      (hc.fderiv_right (m := ∞) (by simp))
    simpa only [originalUnarySobolevData, originalUnaryAreaDensity, Function.comp_apply,
      ENNReal.toReal_ofReal (abs_nonneg _)] using
      (hdet.abs (originalUnaryComplexJacobian_ne_zero d hz)).contDiffWithinAt
  · exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      (ContinuousLinearMap.continuous_det.measurable.comp
        (measurable_fderiv ℝ (originalUnaryComplexCoordinate d))))
  · intro z hz
    refine ⟨unaryCollarWeight_pos d δ z, ENNReal.ofReal_pos.mpr
      (abs_pos.mpr (originalUnaryComplexJacobian_ne_zero d hz)), ENNReal.ofReal_lt_top, ?_⟩
    convert originalUnarySourceFrame_bijective d hz using 1
    ext v
    change v.1 • originalUnarySourceFrame d z (1, 0) +
      v.2 • originalUnarySourceFrame d z (0, 1) = originalUnarySourceFrame d z v
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.originalUnarySobolevData_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.originalUnarySobolevData_valid
