module

public import JainFirst.NativeInterface.PolygonPhysicalFirstJet

/-! Convert the pointwise physical residual on a moving polygon to the
ordinary complex-coordinate Cauchy–Riemann form. -/

public noncomputable section

open Complex Function Set
open scoped ContDiff

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Left multiplication turning the ordinary physical CR operator into
the residual in any nonzero complex source direction. -/
def polygonPhysicalCRFactor (a : ℂ) (J : V →L[ℝ] V) : V →L[ℝ] V :=
  (Complex.I * a).re • ContinuousLinearMap.id ℝ V - (Complex.I * a).im • J

theorem contDiff_polygonPhysicalCRFactor :
    ContDiff ℝ ∞ (fun q : ℂ × (V →L[ℝ] V) ↦ polygonPhysicalCRFactor q.1 q.2) := by
  have hc : ContDiff ℝ ∞ (fun q : ℂ × (V →L[ℝ] V) ↦ Complex.I * q.1) :=
    contDiff_const.mul contDiff_fst
  exact ((Complex.reCLM.contDiff.comp hc).smul contDiff_const).sub
    ((Complex.imCLM.contDiff.comp hc).smul contDiff_snd)

theorem polygonPhysicalCRFactor_isInvertible [FiniteDimensional ℝ V]
    {a : ℂ} (ha : a ≠ 0) {J : V →L[ℝ] V} (hJ : J * J = -1) :
    (polygonPhysicalCRFactor a J).IsInvertible := by
  have hJ' (v : V) : J (J v) = -v := by
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using DFunLike.congr_fun hJ v
  have hi : Function.Injective (polygonPhysicalCRFactor a J).toLinearMap :=
    Floer.crDirectionChange_injective J.toLinearMap hJ' (mul_ne_zero Complex.I_ne_zero ha)
  let L := LinearEquiv.ofBijective (polygonPhysicalCRFactor a J).toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨L.toContinuousLinearEquiv, rfl⟩

theorem polygonPhysicalCRFactor_apply (a : ℂ) (J : V →L[ℝ] V) (hJ : J * J = -1)
    (D : ℂ →L[ℝ] V) :
    polygonPhysicalCRFactor a J (D 1 + J (D Complex.I)) = D (Complex.I * a) - J (D a) := by
  have hJ' (v : V) : J (J v) = -v := by
    simpa only [mul_apply_eq_comp, neg_apply, one_apply_eq_self] using DFunLike.congr_fun hJ v
  have hD (z : ℂ) : D z = z.re • D 1 + z.im • D Complex.I := by
    have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by
      apply Complex.ext <;> simp [Complex.real_smul]
    rw [← map_smul, ← map_smul, ← map_add, hz]
  rw [hD (Complex.I * a), hD a]
  simp only [polygonPhysicalCRFactor, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add,
    map_add, map_smul, hJ']
  module

end JainFirst.NativeInterface
