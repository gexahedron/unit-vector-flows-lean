module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRotation
public import TauCeti.Geometry.Manifold.Flow.Eulerian
import Mathlib.Geometry.Manifold.Algebra.Monoid
import all Mathlib.Dynamics.Flow
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! A smooth transport of the shared complete Morse flow at the marked ends. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "Φ" => trineAdaptiveField_adapted.flow

@[expose] def topCommonTimeCut (t : ℝ) : ℝ := Real.smoothTransition (1 - 4 * t ^ 2)

private theorem topCommonTimeCut_smooth : ContDiff ℝ ∞ topCommonTimeCut :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

private theorem topCommonTimeCut_at_zero : topCommonTimeCut 0 = 1 := by
  apply Real.smoothTransition.one_of_one_le
  norm_num

private theorem topCommonTimeCut_far_left {t : ℝ} (ht : t ≤ -(1 / 2)) : topCommonTimeCut t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hn := mul_nonneg (show 0 ≤ -t - 1 / 2 by linarith only [ht])
    (show 0 ≤ -t + 1 / 2 by linarith only [ht])
  nlinarith only [hn]

private theorem topCommonTimeCut_far_right {t : ℝ} (ht : 1 / 2 ≤ t) : topCommonTimeCut t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hn := mul_nonneg (show 0 ≤ t - 1 / 2 by linarith only [ht])
    (show 0 ≤ t + 1 / 2 by linarith only [ht])
  nlinarith only [hn]

/-- The old complete time map followed by the prescribed physical rotation
near the attachment. At large time this is the identical old trajectory. -/
def topCommonRayFamily (a t : ℝ) : TrineLevel ≃ TrineLevel :=
  ((trineAdaptiveField_adapted.flow.toHomeomorph t).toEquiv).trans
    (topCommonTrineEquiv (a * topCommonTimeCut t))

theorem topCommonRayFamily_at_zero (a : ℝ) : topCommonRayFamily a 0 = topCommonTrineEquiv a := by
  apply Equiv.ext
  intro q
  change topCommonTrineEquiv (a * topCommonTimeCut 0) (Φ 0 q) = _
  rw [topCommonTimeCut_at_zero, mul_one, Flow.map_zero_apply]

private theorem family_forward_smooth (a : ℝ) :
    ContMDiff 𝕋 𝕀 ∞ (fun p : ℝ × TrineLevel ↦ topCommonRayFamily a p.1 p.2) := by
  have hcut : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × TrineLevel ↦ a * topCommonTimeCut p.1) :=
    (contDiff_const.mul topCommonTimeCut_smooth).contMDiff.comp contMDiff_fst
  exact topCommonTrineEquiv_smooth.comp (hcut.prodMk trineAdaptiveField_adapted.contMDiff_flow_uncurry)

private theorem family_inverse_smooth (a : ℝ) :
    ContMDiff 𝕋 𝕀 ∞ (fun p : ℝ × TrineLevel ↦ (topCommonRayFamily a p.1).symm p.2) := by
  have hcut : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × TrineLevel ↦ a * topCommonTimeCut p.1) :=
    (contDiff_const.mul topCommonTimeCut_smooth).contMDiff.comp contMDiff_fst
  have hi := topCommonTrineEquiv_inverse_smooth.comp (hcut.prodMk contMDiff_snd)
  exact trineAdaptiveField_adapted.contMDiff_flow_uncurry.comp (contMDiff_fst.neg.prodMk hi)

private theorem family_curve_differentiable (a : ℝ) (q : TrineLevel) :
    MDifferentiable 𝓘(ℝ, ℝ) 𝕀 (fun t ↦ topCommonRayFamily a t q) :=
  ((family_forward_smooth a).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable (by simp)

def topCommonRayField (a : ℝ) : ℝ → (q : TrineLevel) → TangentSpace 𝕀 q :=
  eulerianField 𝕀 (topCommonRayFamily a)

theorem topCommonRayField_smooth (a : ℝ) :
    ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun p : ℝ × TrineLevel ↦
      (⟨p.2, topCommonRayField a p.1 p.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
  contMDiff_eulerianField (by simp) (family_forward_smooth a) (family_inverse_smooth a)

theorem topCommonRayField_complete (a : ℝ) : IsCompleteVectorField (timeDependentSuspensionField
    (topCommonRayField a)) :=
  isCompleteVectorField_timeDependentSuspensionField_eulerianField (family_curve_differentiable a)

theorem topCommonRayFlow (a t : ℝ) (q : TrineLevel) :
    timeDependentFlowOf (topCommonRayField a) 0 t (topCommonTrineEquiv a q) =
      topCommonTrineEquiv (a * topCommonTimeCut t) (Φ t q) := by
  have h := timeDependentFlowOf_eulerianField (family_curve_differentiable a)
    ((topCommonRayField_smooth a).of_le (by simp)) 0 t (topCommonTrineEquiv a q)
  rw [topCommonRayFamily_at_zero, Equiv.symm_apply_apply] at h
  exact h

theorem topCommonRayCurve_solves (a t : ℝ) (q : TrineLevel) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝕀
      (fun u ↦ topCommonTrineEquiv (a * topCommonTimeCut u) (Φ u q)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (topCommonRayField a t (topCommonTrineEquiv (a * topCommonTimeCut t) (Φ t q)))) :=
  hasMFDerivAt_eulerianField (family_curve_differentiable a q t)

theorem topCommonRayCurve_left (a : ℝ) {t : ℝ} (ht : t ≤ -1) (q : TrineLevel) :
    topCommonTrineEquiv (a * topCommonTimeCut t) (Φ t q) = Φ t q := by
  rw [topCommonTimeCut_far_left (by linarith only [ht]), mul_zero,
    topCommonTrineEquiv_left le_rfl, Equiv.refl_apply]

theorem topCommonRayCurve_right (a : ℝ) {t : ℝ} (ht : 1 ≤ t) (q : TrineLevel) :
    topCommonTrineEquiv (a * topCommonTimeCut t) (Φ t q) = Φ t q := by
  rw [topCommonTimeCut_far_right (by linarith only [ht]), mul_zero,
    topCommonTrineEquiv_left le_rfl, Equiv.refl_apply]

private theorem field_eq_base_of_trivial_rotation {a t : ℝ}
    (h : ∀ᶠ u in 𝓝 t, topCommonTrineEquiv (a * topCommonTimeCut u) = Equiv.refl TrineLevel)
    (q : TrineLevel) : topCommonRayField a t q = trineAdaptiveField q := by
  obtain ⟨x, rfl⟩ := (topCommonRayFamily a t).surjective q
  have he : (fun u ↦ topCommonRayFamily a u x) =ᶠ[𝓝 t] fun u ↦ Φ u x := by
    filter_upwards [h] with u hu
    change topCommonTrineEquiv (a * topCommonTimeCut u) (Φ u x) = _
    rw [hu, Equiv.refl_apply]
  rw [topCommonRayField, eulerianField_apply_apply, Manifold.curveVelocity_apply,
    he.mfderiv_eq, (trineAdaptiveField_adapted.isMIntegralCurve_flow x t).mfderiv]
  change (1 : ℝ) • trineAdaptiveField (Φ t x) = trineAdaptiveField (topCommonRayFamily a t x)
  rw [he.eq_of_nhds, one_smul]

theorem topCommonRayField_left (a : ℝ) {t : ℝ} (ht : t ≤ -1) (q : TrineLevel) :
    topCommonRayField a t q = trineAdaptiveField q := by
  apply field_eq_base_of_trivial_rotation _ q
  filter_upwards [gt_mem_nhds (show t < -(1 / 2) by linarith only [ht])] with u hu
  rw [topCommonTimeCut_far_left hu.le, mul_zero, topCommonTrineEquiv_left le_rfl]

theorem topCommonRayField_right (a : ℝ) {t : ℝ} (ht : 1 ≤ t) (q : TrineLevel) :
    topCommonRayField a t q = trineAdaptiveField q := by
  apply field_eq_base_of_trivial_rotation _ q
  filter_upwards [lt_mem_nhds (show 1 / 2 < t by linarith only [ht])] with u hu
  rw [topCommonTimeCut_far_right hu.le, mul_zero, topCommonTrineEquiv_left le_rfl]

theorem topCommonRayField_no_rotation (t : ℝ) (q : TrineLevel) :
    topCommonRayField 0 t q = trineAdaptiveField q := by
  apply field_eq_base_of_trivial_rotation _ q
  exact Eventually.of_forall (fun u ↦ by rw [zero_mul, topCommonTrineEquiv_left le_rfl])

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
