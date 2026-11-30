module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentLength
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentClock
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentLength
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-! The actual output half-ray from the minimum generator to the top collision mark. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryCarrier MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "Γ" => topAttachmentCurveAtLength (-1)

/-- On the physical nullary output ray the time runs from the asymptotic
minimum to the marked disc. The middle transfer therefore has the opposite
time orientation. Both exterior collars use the original adapted field. -/
def topCollisionNullaryField (t : ℝ) (p : TrineLevel) : TangentSpace 𝕀 p :=
  topAttachmentFieldAtLength (-1) t p

theorem topCollisionNullaryField_smooth :
    ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun a : ℝ × TrineLevel ↦
      (⟨a.2, topCollisionNullaryField a.1 a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
  topAttachmentFieldAtLength_fixedLength_smooth (-1)

theorem topCollisionNullaryField_complete :
    IsCompleteVectorField (timeDependentSuspensionField topCollisionNullaryField) :=
  topAttachmentFieldAtLength_complete (-1)

theorem topCollisionNullaryField_left {t : ℝ} (ht : t ≤ -1) (p : TrineLevel) :
    topCollisionNullaryField t p = trineAdaptiveField p := by
  have hv : 1 ≤ t / (-1 : ℝ) := by simpa only [div_neg, div_one, neg_neg] using neg_le_neg ht
  have hw : window (t / (-1 : ℝ)) = 0 := by
    rw [window, Real.smoothTransition.zero_of_nonpos
      (show 3 * (1 - t / (-1 : ℝ)) ≤ 0 by linarith only [hv]), mul_zero]
  rw [topCollisionNullaryField, topAttachmentFieldAtLength, hw, dclock_right (by linarith only [hv]),
    zero_div, sub_zero, one_smul, zero_smul, add_zero]

theorem topCollisionNullaryField_right {t : ℝ} (ht : 0 ≤ t) (p : TrineLevel) :
    topCollisionNullaryField t p = trineAdaptiveField p := by
  have hv : t / (-1 : ℝ) ≤ 0 := by simpa only [div_neg, div_one] using neg_nonpos.2 ht
  have hw : window (t / (-1 : ℝ)) = 0 := by
    rw [window, Real.smoothTransition.zero_of_nonpos (by linarith only [hv]), zero_mul]
  rw [topCollisionNullaryField, topAttachmentFieldAtLength, hw, dclock_left (by linarith only [hv]),
    zero_div, sub_zero, one_smul, zero_smul, add_zero]

private theorem reverseCurve_left {t : ℝ} (ht : t ≤ -1) : Γ t = p₀ := by
  have hv : 1 ≤ t / (-1 : ℝ) := by simpa only [div_neg, div_one, neg_neg] using neg_le_neg ht
  change topAttachmentCurve (t / (-1)) = p₀
  exact topAttachmentCurve_right _ (by linarith only [hv])

private theorem reverseCurve_zero : Γ 0 = p₃ := by
  rw [topAttachmentCurveAtLength, zero_div, topAttachmentCurve_left 0 (by norm_num)]

theorem topCollisionNullaryFlow_end : timeDependentFlowOf topCollisionNullaryField (-1) 0 p₀ = p₃ := by
  have h := timeDependentFlowOf_eq_of_hasMFDerivAt (topCollisionNullaryField_smooth.of_le (by simp))
    (γ := Γ) (s := (-1 : ℝ)) (t := 0) (a := -2) (b := 1)
    (fun u _ ↦ topAttachmentCurveAtLength_solves (-1) u) (by norm_num) (by norm_num)
  rwa [reverseCurve_left le_rfl, reverseCurve_zero] at h

theorem zero_mem_output_ray : (0 : ℝ) ∈ Iic (0 : ℝ) := mem_Iic.2 le_rfl

/-- An actual solution on the physical ray. The only stored map has the
half-line as domain. The canonical extension is used in the derivative API. -/
structure TopCollisionNullaryRay where
  curve : Iic (0 : ℝ) → TrineLevel
  solves (t : ℝ) (_ht : t ∈ Iic (0 : ℝ)) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 (extendCurve zero_mem_output_ray curve) (Iic 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (topCollisionNullaryField t (extendCurve zero_mem_output_ray curve t)))
  endLimit : Tendsto (extendCurve zero_mem_output_ray curve) atBot (𝓝 p₀)

/-- The literal nonautonomous output solution retaining the original past collar. -/
def topCollisionNullaryRay : TopCollisionNullaryRay where
  curve t := Γ t.val
  solves t ht := by
    have he : extendCurve zero_mem_output_ray (fun r : Iic (0 : ℝ) ↦ Γ r.val) t = Γ t :=
      extendCurve_apply zero_mem_output_ray _ ht
    apply ((topAttachmentCurveAtLength_solves (-1) t).hasMFDerivWithinAt.congr_mono
      (fun _ hu ↦ extendCurve_apply _ _ hu) he (subset_rfl : Iic (0 : ℝ) ⊆ Iic 0)).congr_mfderiv
    rw [he]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  endLimit := tendsto_const_nhds.congr' (by
    filter_upwards [Iic_mem_atBot (-1 : ℝ)] with t ht
    have h0 : t ∈ Iic (0 : ℝ) := mem_Iic.2 ((show t ≤ (-1 : ℝ) from ht).trans (by norm_num))
    rw [extendCurve_apply _ _ h0]
    exact (reverseCurve_left ht).symm)

theorem topCollisionNullaryRay_mark : topCollisionNullaryRay.curve ⟨0, zero_mem_output_ray⟩ = p₃ :=
  reverseCurve_zero

theorem topCollisionNullaryRay_past (t : Iic (0 : ℝ)) (ht : t.val ≤ -1) :
    topCollisionNullaryRay.curve t = p₀ :=
  reverseCurve_left ht

private theorem everyRay_past_end (a : TopCollisionNullaryRay) :
    extendCurve zero_mem_output_ray a.curve (-1) = p₀ := by
  let γ := extendCurve zero_mem_output_ray a.curve
  let q := γ (-1)
  have htail : IsMIntegralCurveOn γ trineAdaptiveField (Iic (-1)) := by
    intro t ht
    have ht0 : t ∈ Iic (0 : ℝ) := mem_Iic.2 ((show t ≤ (-1 : ℝ) from ht).trans (by norm_num))
    have h := a.solves t ht0
    rw [topCollisionNullaryField_left ht] at h
    exact h.mono (Iic_subset_Iic.2 (by norm_num))
  have hflow : IsMIntegralCurveOn (fun t ↦ Φ (t + 1) q) trineAdaptiveField (Iic (-1)) :=
    (((trineAdaptiveField_adapted.isMIntegralCurve_flow q).isMIntegralCurveOn univ).comp_add 1).mono
      (subset_univ _)
  have hsame := htail.eqOn_of_isPreconnected hflow isPreconnected_Iic (mem_Iic.2 (le_refl (-1 : ℝ)))
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (trineAdaptiveField_adapted.contMDiff.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffAt)
    (show q = Φ ((-1 : ℝ) + 1) q by simp)
  have hlimit : Tendsto (fun t : ℝ ↦ Φ (t + 1) q) atBot (𝓝 p₀) :=
    a.endLimit.congr' (by
      filter_upwards [Iic_mem_atBot (-1 : ℝ)] with _ ht
      exact hsame ht)
  have hunshift : Tendsto (fun t : ℝ ↦ Φ t q) atBot (𝓝 p₀) := by
    have hs : Tendsto (fun t : ℝ ↦ t + -1) atBot atBot :=
      tendsto_atBot_add_const_right _ (-1 : ℝ) tendsto_id
    have he : ((fun t : ℝ ↦ Φ (t + 1) q) ∘ (fun t : ℝ ↦ t + -1)) = fun t ↦ Φ t q := by
      funext t
      simp [add_assoc]
    rw [← he]
    exact hlimit.comp hs
  have hu := (trineAdaptive_same_unstable 0 q).1 (Flow.mem_unstableSet.2 hunshift)
  rw [unstableSet_minimum, mem_singleton_iff] at hu
  exact hu

private theorem lift_solution {γ : ℝ → TrineLevel} {s : Set ℝ} {t : ℝ}
    (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 γ s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (topCollisionNullaryField t (γ t)))) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕋 (fun u ↦ (u, γ u)) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (timeDependentSuspensionField topCollisionNullaryField (t, γ t))) := by
  have ht : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u) s t (1 : ℝ →L[ℝ] ℝ) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).hasMFDerivWithinAt
  exact (ht.prodMk hγ).congr_mfderiv
    (ContinuousLinearMap.ext fun r ↦ Prod.ext (mul_one (M := ℝ) r).symm rfl)

/-- All actual rays with this output limit are the single displayed ray,
including their full physical maps up to and at the marked endpoint. -/
theorem topCollisionNullaryRay_unique (a : TopCollisionNullaryRay) :
    a.curve = topCollisionNullaryRay.curve := by
  let γ := extendCurve zero_mem_output_ray a.curve
  have ha : IsMIntegralCurveOn (fun t ↦ (t, γ t)) (timeDependentSuspensionField topCollisionNullaryField)
      (Iic 0) := fun t ht ↦ lift_solution (a.solves t ht)
  have hb : IsMIntegralCurveOn (fun t ↦ (t, Γ t)) (timeDependentSuspensionField topCollisionNullaryField)
      (Iic 0) := fun t _ ↦ lift_solution (topAttachmentCurveAtLength_solves (-1) t).hasMFDerivWithinAt
  have hsame := ha.eqOn_of_isPreconnected hb isPreconnected_Iic (show (-1 : ℝ) ∈ Iic 0 by norm_num)
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField (topCollisionNullaryField_smooth.of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt)
    (Prod.ext rfl ((everyRay_past_end a).trans (reverseCurve_left le_rfl).symm))
  funext t
  have h : γ t.val = Γ t.val := congrArg Prod.snd (hsame t.property)
  change a.curve t = Γ t.val
  simpa only [γ, extendCurve_apply _ _ t.property] using h

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
