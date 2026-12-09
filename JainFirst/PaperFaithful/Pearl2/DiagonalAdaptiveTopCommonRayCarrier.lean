module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayField
public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayField
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Exact transport and inverse on the entire physical half-ray solution spaces. -/

public noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "Φ" => trineAdaptiveField_adapted.flow

@[expose] def topCommonPhysicalRay (a : ℝ) (p : TrineLevel) (t : ℝ) : TrineLevel :=
  topCommonTrineEquiv (a * topCommonTimeCut t) (Φ t p)

theorem topCommonPhysicalRay_at_zero (a : ℝ) (p : TrineLevel) :
    topCommonPhysicalRay a p 0 = topCommonTrineEquiv a p := by
  rw [topCommonPhysicalRay, topCommonTimeCut_at_zero, mul_one, Flow.map_zero_apply]

/-- The actual half-line equation for the transported field. Time zero is
at the disc mark and the same exterior Morse generator is prescribed. -/
structure TopCommonHalfTrajectory (a : ℝ) (s : Set ℝ) (hzero : 0 ∈ s)
    (endFilter : Filter ℝ) (node limit : TrineLevel) where
  curve : s → TrineLevel
  nodeValue : curve ⟨0, hzero⟩ = node
  solves (t : ℝ) (_ht : t ∈ s) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 (extendCurve hzero curve) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (topCommonRayField a t (extendCurve hzero curve t)))
  endLimit : Tendsto (extendCurve hzero curve) endFilter (𝓝 limit)

namespace TopCommonHalfTrajectory

variable {a : ℝ} {s : Set ℝ} {hzero : 0 ∈ s} {endFilter : Filter ℝ}
  {node limit : TrineLevel}

private theorem ext_curve {u v : TopCommonHalfTrajectory a s hzero endFilter node limit}
    (h : u.curve = v.curve) : u = v := by
  cases u
  cases v
  cases h
  rfl

private theorem lift_solution {γ : ℝ → TrineLevel}
    (hγ : ∀ t ∈ s, HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 γ s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (topCommonRayField a t (γ t)))) :
    IsMIntegralCurveOn (fun t ↦ (t, γ t)) (timeDependentSuspensionField (topCommonRayField a)) s := by
  intro t ht
  have hclock : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u) s t (1 : ℝ →L[ℝ] ℝ) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).hasMFDerivWithinAt
  exact (hclock.prodMk (hγ t ht)).congr_mfderiv
    (ContinuousLinearMap.ext fun u ↦ Prod.ext (mul_one (M := ℝ) u).symm rfl)

theorem eq_of_same_node (hConnected : IsPreconnected s)
    (u v : TopCommonHalfTrajectory a s hzero endFilter node limit) : u = v := by
  have hu := lift_solution u.solves
  have hv := lift_solution v.solves
  have h0 : extendCurve hzero u.curve 0 = extendCurve hzero v.curve 0 := by
    rw [extendCurve_apply hzero _ hzero, extendCurve_apply hzero _ hzero, u.nodeValue, v.nodeValue]
  have he := hu.eqOn_of_isPreconnected hv hConnected hzero
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField ((topCommonRayField_smooth a).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt) (Prod.ext rfl h0)
  apply ext_curve
  funext t
  have h : extendCurve hzero u.curve t.val = extendCurve hzero v.curve t.val :=
    congrArg Prod.snd (he t.property)
  rw [extendCurve_apply _ _ t.property, extendCurve_apply _ _ t.property] at h
  exact h

/-- Uniqueness identifies every actual transported half-ray with the
explicit flow formula on its entire physical domain. -/
theorem eqOn_transport (hConnected : IsPreconnected s)
    (u : TopCommonHalfTrajectory a s hzero endFilter (topCommonTrineEquiv a node) limit) :
    EqOn (extendCurve hzero u.curve) (topCommonPhysicalRay a node) s := by
  have hu := lift_solution u.solves
  have hv := lift_solution (s := s) (fun t _ ↦ (topCommonRayCurve_solves a t node).hasMFDerivWithinAt)
  have h0 : extendCurve hzero u.curve 0 = topCommonPhysicalRay a node 0 :=
    (extendCurve_apply hzero _ hzero).trans
      (u.nodeValue.trans (topCommonPhysicalRay_at_zero a node).symm)
  have he := hu.eqOn_of_isPreconnected hv hConnected hzero
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField ((topCommonRayField_smooth a).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt) (Prod.ext rfl h0)
  intro t ht
  exact congrArg Prod.snd (he ht)

def ofFlow (hRay : s ∈ endFilter)
    (hFar : ∀ᶠ t in endFilter, t ≤ -1 ∨ 1 ≤ t)
    (hlimit : Tendsto (fun t ↦ Φ t node) endFilter (𝓝 limit)) :
    TopCommonHalfTrajectory a s hzero endFilter (topCommonTrineEquiv a node) limit where
  curve t := topCommonPhysicalRay a node t.val
  nodeValue := topCommonPhysicalRay_at_zero a node
  solves t ht := by
    have he : extendCurve hzero (fun r : s ↦ topCommonPhysicalRay a node r.val) t =
        topCommonPhysicalRay a node t := extendCurve_apply _ _ ht
    apply ((topCommonRayCurve_solves a t node).hasMFDerivWithinAt.congr_mono
      (fun _ hu ↦ extendCurve_apply _ _ hu) he (subset_rfl : s ⊆ s)).congr_mfderiv
    rw [he]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  endLimit := hlimit.congr' (by
    filter_upwards [hRay, hFar] with t ht hf
    rw [extendCurve_apply _ _ ht]
    rcases hf with hf | hf
    · exact (topCommonRayCurve_left a hf node).symm
    · exact (topCommonRayCurve_right a hf node).symm)

private theorem originalLimit (hConnected : IsPreconnected s) (hRay : s ∈ endFilter)
    (hFar : ∀ᶠ t in endFilter, t ≤ -1 ∨ 1 ≤ t)
    (u : TopCommonHalfTrajectory a s hzero endFilter (topCommonTrineEquiv a node) limit) :
    Tendsto (fun t ↦ Φ t node) endFilter (𝓝 limit) :=
  u.endLimit.congr' (by
    filter_upwards [hRay, hFar] with t ht hf
    rw [u.eqOn_transport hConnected ht]
    rcases hf with hf | hf
    · exact topCommonRayCurve_left a hf node
    · exact topCommonRayCurve_right a hf node)

/-- The original and transformed equations have equivalent entire
solution carriers, with the original infinite-end label. -/
def transportEquiv (hConnected : IsPreconnected s) (hRay : s ∈ endFilter)
    (hFar : ∀ᶠ t in endFilter, t ≤ -1 ∨ 1 ≤ t) :
    HalfTrajectory trineAdaptiveField s hzero endFilter node limit ≃
      TopCommonHalfTrajectory a s hzero endFilter (topCommonTrineEquiv a node) limit where
  toFun u := ofFlow hRay hFar
    (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted hConnected u hRay)
  invFun u := HalfTrajectory.ofFlow trineAdaptiveField_adapted hRay (originalLimit hConnected hRay hFar u)
  left_inv u := HalfTrajectory.eq_of_same_node trineAdaptiveField_adapted hConnected _ _
  right_inv u := by
    apply ext_curve
    funext t
    have he := u.eqOn_transport hConnected t.property
    rw [extendCurve_apply _ _ t.property] at he
    exact he.symm

theorem transportEquiv_curve (hConnected : IsPreconnected s) (hRay : s ∈ endFilter)
    (hFar : ∀ᶠ t in endFilter, t ≤ -1 ∨ 1 ≤ t)
    (u : HalfTrajectory trineAdaptiveField s hzero endFilter node limit) (t : s) :
    ((transportEquiv (a := a) hConnected hRay hFar) u).curve t =
      topCommonTrineEquiv (a * topCommonTimeCut t.val) (u.curve t) := by
  have he := HalfTrajectory.eqOn_flow trineAdaptiveField_adapted hConnected u t.property
  rw [extendCurve_apply _ _ t.property] at he
  change topCommonTrineEquiv (a * topCommonTimeCut t.val) (Φ t.val node) =
    topCommonTrineEquiv (a * topCommonTimeCut t.val) (u.curve t)
  exact congrArg (topCommonTrineEquiv (a * topCommonTimeCut t.val)) he.symm

theorem transportEquiv_inverse_curve (hConnected : IsPreconnected s) (hRay : s ∈ endFilter)
    (hFar : ∀ᶠ t in endFilter, t ≤ -1 ∨ 1 ≤ t)
    (u : TopCommonHalfTrajectory a s hzero endFilter (topCommonTrineEquiv a node) limit) (t : s) :
    ((transportEquiv (a := a) hConnected hRay hFar).symm u).curve t =
      (topCommonTrineEquiv (a * topCommonTimeCut t.val)).symm (u.curve t) := by
  have he := u.eqOn_transport hConnected t.property
  rw [extendCurve_apply _ _ t.property] at he
  rw [he, topCommonPhysicalRay, Equiv.symm_apply_apply]
  rfl

end TopCommonHalfTrajectory

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
