module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
public import JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The exact ordered input ray carrier for the generator-independent binary fields. -/

public noncomputable section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "I⁺" => Ici (0 : ℝ)
local notation "h₀" => (Iff.mpr mem_Ici (le_rfl : (0 : ℝ) ≤ 0))

/-- An actual forward half-line solution for the fixed shear input equation. -/
structure SharedBinaryInputRay (a : ℝ) (node limit : TrineLevel) where
  curve : I⁺ → TrineLevel
  nodeValue : curve ⟨0, h₀⟩ = node
  solves (t : ℝ) (_ht : t ∈ I⁺) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 (extendCurve h₀ curve) I⁺ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sharedBinaryInputField a t (extendCurve h₀ curve t)))
  endLimit : Tendsto (extendCurve h₀ curve) atTop (𝓝 limit)

namespace SharedBinaryInputRay

variable {a : ℝ} {node limit : TrineLevel}

private theorem lift_solution {γ : ℝ → TrineLevel}
    (hγ : ∀ t ∈ I⁺, HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 γ I⁺ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sharedBinaryInputField a t (γ t)))) :
    IsMIntegralCurveOn (fun t ↦ (t, γ t)) (timeDependentSuspensionField (sharedBinaryInputField a)) I⁺ := by
  intro t ht
  have hclock : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u) I⁺ t (1 : ℝ →L[ℝ] ℝ) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).hasMFDerivWithinAt
  exact (hclock.prodMk (hγ t ht)).congr_mfderiv
    (ContinuousLinearMap.ext fun u ↦ Prod.ext (mul_one (M := ℝ) u).symm rfl)

private theorem family_anchor (a : ℝ) (q : TrineLevel) :
    sharedBinaryInputFamily a 0 ((sharedBinaryMove a).symm q) = q := by
  rw [sharedBinaryInputFamily_zero]
  exact (sharedBinaryMove a).apply_symm_apply q

/-- Every physical solution is the specified time map on its entire half-line. -/
theorem eqOn_flow (u : SharedBinaryInputRay a node limit) :
    EqOn (extendCurve h₀ u.curve) (fun t ↦ sharedBinaryInputFamily a t ((sharedBinaryMove a).symm node)) I⁺ := by
  have hu := lift_solution u.solves
  have hv := lift_solution (fun t _ ↦
    (sharedBinaryInputCurve_solves a t ((sharedBinaryMove a).symm node)).hasMFDerivWithinAt)
  have h0 : extendCurve h₀ u.curve 0 = sharedBinaryInputFamily a 0 ((sharedBinaryMove a).symm node) :=
    (extendCurve_apply h₀ _ h₀).trans (u.nodeValue.trans (family_anchor a node).symm)
  have he := hu.eqOn_of_isPreconnected hv isPreconnected_Ici h₀
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField ((sharedBinaryInputField_smooth a).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt) (Prod.ext rfl h0)
  intro t ht
  exact congrArg Prod.snd (he ht)

theorem eq_of_same_node (u v : SharedBinaryInputRay a node limit) : u = v := by
  have h : u.curve = v.curve := by
    funext t
    have he := (u.eqOn_flow t.property).trans (v.eqOn_flow t.property).symm
    rwa [extendCurve_apply _ _ t.property, extendCurve_apply _ _ t.property] at he
  cases u
  cases v
  cases h
  rfl

theorem original_stable (u : SharedBinaryInputRay a node limit) :
    (sharedBinaryMove a).symm node ∈ (Φ).stableSet limit := by
  apply Flow.mem_stableSet.2
  refine u.endLimit.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact (u.eqOn_flow (mem_Ici.2 (zero_le_one.trans ht))).trans
    (sharedBinaryInputFamily_far a ht _)

/-- The full half-ray is built from an actual stable orbit of the original datum. -/
def ofStable (p : TrineLevel) (hP : p ∈ (Φ).stableSet limit) :
    SharedBinaryInputRay a (sharedBinaryMove a p) limit where
  curve t := sharedBinaryInputFamily a t.val p
  nodeValue := by
    rw [sharedBinaryInputFamily_zero]
    rfl
  solves t ht := by
    have he : extendCurve h₀ (fun r : I⁺ ↦ sharedBinaryInputFamily a r.val p) t =
        sharedBinaryInputFamily a t p := extendCurve_apply _ _ ht
    apply ((sharedBinaryInputCurve_solves a t p).hasMFDerivWithinAt.congr_mono
      (fun _ hu ↦ extendCurve_apply _ _ hu) he (subset_rfl : I⁺ ⊆ I⁺)).congr_mfderiv
    rw [he]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  endLimit := (Flow.mem_stableSet.1 hP).congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [extendCurve_apply _ _ (mem_Ici.2 (zero_le_one.trans ht)), sharedBinaryInputFamily_far a ht])

def atNode (p : TrineLevel) (hP : (sharedBinaryMove a).symm p ∈ (Φ).stableSet limit) :
    SharedBinaryInputRay a p limit :=
  (sharedBinaryMove a).apply_symm_apply p ▸ ofStable ((sharedBinaryMove a).symm p) hP

end SharedBinaryInputRay

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
