module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedPureTailField
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryInputRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedPureTailField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryZeroRay
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-! The modified clock profile preserves the actual stable endpoints
and has a two-sided comparison on full physical solutions. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "I⁺" => Ici (0 : ℝ)
local notation "h₀" => (Iff.mpr mem_Ici (le_rfl : (0 : ℝ) ≤ 0))

/-- The actual forward ray for the field with a pure clock origin. -/
structure SharedPureTailInputRay (a : ℝ) (node limit : TrineLevel) where
  curve : I⁺ → TrineLevel
  nodeValue : curve ⟨0, h₀⟩ = node
  solves (t : ℝ) (_ht : t ∈ I⁺) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 (extendCurve h₀ curve) I⁺ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sharedPureTailField a t (extendCurve h₀ curve t)))
  endLimit : Tendsto (extendCurve h₀ curve) atTop (𝓝 limit)

namespace SharedPureTailInputRay

variable {a : ℝ} {node limit : TrineLevel}

private theorem lift_solution {γ : ℝ → TrineLevel}
    (hγ : ∀ t ∈ I⁺, HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝕀 γ I⁺ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (sharedPureTailField a t (γ t)))) :
    IsMIntegralCurveOn (fun t ↦ (t, γ t)) (timeDependentSuspensionField (sharedPureTailField a)) I⁺ := by
  intro t ht
  have hclock : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u) I⁺ t (1 : ℝ →L[ℝ] ℝ) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).hasMFDerivWithinAt
  exact (hclock.prodMk (hγ t ht)).congr_mfderiv
    (ContinuousLinearMap.ext fun u ↦ Prod.ext (mul_one (M := ℝ) u).symm rfl)

private theorem pureTailField_smooth (a : ℝ) :
    ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun p : ℝ × TrineLevel ↦
      (⟨p.2, sharedPureTailField a p.1 p.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
  sharedPureTailField_joint_smooth.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))

theorem eqOn_flow (u : SharedPureTailInputRay a node limit) :
    EqOn (extendCurve h₀ u.curve) (fun t ↦ sharedPureTailFamily a t ((sharedBinaryMove a).symm node)) I⁺ := by
  have hu := lift_solution u.solves
  have hv := lift_solution (fun t _ ↦
    (sharedPureTailCurve_solves a t ((sharedBinaryMove a).symm node)).hasMFDerivWithinAt)
  have h0 : extendCurve h₀ u.curve 0 = sharedPureTailFamily a 0 ((sharedBinaryMove a).symm node) := by
    rw [extendCurve_apply h₀ _ h₀, u.nodeValue, sharedPureTailFamily_start, Diffeomorph.apply_symm_apply]
  have he := hu.eqOn_of_isPreconnected hv isPreconnected_Ici h₀
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField ((pureTailField_smooth a).of_le
      (by simp : (1 : ℕ∞ω) ≤ ∞))).contMDiffAt) (Prod.ext rfl h0)
  intro t ht
  exact congrArg Prod.snd (he ht)

theorem eq_of_same_node (u v : SharedPureTailInputRay a node limit) : u = v := by
  have h : u.curve = v.curve := by
    funext t
    have he := (u.eqOn_flow t.property).trans (v.eqOn_flow t.property).symm
    rwa [extendCurve_apply _ _ t.property, extendCurve_apply _ _ t.property] at he
  cases u
  cases v
  cases h
  rfl

theorem original_stable (u : SharedPureTailInputRay a node limit) :
    (sharedBinaryMove a).symm node ∈ (Φ).stableSet limit := by
  apply (sharedPureTailFamily_stable a node limit).1
  refine u.endLimit.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact u.eqOn_flow (mem_Ici.2 (zero_le_one.trans ht))

def atNode (q : TrineLevel) (hq : (sharedBinaryMove a).symm q ∈ (Φ).stableSet limit) :
    SharedPureTailInputRay a q limit where
  curve t := sharedPureTailFamily a t.val ((sharedBinaryMove a).symm q)
  nodeValue := by rw [sharedPureTailFamily_start, Diffeomorph.apply_symm_apply]
  solves t ht := by
    let p := (sharedBinaryMove a).symm q
    have he : extendCurve h₀ (fun s : I⁺ ↦ sharedPureTailFamily a s.val p) t =
        sharedPureTailFamily a t p := extendCurve_apply _ _ ht
    apply ((sharedPureTailCurve_solves a t p).hasMFDerivWithinAt.congr_mono
      (fun _ hu ↦ extendCurve_apply _ _ hu) he (subset_rfl : I⁺ ⊆ I⁺)).congr_mfderiv
    rw [he]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  endLimit := ((sharedPureTailFamily_stable a q limit).2 hq).congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have he : t ∈ I⁺ := mem_Ici.2 (zero_le_one.trans ht)
    change sharedPureTailFamily a t ((sharedBinaryMove a).symm q) =
      extendCurve h₀ (fun v : I⁺ ↦ sharedPureTailFamily a v.val ((sharedBinaryMove a).symm q)) t
    rw [extendCurve_apply h₀ _ he])

/-- Both ODEs have exactly the indicated stable starting nodes.
This equivalence keeps the actual node and the entire far tail. -/
def oldEquiv (a : ℝ) (q p : TrineLevel) :
    SharedPureTailInputRay a q p ≃ SharedBinaryInputRay a q p where
  toFun u := SharedBinaryInputRay.atNode _ u.original_stable
  invFun u := atNode _ u.original_stable
  left_inv _ := eq_of_same_node _ _
  right_inv _ := SharedBinaryInputRay.eq_of_same_node _ _

theorem oldEquiv_far (u : SharedPureTailInputRay a node limit) (t : I⁺) (ht : 1 ≤ t.val) :
    (oldEquiv a node limit u).curve t = u.curve t := by
  have ha := (oldEquiv a node limit u).eqOn_flow t.property
  have hb := u.eqOn_flow t.property
  rw [extendCurve_apply _ _ t.property] at ha hb
  have hes := sharedPureTailFamily_right a (t := t.val) (by linarith only [ht]) ((sharedBinaryMove a).symm node)
  exact ha.trans ((sharedBinaryInputFamily_far a ht _).trans (hes.symm.trans hb.symm))

theorem oldEquiv_zero_parameter (u : SharedPureTailInputRay 0 node limit) :
    (oldEquiv 0 node limit u).curve = u.curve := by
  funext t
  have ha := (oldEquiv 0 node limit u).eqOn_flow t.property
  have hb := u.eqOn_flow t.property
  rw [extendCurve_apply _ _ t.property] at ha hb
  exact ha.trans ((sharedBinaryInputFamily_zero_parameter t.val _).trans
    ((sharedPureTailFamily_zero_parameter t.val _).symm.trans hb.symm))

end SharedPureTailInputRay

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
