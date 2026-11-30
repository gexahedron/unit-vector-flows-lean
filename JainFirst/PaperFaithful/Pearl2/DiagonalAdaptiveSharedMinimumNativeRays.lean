module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNativeLimit
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopCommonCollars
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumUnaryFibre
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! The exterior rays converge on their entire physical half-lines to the
correct ordered cut of the actual shared minimum Y. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryMorseBoundary MiddleUnary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

local notation "A" => sharedUnarySourceParameter sharedCommonCutoffRadius
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "I⁺" => Ici (0 : ℝ)
local notation "I⁻" => Iic (0 : ℝ)
local notation "Φ" => trineAdaptiveField_adapted.flow

private def commonRayPath (a : ℝ) : C(TrineLevel, C(I⁺, TrineLevel)) := by
  let g (v : TrineLevel × I⁺) : ℝ × TrineLevel := (v.2.val, (sharedBinaryMove a).symm v.1)
  have ht : Continuous (fun v : TrineLevel × I⁺ ↦ v.2.val) := continuous_subtype_val.comp continuous_snd
  have hx : Continuous (fun v : TrineLevel × I⁺ ↦ (sharedBinaryMove a).symm v.1) :=
    (sharedBinaryMove a).symm.continuous.comp continuous_fst
  have hg : Continuous g := ht.prodMk hx
  let F (v : ℝ × TrineLevel) := sharedBinaryInputFamily a v.1 v.2
  have hF : Continuous F := (binaryInput_forward_smooth a).continuous
  exact (⟨F ∘ g, hF.comp hg⟩ : C(TrineLevel × I⁺, TrineLevel)).curry

private theorem minimumInput_eval {i : Fin 3} (u : SharedUnaryConfiguration A 0 0 i) :
    DiscModuli.eval 0 u.disc = basedBoundary i p₀ (sourcePhase (-u.phase)) := by
  have h := minimumOrbit_second i (-u.phase)
  rw [← minimumSwappedDisc_eq u, sharedUnarySwapOrbit_eval] at h
  exact h

private theorem minimumFar_coefficient (upper : Bool) (s : ℝ) (h : SharedTopFar (!upper) s) :
    A s = sharedBinaryCoefficient (nodeSlot upper).rev := by
  rw [sharedTopFar_coefficient (!upper) s h, sharedTopExteriorFlag_order, Bool.not_not]

/-- The actual exterior input maps have their compact-open limit at the
shared ordered minimum Y. The backward rays are already stationary. -/
theorem sharedCommonMinimum_nativeRayLimit (i : Fin 3) (upper : Bool)
    (u : ℕ → SharedUnaryConfiguration A 0 0 i)
    (hf : ∀ n, SharedTopFar (!upper) (u n).phase)
    (h : Tendsto (fun n ↦ sourcePhase (-(u n).phase)) atTop (𝓝 (1 : Circle))) :
    (∀ n (t : I⁻), (u n).output.curve t = p₀) ∧
    ∃ f : ℕ → C(I⁺, TrineLevel), ∃ v : C(I⁺, TrineLevel),
      (∀ n, ⇑(f n) = (u n).input.curve) ∧
      ⇑v = (sharedMinimumY.input (nodeSlot upper).rev).curve ∧
      Tendsto f atTop (𝓝 v) := by
  let j := (nodeSlot upper).rev
  let a := sharedBinaryCoefficient j
  let q (n : ℕ) := DiscModuli.eval 0 (u n).disc
  have hq : Tendsto q atTop (𝓝 p₀) := by
    have hb := ((AdaptiveUnary.continuous_basedBoundary i p₀).continuousAt (x := (1 : Circle))).tendsto.comp h
    rw [basedBoundary_one] at hb
    exact hb.congr (fun n ↦ (minimumInput_eval (u n)).symm)
  refine ⟨?_, fun n ↦ commonRayPath a (q n), commonRayPath a p₀, ?_, ?_,
    (commonRayPath a).continuous.continuousAt.tendsto.comp hq⟩
  · intro n t
    have he := HalfTrajectory.eqOn_flow trineAdaptiveField_adapted isPreconnected_Iic (u n).output t.property
    rw [extendCurve_apply _ _ t.property] at he
    calc
      _ = Φ t.val (DiscModuli.eval 1 (u n).disc) := he
      _ = Φ t.val p₀ := congrArg (Φ t.val) (minimumOutput_eval (u n))
      _ = p₀ := trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t.val
  · intro n
    have hc : A (u n).phase = a := minimumFar_coefficient upper _ (hf n)
    let r : SharedBinaryInputRay a (q n) p₀ := Eq.rec
      (motive := fun b _ ↦ SharedBinaryInputRay b (q n) p₀) (u n).input hc
    have hr : r.curve = (u n).input.curve := cast_ray_curve hc (u n).input
    rw [← hr]
    funext t
    have he := r.eqOn_flow t.property
    rw [extendCurve_apply _ _ t.property] at he
    exact he.symm
  · funext t
    have he := (sharedMinimumY.input j).eqOn_flow t.property
    rw [extendCurve_apply _ _ t.property] at he
    exact he.symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
