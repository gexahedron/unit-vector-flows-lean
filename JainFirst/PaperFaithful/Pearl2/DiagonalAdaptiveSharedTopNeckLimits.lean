module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeck
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryShearField
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentBeads
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! Both physical cut maps converge to the actual binary and nullary rays. -/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "I⁺" => Ici (0 : ℝ)
local notation "I⁻" => Iic (0 : ℝ)

def sharedTopNeckLeftMap (exterior : Fin 2) : C(I⁺, TrineLevel) :=
  ⟨fun t ↦ sharedTopNeckCurve exterior t.val, (sharedTopNeckCurve_continuous exterior).comp continuous_subtype_val⟩

def sharedTopNeckRightMap (exterior : Fin 2) (length : ℝ) : C(I⁻, TrineLevel) :=
  ⟨fun t ↦ sharedTopNeckCurve exterior (length + t.val),
    (sharedTopNeckCurve_continuous exterior).comp (continuous_const.add continuous_subtype_val)⟩

theorem sharedTopNeckLeft_matches_binary (exterior : Fin 2) (t : I⁺) :
    sharedTopNeckLeftMap exterior t = ((sharedTopBinaryY exterior).input exterior.rev).curve t := by
  have h := ((sharedTopBinaryY exterior).input exterior.rev).eqOn_flow t.property
  rw [extendCurve_apply _ _ t.property] at h
  have hq : (sharedBinaryMove (sharedBinaryCoefficient exterior.rev)).symm (sharedTopBinaryY exterior).node =
      sharedNeckPreimage exterior := by
    rw [sharedBinaryMove_inverse, sharedBinaryCoefficient_opposite (rev_ne exterior), neg_neg]
    change sharedBinaryMove (sharedBinaryCoefficient exterior)
        (sharedBinaryMove (sharedBinaryCoefficient exterior) (trineShearMorsePoint 3)) = _
    exact sharedBinaryMove_add _ _ _
  rw [hq] at h
  exact h.symm

/-- Each compact subset of the left cut eventually lies in the finite
physical neck and sees the exact inserted binary ray. -/
theorem sharedTopNeckLeft_on_compacts (K : Set I⁺) (hK : IsCompact K) :
    ∀ᶠ length : ℝ in atTop, ∀ t ∈ K, t.val ∈ Icc 0 length := by
  obtain ⟨b, hb⟩ := (hK.image continuous_subtype_val).bddAbove
  filter_upwards [eventually_ge_atTop b] with length hL t ht
  exact ⟨t.property, (hb (mem_image_of_mem _ ht)).trans hL⟩

private theorem right_map_physical_eq (exterior : Fin 2) {length : ℝ} (hL : 1 ≤ length) (t : I⁻)
    (ht : 1 ≤ length + t.val) :
    sharedTopNeckRightMap exterior length t =
      adaptiveRay I⁻ (sharedTopNeckCurve exterior length) t := by
  unfold sharedTopNeckRightMap
  change sharedBinaryInputFamily _ (length + t.val) (sharedNeckPreimage exterior) =
    Φ t.val (sharedBinaryInputFamily _ length (sharedNeckPreimage exterior))
  rw [sharedBinaryInputFamily_far _ ht, sharedBinaryInputFamily_far _ hL, add_comm, Flow.map_add]

/-- Each compact subset of the right cut lies in the finite edge for all
sufficiently long lengths. Its map is exactly the shifted original flow. -/
theorem sharedTopNeckRight_on_compacts (exterior : Fin 2) (K : Set I⁻) (hK : IsCompact K) :
    ∀ᶠ length : ℝ in atTop, ∀ t ∈ K,
      length + t.val ∈ Icc 0 length ∧
      sharedTopNeckRightMap exterior length t = adaptiveRay I⁻ (sharedTopNeckCurve exterior length) t := by
  obtain ⟨b, hb⟩ := (hK.image continuous_subtype_val).bddBelow
  filter_upwards [eventually_ge_atTop (max 1 (1 - b))] with length hL t ht
  have hl : 1 ≤ length := (le_max_left _ _).trans hL
  have hr : 1 - b ≤ length := (le_max_right _ _).trans hL
  have hB : b ≤ t.val := hb (mem_image_of_mem _ ht)
  have h₁ : 1 ≤ length + t.val := by linarith only [hr, hB]
  exact ⟨⟨zero_le_one.trans h₁, add_le_of_nonpos_right t.property⟩, right_map_physical_eq exterior hl t h₁⟩

/-- The entire compact-open output side is the literal minimum output
of the original nullary choice in the infinite-length limit. -/
theorem sharedTopNeckRight_tendsto_minimum (exterior : Fin 2) :
    Tendsto (sharedTopNeckRightMap exterior) atTop (𝓝 (adaptiveRay I⁻ p₀)) := by
  have hlim : Tendsto (fun length ↦ adaptiveRay I⁻ (sharedTopNeckCurve exterior length)) atTop
      (𝓝 (adaptiveRay I⁻ p₀)) :=
    (adaptiveRay I⁻).continuous.continuousAt.tendsto.comp (sharedTopNeckCurve_tendsto_minimum exterior)
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
  intro K hK
  have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim K hK
  exact h.congr ((sharedTopNeckRight_on_compacts exterior K hK).mono
    (fun _ h t ht ↦ (h t ht).2.symm))

theorem sharedTopNeckRight_limit_is_nullary (i : Fin 3) (t : I⁻) :
    adaptiveRay I⁻ p₀ t = (TriangleNullaryCarrier.normalizedRaw i).output.curve t := by
  rw [← topAttachment_right_nullary_ray]
  have ht : t.val ≤ 0 := t.property
  rw [topAttachmentCurve_right _ (by linarith only [ht])]
  exact trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t.val

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
