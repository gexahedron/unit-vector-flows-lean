module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamDisc
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeck
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopNeckCarrier
import all JainFirst.PaperFaithful.Pearl2.RegularityRepresentative

/-! The actual finite inserted edge approaches the length-zero stable seam
with its complete shrinking curve and normalized closed-disc map. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

local notation "I" => Icc (0 : ℝ) 1

/-- Observe the entire physical edge on an interval of fixed size. -/
def sharedTopNeckScaledCurve (exterior : Fin 2) : C(ℝ, C(I, TrineLevel)) := by
  let f : ℝ × I → TrineLevel := fun a ↦ sharedTopNeckCurve exterior (a.1 * a.2.val)
  have hc : Continuous f :=
    (sharedTopNeckCurve_continuous exterior).comp
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
  exact (⟨f, hc⟩ : C(ℝ × I, TrineLevel)).curry

theorem sharedTopNeckScaledTime_mem (L : Ici (0 : ℝ)) (t : I) :
    L.val * t.val ∈ Icc 0 L.val :=
  ⟨mul_nonneg L.property t.property.1, mul_le_of_le_one_right L.property t.property.2⟩

theorem sharedTopNeckScaledCurve_actual (exterior : Fin 2) (i : Fin 3)
    (L : Ici (0 : ℝ)) (u : SharedTopNeckFibre exterior i L) (t : I) :
    sharedTopNeckScaledCurve exterior L.val t = u.edge ⟨L.val * t.val, sharedTopNeckScaledTime_mem L t⟩ := by
  have h := congrArg (fun a : SharedTopNeckFibre exterior i L ↦
    a.edge ⟨L.val * t.val, sharedTopNeckScaledTime_mem L t⟩) u.eq_model
  exact h.symm

/-- The entire shrinking physical edge converges to its constant node. -/
theorem sharedTopNeckScaledCurve_tendsto_seam (exterior : Fin 2) :
    Tendsto (sharedTopNeckScaledCurve exterior) (𝓝 0)
      (𝓝 (ContinuousMap.const I (sharedTopBinaryY exterior).node)) := by
  have ht := (sharedTopNeckScaledCurve exterior).continuous.continuousAt (x := 0).tendsto
  have h : sharedTopNeckScaledCurve exterior 0 = ContinuousMap.const I (sharedTopBinaryY exterior).node := by
    apply ContinuousMap.ext
    intro t
    change sharedTopNeckCurve exterior (0 * t.val) = (sharedTopBinaryY exterior).node
    rw [zero_mul, sharedTopNeckCurve_start]
  exact h ▸ ht

/-- The normalized actual positive leaf converges over its whole closed
source at the same finite-neck zero that occurs in the stable seam. -/
theorem sharedTopNeckLeaf_tendsto_seam (exterior : Fin 2) (i : Fin 3) :
    Tendsto (fun L ↦ (sharedTopNeckLeaf exterior i L).map.val.closedMap) (𝓝 0)
      (𝓝 (triangleNormalizedDisc i (sharedTopBinaryY exterior).node).map.val.closedMap) := by
  have hc : Continuous (fun L ↦ (sharedTopNeckLeaf exterior i L).map.val.closedMap) :=
    (continuous_normalizedClosedMap i).comp (sharedTopNeckCurve_continuous exterior)
  have ht := hc.continuousAt (x := 0).tendsto
  rw [sharedTopNeckLeaf_zero] at ht
  exact ht

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
