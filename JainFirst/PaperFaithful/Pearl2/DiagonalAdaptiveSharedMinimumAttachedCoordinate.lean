module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNeck
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumUnaryFibre
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNeck
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumUnaryFibre
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopAttachedCoordinate
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumUnaryPhase
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumQuotient

/-! The actual minimum one-disc and inserted-edge strata have a global
coordinate that places the ordered length-zero seams in the interior. -/

public noncomputable section

open Set TauCeti

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryMorseBoundary MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

local notation "A" => sharedUnarySourceParameter sharedCommonCutoffRadius
local notation "R⁺" => Ioi (0 : ℝ)
local notation "R⁰" => Ici (0 : ℝ)
local notation "R*" => {r : ℝ // r ≠ 0}

private def shiftMinimumPhase (i : Fin 3) : R* ≃ TopPhaseFibre i where
  toFun r := ⟨axisA i + r.val, fun h ↦ r.property (add_left_cancel (h.trans (add_zero _).symm))⟩
  invFun r := ⟨r.val - axisA i, sub_ne_zero.2 r.property⟩
  left_inv r := Subtype.ext (add_sub_cancel_left _ _)
  right_inv r := Subtype.ext (by change axisA i + (r.val - axisA i) = r.val; ring)

private def minimumSide (i : Fin 3) : R* ≃ Bool × R⁺ :=
  (shiftMinimumPhase i).trans (phaseSide i)

private def minimumCirclePhase : R* ≃ MinimumPhase := by
  refine Equiv.ofBijective (fun r ↦ ⟨sourcePhase r.val, sourcePhase_ne_one _,
    (sourcePhase_eq_antipodal _).not.2 r.property⟩) ⟨?_, ?_⟩
  · intro r s h
    apply Subtype.ext
    have hp := congrArg (fun w : MinimumPhase ↦ (w.val : ℂ).im / (1 - (w.val : ℂ).re)) h
    change (sourcePhase r.val : ℂ).im / (1 - (sourcePhase r.val : ℂ).re) =
      (sourcePhase s.val : ℂ).im / (1 - (sourcePhase s.val : ℂ).re) at hp
    rwa [HighUnary.phase_parameter_recover, HighUnary.phase_parameter_recover] at hp
  · intro w
    obtain ⟨r, hr⟩ := sourcePhase_exhaustive w.val w.property.1
    have h : r ≠ 0 := (sourcePhase_eq_antipodal r).not.1 (hr ▸ w.property.2)
    exact ⟨⟨r, h⟩, Subtype.ext hr⟩

/-- The actual minimum configurations and the two ordered finite-neck carriers. -/
@[expose] def SharedMinimumAttachedInterior (i : Fin 3) :=
  SharedUnaryConfiguration A 0 0 i ⊕ (Σ side : Bool, Σ L : R⁰, SharedMinimumNeckFibre side i L)

def sharedMinimumAttachedCoordinate (i : Fin 3) : SharedMinimumAttachedInterior i ≃ Bool × ℝ :=
  (Equiv.sumCongr ((sharedCommonMinimumUnaryEquiv i).trans (minimumSide i))
    (Equiv.sigmaEquivProdOfEquiv (fun side ↦ sharedMinimumNeckLengthEquiv side i))).trans
      ((Equiv.prodSumDistrib Bool R⁺ R⁰).symm.trans
        (Equiv.prodCongr (Equiv.refl Bool) joinedCoordinate))

theorem sharedMinimumAttachedCoordinate_phase (i : Fin 3) (u : SharedUnaryConfiguration A 0 0 i) :
    sharedMinimumAttachedCoordinate i (.inl u) = (decide (0 < -u.phase), -(|-u.phase|)⁻¹) := by
  apply Prod.ext
  · change decide (axisA i < axisA i + -u.phase) = decide (0 < -u.phase)
    have he : axisA i < axisA i + -u.phase ↔ 0 < -u.phase := lt_add_iff_pos_right _
    by_cases h : 0 < -u.phase
    · exact (decide_eq_true (he.2 h)).trans (decide_eq_true h).symm
    · exact (decide_eq_false (fun h' ↦ h (he.1 h'))).trans (decide_eq_false h).symm
  · change -(|axisA i + -u.phase - axisA i|)⁻¹ = -(|-u.phase|)⁻¹
    rw [show axisA i + -u.phase - axisA i = -u.phase by ring]

theorem sharedMinimumAttachedCoordinate_length (i : Fin 3) (side : Bool) (L : R⁰)
    (u : SharedMinimumNeckFibre side i L) :
    sharedMinimumAttachedCoordinate i (.inr ⟨side, L, u⟩) = (side, L.val) := by
  unfold sharedMinimumAttachedCoordinate
  rfl

def sharedMinimumAttachedPhase (i : Fin 3) : SharedMinimumAttachedInterior i ≃ MinimumPhase :=
  (sharedMinimumAttachedCoordinate i).trans
    ((Equiv.prodCongr (Equiv.refl Bool) Real.expOrderIso.toEquiv).trans
      ((minimumSide i).symm.trans minimumCirclePhase))

instance (i : Fin 3) : TopologicalSpace (SharedMinimumAttachedInterior i) :=
  TopologicalSpace.induced (sharedMinimumAttachedPhase i) inferInstance

def sharedMinimumAttachedPhaseHomeomorph (i : Fin 3) :
    SharedMinimumAttachedInterior i ≃ₜ MinimumPhase :=
  (sharedMinimumAttachedPhase i).toHomeomorphOfIsInducing ⟨rfl⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
