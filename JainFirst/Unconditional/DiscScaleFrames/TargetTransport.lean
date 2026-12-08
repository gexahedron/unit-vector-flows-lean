module

public import JainFirst.Unconditional.DiscNonlinear.CompletedFacePositiveScaleCompactTargetContinuity
import all Mathlib.Data.Real.Basic

/-!
# Identifications of the original measured disc targets

The target at every scale is the literal conformal `L⁴` space already used
by the retained native face section.  Passing through its canonical density
isometry gives a chosen identification between any two positive scales.
It is the identity at the reference scale, obeys the exact cocycle law,
and has forward and inverse norm at most one.  This construction does not
change the end weight or replace the equation by its value at the centre.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Unconditional.DiscScaleFrames

open DiscNonlinear DiscNonlinear.TrineFace NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The retained target at the base scale, transported to the retained
target at the new positive scale by their true density isometries. -/
def targetTransport (side : Bool) (node : ℝ) {ε₀ ε : ℝ}
    (hε₀ : 0 < ε₀) (hε : 0 < ε) :
    Lp E 4 (faceConformalMeasure side node ε₀) ≃ₗᵢ[ℝ]
      Lp E 4 (faceConformalMeasure side node ε) :=
  (faceConformalLpIsometry side node hε₀).trans
    (faceConformalLpIsometry side node hε).symm

/-- Applying the new scale's density reader gives exactly the original
base-scale density reader, including on nonsmooth completed target states. -/
theorem targetTransport_flat_readback (side : Bool) (node : ℝ) {ε₀ ε : ℝ}
    (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (u : Lp E 4 (faceConformalMeasure side node ε₀)) :
    faceConformalLpIsometry side node hε (targetTransport side node hε₀ hε u) =
      faceConformalLpIsometry side node hε₀ u := by
  exact (faceConformalLpIsometry side node hε).apply_symm_apply _

theorem targetTransport_base (side : Bool) (node : ℝ) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) :
    targetTransport (E := E) side node hε₀ hε₀ =
      LinearIsometryEquiv.refl ℝ (Lp E 4 (faceConformalMeasure side node ε₀)) := by
  apply LinearIsometryEquiv.ext
  intro u
  exact (faceConformalLpIsometry side node hε₀).symm_apply_apply u

theorem targetTransport_symm (side : Bool) (node : ℝ) {ε₀ ε : ℝ}
    (hε₀ : 0 < ε₀) (hε : 0 < ε) :
    (targetTransport (E := E) side node hε₀ hε).symm =
      targetTransport side node hε hε₀ := by
  apply LinearIsometryEquiv.ext
  intro u
  rfl

/-- The identifications agree exactly on every positive-scale overlap;
no independent selection is made for a third scale. -/
theorem targetTransport_trans (side : Bool) (node : ℝ) {ε₀ ε₁ ε₂ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    (targetTransport (E := E) side node hε₀ hε₁).trans
        (targetTransport side node hε₁ hε₂) =
      targetTransport side node hε₀ hε₂ := by
  apply LinearIsometryEquiv.ext
  intro u
  change (faceConformalLpIsometry side node hε₂).symm
      (faceConformalLpIsometry side node hε₁
        ((faceConformalLpIsometry side node hε₁).symm
          (faceConformalLpIsometry side node hε₀ u))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem targetTransport_norm (side : Bool) (node : ℝ) {ε₀ ε : ℝ}
    (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (u : Lp E 4 (faceConformalMeasure side node ε₀)) :
    ‖targetTransport side node hε₀ hε u‖ = ‖u‖ :=
  (targetTransport side node hε₀ hε).norm_map u

theorem targetTransport_inverse_norm (side : Bool) (node : ℝ) {ε₀ ε : ℝ}
    (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (u : Lp E 4 (faceConformalMeasure side node ε)) :
    ‖(targetTransport side node hε₀ hε).symm u‖ = ‖u‖ :=
  (targetTransport side node hε₀ hε).symm.norm_map u

/-- In particular, both target operator norms are locally bounded at
every positive scale, with a bound independent of the scale. -/
theorem targetTransport_operator_bounds (side : Bool) (node : ℝ) {ε₀ ε : ℝ}
    (hε₀ : 0 < ε₀) (hε : 0 < ε) :
    ‖(targetTransport (E := E) side node hε₀ hε).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 ∧
      ‖(targetTransport (E := E) side node hε₀ hε).symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [one_mul] using le_of_eq (targetTransport_norm side node hε₀ hε u)
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [one_mul] using le_of_eq (targetTransport_inverse_norm side node hε₀ hε u)

/-- Continuity in the retained target trivialization is precisely
continuity after the actual density reader.  The target states may vary
arbitrarily and need not be centre residuals. -/
theorem continuous_inverseTargetTransport_iff
    {J : Type} [TopologicalSpace J]
    (side : Bool) (node : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (ε : J → ℝ) (hε : ∀ j, 0 < ε j)
    (f : ∀ j, Lp E 4 (faceConformalMeasure side node (ε j))) :
    Continuous (fun j ↦ (targetTransport side node hε₀ (hε j)).symm (f j)) ↔
      Continuous (fun j ↦ faceConformalLpIsometry side node (hε j) (f j)) := by
  change Continuous (fun j ↦ (faceConformalLpIsometry side node hε₀).symm
      (faceConformalLpIsometry side node (hε j) (f j))) ↔ _
  constructor
  · intro h
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
      (faceConformalLpIsometry (E := E) side node hε₀).continuous.comp h
  · intro h
    exact (faceConformalLpIsometry (E := E) side node hε₀).symm.continuous.comp h

/-- A jointly continuous physical representative on the original common
insertion support supplies continuity in these exact chosen target maps. -/
theorem continuous_inverseTargetTransport_of_joint_centre_support
    {J : Type} [MetricSpace J] [CompactSpace J]
    (side : Bool) (node : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (ε : J → ℝ) (hε : ∀ j, 0 < ε j)
    (f : ∀ j, Lp E 4 (faceConformalMeasure side node (ε j)))
    (g : J × Point → E)
    (hg : ContinuousOn g ((univ : Set J) ×ˢ discCentreInsertionSupport side node))
    (hRep : ∀ j : J,
      ((faceConformalLpIsometry side node (hε j) (f j) : StripLp (E := E) 4) :
        Point → E) =ᵐ[ν]
        (discCentreInsertionSupport side node).indicator (fun z ↦ g (j,z))) :
    Continuous (fun j ↦ (targetTransport side node hε₀ (hε j)).symm (f j)) := by
  exact continuous_transported_measured_discTarget_of_joint_centre_support
    side node ε₀ hε₀ ε hε f g hg hRep

end JainFirst.Unconditional.DiscScaleFrames
