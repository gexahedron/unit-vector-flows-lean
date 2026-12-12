module

public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockGram
public import JainFirst.Analysis.SmoothBoundedObservationIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import all Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Operator-norm continuity of compact physical clock moments

Restrict the clock covectors and the unchanged physical inverse field to
one compact test set.  Pointwise application on bounded continuous fields
is a bounded bilinear map, and integration over that compact set is a
bounded linear map.  Joint continuity of the clock field therefore gives
operator-norm continuity of the actual moment.

This argument never treats moving point evaluation as operator-norm
continuous on the full supremum-norm space.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Floer NativeInterface.V2 Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)

variable {E H α : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [TopologicalSpace α]

/-- Compactly supported physical clocks give operator-norm-continuous
moments whenever their actual fields vary jointly continuously. -/
theorem continuous_clockMoment (J : E →L[ℝ] H)
    (A : α → CompactClockField E) (K : Set Point) (hK : IsCompact K)
    (hSupport : ∀ a, tsupport (A a).field ⊆ K)
    (hJoint : Continuous (fun p : α × Point ↦ (A p.1).field p.2)) :
    Continuous (fun a ↦ clockMoment J (A a)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let μ₀ : Measure Point := volume.restrict K
  let : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  let μ : Measure K := μ₀.comap Subtype.val
  let position : C(K, Point) := ⟨Subtype.val, continuous_subtype_val⟩
  let restriction : C₀(ClosedStripDomain, E) →L[ℝ] (K →ᵇ E) :=
    (BoundedContinuousFunction.compContinuousCLM E ℝ position).comp physicalBoundedExtension
  have hJointK : Continuous (fun p : α × K ↦ (A p.1).field p.2.val) :=
    hJoint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hDual : Continuous (fun p : α × K ↦
      (innerSL ℝ (J ((A p.1).field p.2.val))).comp J) :=
    ((innerSL ℝ).continuous.comp (J.continuous.comp hJointK)).clm_comp continuous_const
  let prepared (a : α) : C(K, E →L[ℝ] ℝ) :=
    ⟨fun z ↦ (innerSL ℝ (J ((A a).field z.val))).comp J,
      hDual.comp (continuous_const.prodMk continuous_id)⟩
  have hPrepared : Continuous prepared :=
    ContinuousMap.continuous_of_continuous_uncurry _ hDual
  let bounded (a : α) : K →ᵇ (E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.mkOfCompact (prepared a)
  have hBounded : Continuous bounded :=
    (ContinuousMap.isometryEquivBoundedOfCompact K (E →L[ℝ] ℝ)).continuous.comp hPrepared
  let L (a : α) : C₀(ClosedStripDomain, E) →L[ℝ] ℝ :=
    (boundedObservationIntegral μ).comp
      ((BoundedContinuousFunction.applyCLM (bounded a)).comp restriction)
  have hL : Continuous L :=
    continuous_const.clm_comp
      ((BoundedContinuousFunction.applyCLM.continuous.comp hBounded).clm_comp continuous_const)
  refine hL.congr fun a ↦ ?_
  apply ContinuousLinearMap.ext
  intro v
  change boundedObservationIntegral μ
    ((BoundedContinuousFunction.applyCLM (bounded a)) (restriction v)) = clockMoment J (A a) v
  rw [boundedObservationIntegral_apply, clockMoment_apply]
  simp only [BoundedContinuousFunction.applyCLM_apply]
  let f : Point → ℝ := fun z ↦
    inner ℝ (J ((A a).field z)) (J (v (closedStripValuePoint z)))
  change (∫ z : K, f z.val ∂μ) = ∫ z in openStrip, f z
  have hSubtype : (∫ z : K, f z.val ∂μ) = ∫ z in K, f z := by
    rw [show μ = (volume.restrict K).comap Subtype.val from rfl,
      integral_subtype_comap hK.measurableSet,
      Measure.restrict_restrict_of_subset (Subset.refl K)]
  have hOffK (z : Point) (hz : z ∉ K) : f z = 0 := by
    have hzero : (A a).field z = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs ↦ hz (hSupport a hs))
    simp [f, hzero]
  have hOffStrip (z : Point) (hz : z ∉ openStrip) : f z = 0 := by
    simp [f, (A a).eq_zero_of_not_mem hz]
  exact hSubtype.trans
    ((setIntegral_eq_integral_of_forall_compl_eq_zero hOffK).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hOffStrip).symm)

/-- Both actual moments vary in the operator norm into the original
two-dimensional phase space. -/
theorem continuous_clockObservation (J : E →L[ℝ] H)
    (A B : α → CompactClockField E) (K : Set Point) (hK : IsCompact K)
    (hSupportA : ∀ a, tsupport (A a).field ⊆ K)
    (hSupportB : ∀ a, tsupport (B a).field ⊆ K)
    (hJointA : Continuous (fun p : α × Point ↦ (A p.1).field p.2))
    (hJointB : Continuous (fun p : α × Point ↦ (B p.1).field p.2)) :
    Continuous (fun a ↦ clockObservation J (A a) (B a)) := by
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
    ((continuous_clockMoment J A K hK hSupportA hJointA).prodMk
      (continuous_clockMoment J B K hK hSupportB hJointB))

end JainFirst.Unconditional.DiscPhysicalNormalization
