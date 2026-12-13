module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Measure
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Match the autonomous retained chart with the measured index on the very same strip. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactChainMaps

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis JainFirst.Pairwise
  ContinuationData ContinuationEndJets ContinuationNearbyCoordinates
  ContinuationPreglueResidual ContinuationBreakingFrames
  CompactCompositionError CompactCompositionInverse CompactEndInverse
  RelativeParameterRegularity RelativeContinuationFredholm RelativeIdentityRegularity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 4096
set_option Elab.async false

variable {E : Type} [Fintype E] {R : RoundTrip E} {δ : ℝ}

local notation "X" => (Dart E → UnitSphere)
local notation "IX" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

open FixedContinuationChain.Compact ContinuationActualIndex.CompactEndGauge

def Mark (R : RoundTrip E) {i o : R.Outer} (v : Strip R.base i o) : Prop :=
  ∃ hn : v.Nonstationary, MeasuredAt R i o v.toContinuation 1 ∧
    IsOpen ({stripPoint R.base i o ⟨v,hn⟩} : Set (StripModuli i o))

theorem autonomous_index [Nonempty (Dart E)] (hs : Supplied R δ) (hr : EndRegular R δ)
    {i o : R.Outer} (v : Strip R.base i o) :
    ∃ k, AutonomousAt R.transverse.low R.transverse.high δ v k ∧
      0 ≤ k ∧ (k = 0 → v.energy = 0) ∧ (k = 1 → Mark R v) := by
  let _ := R.transverse.low_boundaryless
  let _ := R.transverse.high_boundaryless
  let _ := R.transverse.low_manifold
  let _ := R.transverse.high_manifold
  obtain ⟨_,hWi,hSi⟩ := hs.2.2.1.1.1 i
  obtain ⟨_,hWo,hSo⟩ := hs.2.2.1.1.1 o
  have h₀ : R.transverse.low.Valid (hσ).isNondegenerate :=
    ⟨R.transverse.low_manifold,R.transverse.nondegenerate.1,
      by rw [R.transverse.low_support]; exact hs.1⟩
  have h₁ : R.transverse.high.Valid (hσ).isNondegenerate :=
    ⟨R.transverse.high_manifold,R.transverse.nondegenerate.2.1,
      by rw [R.transverse.high_support]; exact hs.2.1⟩
  obtain ⟨k,hk⟩ := autonomous_at R.transverse.low R.transverse.high
    R.transverse.nondegenerate.1 R.transverse.nondegenerate.2.1
    R.transverse.low_support R.transverse.high_support hWi hWo hSi hSo
    (end_jets hs.2.2.1.1) v
  obtain ⟨l,hl,hn,hz,ho⟩ := regular_measure hs hr v
  have he : l = k := measured_unique (R := R) h₀ h₁ i o v.toContinuation hl
    (autonomous_member R.transverse.low R.transverse.high v
      R.transverse.low_support R.transverse.high_support hk)
  subst l
  refine ⟨k,hk,hn,hz,?_⟩
  intro h
  subst k
  exact ⟨ho rfl,hl,compact_measured_one_isolated hs
    (fun w ↦ regular_identity hs hr w) v (ho rfl) hl⟩

theorem mark_iff_isolated [Nonempty (Dart E)] (hs : Supplied R δ) (hr : EndRegular R δ)
    {i o : R.Outer} (v : Strip R.base i o) (hn : v.Nonstationary) :
    Mark R v ↔ IsOpen ({stripPoint R.base i o ⟨v,hn⟩} : Set (StripModuli i o)) :=
  ⟨fun ⟨_,_,hi⟩ ↦ hi,fun hi ↦ ⟨hn,compact_measured_one_of_isolated hs
    (fun w ↦ regular_identity hs hr w) v hn hi,hi⟩⟩


end JainFirst.Unconditional.CompactChainMaps
