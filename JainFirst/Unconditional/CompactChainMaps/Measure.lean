module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Face
public import JainFirst.Unconditional.FixedContinuationChain.CompactOrdinary
public import JainFirst.Unconditional.CompactRelativeEnergy.Energy
import all JainFirst.Validation.OriginalCompactIdentityFaceDiagonal
import JainFirst.Validation.OriginalCompactIdentityFaceConverse
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! The identity equation computes the measured index on every actual strip at a regular end. -/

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
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Pairwise.NativeSelectedContinuationSection Pairwise.NativeSelectedContinuationFredholm

attribute [local instance] matchedBasedNeckLpFour matchedBasedNeckStateNormedSpace
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 17000000

theorem regular_measure [Nonempty (Dart E)] (hs : Supplied R δ) (hr : EndRegular R δ)
    {i o : R.Outer} (v : Strip R.base i o) :
    ∃ k, MeasuredAt R i o v.toContinuation k ∧ 0 ≤ k ∧
      (k = 0 → v.energy = 0) ∧ (k = 1 → v.Nonstationary) := by
  let _ := R.transverse.low_boundaryless
  let _ := R.transverse.high_boundaryless
  have h₀ : R.transverse.low.Valid (hσ).isNondegenerate :=
    ⟨R.transverse.low_manifold,R.transverse.nondegenerate.1,
      by rw [R.transverse.low_support]; exact hs.1⟩
  have h₁ : R.transverse.high.Valid (hσ).isNondegenerate :=
    ⟨R.transverse.high_manifold,R.transverse.nondegenerate.2.1,
      by rw [R.transverse.high_support]; exact hs.2.1⟩
  have hd : R.datum 0 = Floer.ContinuationData.ofStripData R.base :=
    selectedCompactRelativeData_identity R.forward R.reverse R.bf R.br R.c
  obtain ⟨w,hw,hback⟩ : ∃ w : CompactEndResidual.Relative R 0 i o, w.map = v.map ∧
      ∀ k, MeasuredAt R i o w k → MeasuredAt R i o v.toContinuation k := by
    unfold CompactEndResidual.Relative
    rw [hd]
    exact ⟨v.toContinuation,rfl,fun _ ↦ id⟩
  obtain ⟨j₀,j₁,u,P,hj₀,hj₁,hu,_,hF,_,_,_,hon⟩ := regular_identity hs hr w
  let D := fderiv ℝ (fun x : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (x,(0,R.c))) 0
  have hLev := CompactRelativeEnergy.measured_level R.transverse.low R.transverse.high
    R.forward R.reverse R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support
    i o 0 w D.index ⟨(0,R.c),j₀,j₁,u,P,hj₀,hj₁,Or.inl ⟨rfl,hu,hF,rfl⟩⟩
  refine ⟨D.index, hback _ ?_, ?_, ?_, ?_⟩
  · exact represents_based_finite R.transverse.low R.transverse.high R.forward R.reverse
      R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support h₀ h₁ hs.2.2.1.1 hLev
  · rw [D.index_of_surjective hon]
    exact Int.natCast_nonneg _
  · intro h
    rw [h] at hLev
    obtain ⟨he,hstat⟩ := compact_identity_stationary_of_measured_zero
      (i := i) (o := o) R.transverse.low R.transverse.high
      R.forward R.reverse R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support
      h₀ h₁ hs.2.2.1.1 w (regular_identity hs hr w) hLev
    subst o
    have hv : SplitProduct.StationaryStrip R.base v := by
      intro z
      rw [← hw]
      exact hstat z
    rw [chordStationaryStrip_unique R.base i v hv,chordStationaryStrip_energy]
  · intro hk
    by_contra hn
    have hv := (SplitProduct.stationaryStrip_iff_not_nonstationary R.base v).2 hn
    have he : o = i := Subtype.ext (ContinuousMap.ext fun t ↦
      (v.atOutput t).symm.trans (hv (chordStart,t)))
    subst o
    have hm : w.map = (chordStationaryStrip R.base i).map :=
      hw.trans (congrArg Strip.map (chordStationaryStrip_unique R.base i v hv))
    have hz : D.index = 0 := by
      apply diagonal_measured_index R.transverse.low R.transverse.high
        R.forward R.reverse R.bf R.br R.c δ R.transverse.low_support R.transverse.high_support
        h₀ h₁ hs.2.2.1.1 i
      rw [← diagonal_signed_class R.transverse.low_support R.transverse.high_support i w.map hm
        (fun t ↦ R.transverse.low_support.symm.subset (w.atLower t))
        (fun t ↦ R.transverse.high_support.symm.subset (w.atUpper t))]
      exact hLev
    exact zero_ne_one (hz.symm.trans hk)


end JainFirst.Unconditional.CompactChainMaps
