module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Use the identity chart at an arbitrary regular end, with its own weight and full chord paths. -/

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

theorem end_jets {A : StripData σ} {low high : BraneData IX X}
    {L₀ L₁ : Set X} (h : Weights A low high L₀ L₁ δ) : EndpointEndJets A L₀ L₁ δ := by
  intro K l u i o d t he hl hu w g hg
  exact h.2 d he hl hu w g hg

def EndRegular (R : RoundTrip E) (δ : ℝ) : Prop :=
  ∀ {i o : R.Outer} (v : Strip R.base i o),
    ActualStripStateRegular R.transverse.low R.transverse.high δ v

theorem regular_identity (hs : Supplied R δ) (hr : EndRegular R δ)
    {i o : R.Outer} (w : CompactEndResidual.Relative R 0 i o) :
    CompactIdentityRegularAt R.transverse.low R.transverse.high R.forward R.reverse
      R.bf R.br (0,R.c) δ R.lower R.upper w.map i.val o.val := by
  let _ := R.transverse.low_boundaryless
  let _ := R.transverse.high_boundaryless
  let _ := R.transverse.low_manifold
  let _ := R.transverse.high_manifold
  obtain ⟨_,hWi,hSi⟩ := hs.2.2.1.1.1 i
  obtain ⟨_,hWo,hSo⟩ := hs.2.2.1.1.1 o
  have hc := exists_originalCompactLocalZeros_of_endpointSupplier
    R.transverse.low R.transverse.high
    R.transverse.nondegenerate.1 R.transverse.nondegenerate.2.1
    R.forward R.reverse R.bf R.br (0,R.c)
    R.transverse.low_support R.transverse.high_support (input := i) (output := o)
    w hWi hWo hSi hSo (end_jets hs.2.2.1.1)
  exact OriginalCompactLocalZerosAt.identity_state (Qf := R.forward) (Qr := R.reverse)
    (bf := R.bf) (br := R.br) (p₀ := (0,R.c)) (input := i) (output := o) w hc rfl
    hWi.1 R.transverse.low_support R.transverse.high_support (fun v ↦ hr v)

def swap (R : RoundTrip E)
    (ht : NondegeneratePair (I₀ := R.transverse.low.model) (I₁ := R.transverse.high.model)
      R.base (hσ).isNondegenerate R.transverse.low.embedding R.transverse.high.embedding
      (chordFlow R.base 0)) : RoundTrip E where
  base := R.middle
  middle := R.base
  lower := R.lower
  upper := R.upper
  transverse := {R.transverse with nondegenerate := ht}
  forward := R.reverse
  reverse := R.forward
  bf := R.br
  br := R.bf
  c := R.c

theorem supplied_swap (hs : Supplied R δ) (ht) : Supplied (swap R ht) δ :=
  ⟨hs.1, hs.2.1, hs.2.2.2, hs.2.2.1⟩


end JainFirst.Unconditional.CompactChainMaps
