module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.State
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.OrderedCompactPaperEndpoints
public import JainFirst.Unconditional.ContinuationChordMatching.Complete
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactEscapingLimits
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Both end Hamiltonians act on the two retained embeddings. Use their actual flow for every end limit. -/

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
  FixedContinuationFiniteness FixedContinuationFiniteness.CompactDebit
  FixedContinuationEnergy ContinuationChordEnds ContinuationChordMatching
  ContinuationEndWindowPassage Extraction.SmallEnergy ContinuationCentralEquationPassage
  EquationPassage ContinuationRemovable JainFirst.StripCompactness
  FixedContinuationInverse MeasureTheory
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {Pm Pp : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {F : CompactContinuationFamily (E := E) Pm Pp} {p : HilbertParameters}

local notation "Ends" => (fun b : Bool ↦ if b then Pp else Pm)
local notation "Sol" i:max o:max => ContinuationStrip (F.family.data p)
  (fun _ ↦ L₀) (fun _ ↦ L₁) (i).val (o).val
local notation "At" u:max k:max => AtIndex (Z := Z) (family := F.family) (a := p) low high δ u k

local instance ccExtractionFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

def Transverse (low high : BraneData IX X) (P : StripData σ) : Prop :=
  NondegeneratePair (I₀ := low.model) (I₁ := high.model) P (hσ).isNondegenerate
    low.embedding high.embedding (chordFlow P 0)

def FrameData (low high : BraneData IX X) (Pm Pp : StripData σ) (L₀ L₁ : Set X) : Prop :=
  low.model.Boundaryless ∧ high.model.Boundaryless ∧
  low.Valid (hσ).isNondegenerate ∧ high.Valid (hσ).isNondegenerate ∧
  low.support = L₀ ∧ high.support = L₁ ∧
  Transverse low high Pm ∧ Transverse low high Pp ∧
  Finite (HamiltonianChord Pm L₀ L₁) ∧ Finite (HamiltonianChord Pp L₀ L₁)

theorem frame_data (hs : Supplied R δ)
    (ht : Transverse R.transverse.low R.transverse.high R.base) :
    FrameData R.transverse.low R.transverse.high R.base R.middle R.lower R.upper :=
  ⟨R.transverse.low_boundaryless,R.transverse.high_boundaryless,
    ⟨R.transverse.low_manifold,R.transverse.nondegenerate.1,
      by rw [R.transverse.low_support]; exact hs.1⟩,
    ⟨R.transverse.high_manifold,R.transverse.nondegenerate.2.1,
      by rw [R.transverse.high_support]; exact hs.2.1⟩,
    R.transverse.low_support,R.transverse.high_support,
    ht,R.transverse.nondegenerate,hs.2.2.1.2,hs.2.2.2.2⟩

theorem compact_carrier {B : BraneData IX X} (h : B.Valid (hσ).isNondegenerate) :
    CompactSpace B.carrier := by
  apply isCompact_univ_iff.mp
  rw [h.2.1.isEmbedding.isCompact_iff,image_univ]
  exact h.2.2

theorem complete_end [low.model.Boundaryless] [high.model.Boundaryless]
    (hv : low.Valid (hσ).isNondegenerate) (hw : high.Valid (hσ).isNondegenerate)
    (hl : low.support = L₀) (hh : high.support = L₁)
    (ht : Transverse low high Pm) :
    LimitLevelsComplete (ContinuationData.ofStripData Pm) (fun _ ↦ L₀) (fun _ ↦ L₁) Pm Pm
      L₀ L₁ L₀ L₁ := by
  let _ := hv.1
  let _ := hw.1
  exact limitLevelsComplete_autonomous hσ (sphereProductInclusion_contMDiff (Dart E))
    (Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E))
    (B₀ := low) (B₁ := high) (Or.inr ⟨inferInstance,ht⟩)
    hv.2.2.isClosed hw.2.2.isClosed hl hh

theorem complete_member (F : CompactContinuationFamily (E := E) Pm Pp)
    (p : HilbertParameters) (d : FrameData low high Pm Pp L₀ L₁) :
    LimitLevelsComplete (F.family.data p) (fun _ ↦ L₀) (fun _ ↦ L₁) Pm Pp
      L₀ L₁ L₀ L₁ := by
  obtain ⟨hb₀,hb₁,hv,hw,hl,hh,hm,hp,_,_⟩ := d
  let _ := hv.1
  let _ := hw.1
  have nm : EndpointRegime hσ Pm low high := Or.inr ⟨inferInstance,hm⟩
  have np : EndpointRegime hσ Pp low high := Or.inr ⟨inferInstance,hp⟩
  exact limitLevelsComplete_of_collars hσ (sphereProductInclusion_contMDiff (Dart E))
    (Extraction.SmallEnergy.sphereProductInclusion_isEmbedding (Dart E)) _ _ _ nm np
    hv.2.2.isClosed hw.2.2.isClosed hv.2.2.isClosed hw.2.2.isClosed
    (F.family.exact_negative p) (F.family.exact_positive p) hl hh hl hh
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)


end JainFirst.Unconditional.CompactChainMaps
