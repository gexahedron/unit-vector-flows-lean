module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Extraction
public import JainFirst.Unconditional.MovingTotalHomotopy.Sew
public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
public import JainFirst.Floer.CompactControlledEmbeddedRetracts
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Full path matching and convergence on the two windows preserve the labelled square class. -/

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

local instance ccSewFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open MovingTotalHomotopy ContinuationLevelClass CategoryTheory

local notation "piece" d:max i:max o:max => ContinuationStrip d
  (fun _ ↦ L₀) (fun _ ↦ L₁) i o

theorem sewn_class (d : FrameData low high Pm Pp L₀ L₁)
    {A B D : Floer.ContinuationData σ} {i m o : C(ChordInterval,X)}
    (u : piece A m o) (v : piece B i m)
    (g : ℝ → piece D i o) {l r : ℝ → ℝ}
    (h : Tracks u.map v.map (fun t ↦ (g t).map) l r)
    (hd : Tendsto (fun t ↦ r t - l t) atTop atTop) :
    ∀ᶠ t in atTop, (g t).polygonClass = u.polygonClass + v.polygonClass := by
  obtain ⟨hb₀,hb₁,hv,hw,hl,hh,_,_,_,_⟩ := d
  subst L₀ L₁
  let _ := hv.1
  let _ := hw.1
  obtain ⟨a,_⟩ := (show u.map (0,chordStart) ∈ range low.embedding from u.atLower 0)
  obtain ⟨b,_⟩ := (show u.map (0,chordFinish) ∈ range high.embedding from u.atUpper 0)
  let _ : Nonempty low.carrier := ⟨a⟩
  let _ : Nonempty high.carrier := ⟨b⟩
  let i₀ : SmoothEmbedding low.model IX ∞ low.carrier X := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hv.2.1.isSmoothEmbedding
  let i₁ : SmoothEmbedding high.model IX ∞ high.carrier X := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hw.2.1.isSmoothEmbedding
  obtain ⟨ret⟩ := nonempty_squareNeighborhoodRetracts_of_ambientEmbedding
    (cobordismFixedBoundary_sphereProductInclusion (Dart E)) i₀ i₁
  simp only [i₀,i₁,SmoothEmbedding.coe_ofIsSmoothEmbedding] at ret
  have he := h.classes ret hv.2.2.isClosed hw.2.2.isClosed hd u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atInput t).trans (v.atOutput t).symm)
    (Eventually.of_forall fun R t ↦ ((g R).atOutput t).trans (u.atOutput t).symm)
    (Eventually.of_forall fun R t ↦ ((g R).atInput t).trans (v.atInput t).symm)
  filter_upwards [he] with t ht
  rw [continuation_polygonClass_eq_signedSquareClass (g t),continuation_polygonClass_eq_signedSquareClass u,
    continuation_polygonClass_eq_signedSquareClass v]
  exact ht (g t).atLower (g t).atUpper


end JainFirst.Unconditional.CompactChainMaps
