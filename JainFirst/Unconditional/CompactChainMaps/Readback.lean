module

public import JainFirst.Validation.OriginalCompactIsolatedMeasuredEquiv
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactGraph
public import JainFirst.Unconditional.CompactCompositionInverse.Packet
public import JainFirst.Unconditional.CompactChainMaps.Supply
public import JainFirst.Unconditional.CompactPhysicalCollar.Family
public import JainFirst.Unconditional.MovingChainMaps.Rays
public import JainFirst.Unconditional.ContinuationFiniteEnergy.Compact
public import JainFirst.Unconditional.ContinuationSmoothRecovery.Compact
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application

/-! Recover smooth maps of the original compact equation on both collars. -/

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

local instance ccReadbackFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open MovingChainMaps ContinuationFiniteEnergy ContinuationSmoothRecovery CompactPhysicalCollar
  ContinuationBreakingPreglue ContinuationBreakingValueUniqueness ContinuationPhysicalPhase
  ContinuationEquationContinuity JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
  JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
  JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

set_option synthInstance.maxSize 2000

local notation "In" => HamiltonianChord Pp L₀ L₁
local notation "Out" => HamiltonianChord Pm L₀ L₁
local notation "Fib" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (Dart E → Vec3)
local notation "Feat" => (ℝ × CobordismFixedBoundaryFeatures Fib Amb)
local notation "Jet₁" => (Feat × (Point →L[ℝ] Feat))
local notation "Incl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
attribute [local instance] assemblyJetProper

local instance ccReadbackMat : FiniteDimensional ℝ (Fib →L[ℝ] Amb) :=
  ContinuousLinearMap.finiteDimensional
local instance ccReadbackJet : ProperSpace Jet₁ := by
  let _ : FiniteDimensional ℝ Feat := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet₁

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem negative_readback (d : FrameData low high Pm Pp L₀ L₁)
    {i : In} {z o : Out}
    {C : ChordFlowCoordinates Pm L₀ L₁ z.val V}
    {w : Sol i z} {u : Strip Pm z o}
    (T : NegativeCollar (fun _ ↦ low) (fun _ ↦ high) δ C w u)
    (hδ : 0 ≤ δ) : FamilySmoothRecovery T.toBreakingFrameFamily := by
  obtain ⟨hb₀,hb₁,hv,hw,hl,hh,_,_,_,_⟩ := d
  let _ := hv.1
  let _ := hw.1
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hv.2.1.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hw.2.1.isSmoothEmbedding
  intro R hR x hx hzero
  refine ⟨?_,T.toNegativeBreakingFrames.full_boundary R hR hx,
    (T.frames R hR).full_ends x,(T.frames R hR).full_chord_limits x⟩
  apply (T.frames R hR).zero_smooth_closedStrip_fixed hδ hx hzero (hσ).isNondegenerate j₀ j₁
  · simpa only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding] using hv.2.1
  · simpa only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding] using hw.2.1
  · intro _
    simpa only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support] using hl.symm
  · intro _
    simpa only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support] using hh.symm

theorem positive_readback (d : FrameData low high Pm Pp L₀ L₁)
    {o : Out} {z i : In}
    {C : ChordFlowCoordinates Pp L₀ L₁ z.val V}
    {w : Sol z o} {u : Strip Pp i z}
    (T : PositiveCollar (fun _ ↦ low) (fun _ ↦ high) δ C w u)
    (hδ : 0 ≤ δ) : FamilySmoothRecovery T.toBreakingFrameFamily := by
  obtain ⟨hb₀,hb₁,hv,hw,hl,hh,_,_,_,_⟩ := d
  let _ := hv.1
  let _ := hw.1
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hv.2.1.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hw.2.1.isSmoothEmbedding
  intro R hR x hx hzero
  refine ⟨?_,T.toPositiveBreakingFrames.full_boundary R hR hx,
    (T.frames R hR).full_ends x,(T.frames R hR).full_chord_limits x⟩
  apply (T.frames R hR).zero_smooth_closedStrip_fixed hδ hx hzero (hσ).isNondegenerate j₀ j₁
  · simpa only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding] using hv.2.1
  · simpa only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding] using hw.2.1
  · intro _
    simpa only [j₀,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support] using hl.symm
  · intro _
    simpa only [j₁,SmoothEmbedding.coe_ofIsSmoothEmbedding,BraneData.support] using hh.symm


end JainFirst.Unconditional.CompactChainMaps
