module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKNativePhase
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKCollarPrismClosedDifference

/-! The selected native phase reads the unflattened original collared
closed class. The same ordered complete input and output chords and the
same fixed native labels identify this class with the tapered class.
All existing selected-family and geometric trace inputs are retained;
the proof does not choose new frames, change a weight or prove caps. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 Native.StripAnalysis GraphTrace
open CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalGraph
open _root_.JainFirst.Unconditional.ContinuationData _root_.JainFirst.Unconditional.CylindricalEndData
  _root_.JainFirst.Unconditional.CylindricalAlignedMembers
open _root_.JainFirst.Unconditional.CylindricalEndData.Boundary
open _root_.JainFirst.Unconditional.ContinuationCollaredMaslov

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (RD → ℂ))
local notation "Square" => ChordInterval × ChordInterval
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) axes U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR axes U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile WB) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR WB axes s
local notation "Pheight" => originalHeightData hRef Up hUp axes (∅, false)
local notation "hsmooth" => contDiff_cylindricalTestProfile (NativeCylindricalTestWindow.H WB)
  (NativeCylindricalTestWindow.C WB + 1)
local notation "jlo" => lowerEmbedding G φ edge Pheight hsmooth
local notation "jhi" => upperEmbedding edge hR s
local notation "Ref" => mixedStageCobordismRelativeReference RD
local notation "Track" v:max => movingLowerTrack G edge hRef Up hUp WB axes v

/-- Transport the exact native loop and its universal raw-plane readout
from the already verified tapered pair to the original collared pair.
The original ordered endpoints are not replaced by corner values. -/
theorem exists_retainedMovingK_nativePhase_of_originalCollaredPair
    {forward : Bool}
    (K₀ K₁ : Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (a₀ a₁ : HilbertParameters)
    {input : HamiltonianChord Datum ((Track forward) chordFinish) High}
    {output : HamiltonianChord Datum ((Track forward) chordStart) High}
    (u₀ : ContinuationStrip (K₀.family.data a₀) (Track forward) (fun _ ↦ High)
      input.val output.val)
    (u₁ : ContinuationStrip (K₁.family.data a₁) (Track forward) (fun _ ↦ High)
      input.val output.val)
    (F₀ : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter WB forward u₀.map))
    (F₁ : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter WB forward u₁.map))
    {n : ℕ}
    (e₀ e₁ : Fibre ≃L[ℝ] EuclideanSpace ℂ (Fin (n+1)))
    (a b' : EuclideanSpace ℂ (Fin (n+1)) ≃L[ℂ] Raw)
    (r₀ r₁ : Fibre ≃L[ℝ] Raw)
    (hRead₀ : r₀ = e₀.trans (mixedStageCobordismRelativeEndpointRealReadout RD a))
    (hRead₁ : r₁ = e₁.trans (mixedStageCobordismRelativeEndpointRealReadout RD b'))
    (hRound₀ : mixedStageCobordismRelativeRoundReadout RD F₀ r₀)
    (hRound₁ : mixedStageCobordismRelativeRoundReadout RD F₁ r₁)
    (hEnd₀ : ∀ d t, mixedStageCobordismRelativeComplexFrame RD F₀ r₀ hRound₀ (face d,t) =
      mixedStageCobordismRelativeComplexFrame RD F₀ r₀ hRound₀ (face d,mid))
    (hEnd₁ : ∀ d t, mixedStageCobordismRelativeComplexFrame RD F₁ r₁ hRound₁ (face d,t) =
      mixedStageCobordismRelativeComplexFrame RD F₁ r₁ hRound₁ (face d,mid))
    (P₀ P₁ : Bool → ℝ → Submodule ℝ Fibre) :
    let v₀ := planarGaugePullbackCenter WB forward u₀.map
    let v₁ := planarGaugePullbackCenter WB forward u₁.map
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference WB (continuous_movingBoundaryClock forward)
        (continuous_movingBoundaryClock forward) u₀ u₁ LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
    ∀ (hV₀L : ∀ t, v₀ (t,chordStart) ∈ range jlo)
      (hV₀U : ∀ t, v₀ (t,chordFinish) ∈ range jhi)
      (hV₁L : ∀ t, v₁ (t,chordStart) ∈ range jlo)
      (hV₁U : ∀ t, v₁ (t,chordFinish) ∈ range jhi),
    P₀ = cobordismFixedBoundaryTracePlanes jlo jhi v₀ F₀.frame hV₀L hV₀U →
    P₁ = cobordismFixedBoundaryTracePlanes jlo jhi v₁ F₁.frame hV₁L hV₁U →
    ∃ Γ : Path (1 : Circle) 1,
      (Native).maslov BOrig = Circle.degree Γ ∧
      ∀ (x : ℝ) (A B : Bool → Raw ≃L[ℂ] Raw),
        (∀ j, (Ref).map ((A j).toLinearMap.restrictScalars ℝ) =
          (P₀ j x).map (e₀.trans (measuredReadoutRealEquiv a)).toLinearMap) →
        (∀ j, (Ref).map ((B j).toLinearMap.restrictScalars ℝ) =
          (P₁ j x).map (e₁.trans (measuredReadoutRealEquiv b')).toLinearMap) →
        Γ (stripParameter x) =
          relativeComplexFramePhase (fun j _ ↦ A j) (fun j _ ↦ B j) (stripParameter x) := by
  intro v₀ v₁ BOrig hV₀L hV₀U hV₁L hV₁U hP₀ hP₁
  obtain ⟨h₀L, h₀U, h₁L, h₁U, hFaces, Γ, hDegree, hNative⟩ :=
    exists_retainedMovingK_nativePhase_of_originalTaperedPair hQ W s p b
      K₀ K₁ a₀ a₁ u₀ u₁ F₀ F₁ e₀ e₁ a b' r₀ r₁
      hRead₀ hRead₁ hRound₀ hRound₁ hEnd₀ hEnd₁ P₀ P₁
      hV₀L hV₀U hV₁L hV₁U hP₀ hP₁
  obtain ⟨_hKL₀, _hKU₀, _hKL₁, _hKU₁, _hKLeft, _hKRight, hKernel⟩ :=
    selectedOriginalCollaredClosedDifference_eq_tapered WB forward LowerFibre High
      u₀ u₁ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hClass : BOrig =
      closedSignedSquareDifference (X := TopCat.of Target) Labels false true
        v₀ v₁ h₀L h₀U h₁L h₁U (hFaces false) (hFaces true) := hKernel
  exact ⟨Γ, (congrArg ((Native).maslov) hClass).trans hDegree, hNative⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedMovingK_nativePhase_of_originalCollaredPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedMovingK_nativePhase_of_originalCollaredPair

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
