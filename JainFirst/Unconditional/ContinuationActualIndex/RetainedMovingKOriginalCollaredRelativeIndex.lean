module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKOriginalCollaredNativePhase
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedOrderedEndsRelativeIndex
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean

/-! Exact final difference readout for the same selected one-way pair.
The analytic loop certificate is for the identical weighted operators
and original traces; only the separately checked native collared phase
is used to convert its degree. No absolute calibration is a premise. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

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

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- Use the checked original collared phase and a restored analytic loop
on the same raw traces. This is a relative formula for the original
ordered pair, not a separately normalized index of either strip. -/
theorem retainedMovingK_originalCollaredRelativeIndex_of_selectedAnalyticLoop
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
    (P₀ P₁ : Bool → ℝ → Submodule ℝ Fibre)
    (δ : ℝ)
    (L₀ : StripW1p δ P₀ 4 →L[ℝ] StripLp (E := Fibre) 4)
    (L₁ : StripW1p δ P₁ 4 →L[ℝ] StripLp (E := Fibre) 4)
    (hAnalytic : ∃
      (A₀ A₁ : Bool → ChordInterval → EuclideanSpace ℂ (Fin (n+1)) ≃L[ℂ]
        EuclideanSpace ℂ (Fin (n+1))) (Θ : Path (1 : Circle) 1),
      (∀ j s, (realSubspace (Fin (n+1))).map
        ((A₀ j (stripParameter s)).toLinearMap.restrictScalars ℝ) = (P₀ j s).map e₀.toLinearMap) ∧
      (∀ j s, (realSubspace (Fin (n+1))).map
        ((A₁ j (stripParameter s)).toLinearMap.restrictScalars ℝ) = (P₁ j s).map e₁.toLinearMap) ∧
      (∀ t, Θ t = relativeComplexFramePhase A₀ A₁ t) ∧
      L₀.IsFredholm ∧ L₁.IsFredholm ∧ L₀.index - L₁.index = Circle.degree Θ) :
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
    L₀.IsFredholm ∧ L₁.IsFredholm ∧ L₀.index - L₁.index = (Native).maslov BOrig := by
  intro v₀ v₁ BOrig hV₀L hV₀U hV₁L hV₁U hP₀ hP₁
  obtain ⟨A₀,A₁,Θ,hA₀,hA₁,hΘ,hFred₀,hFred₁,hIndex⟩ := hAnalytic
  obtain ⟨Γ,hMaslov,hNative⟩ :=
    exists_retainedMovingK_nativePhase_of_originalCollaredPair hQ W s p b
      K₀ K₁ a₀ a₁ u₀ u₁ F₀ F₁ e₀ e₁ a b' r₀ r₁
      hRead₀ hRead₁ hRound₀ hRound₁ hEnd₀ hEnd₁ P₀ P₁
      hV₀L hV₀U hV₁L hV₁U hP₀ hP₁
  have hDegree : L₀.index - L₁.index = Circle.degree Γ :=
    selectedOrderedEnds_originalWeightedIndex_difference δ P₀ P₁ L₀ L₁
      (i₀ := L₀.index) (i₁ := L₁.index) rfl rfl
      (isMaximalTotallyReal_realSubspace (n := Fin (n+1)))
      (mixedStageCobordismRelativeReference_isRealForm RD) e₀ e₁ a b'
      A₀ A₁ hA₀ hA₁ Θ Γ hIndex hΘ hNative
  exact ⟨hFred₀,hFred₁,hDegree.trans hMaslov.symm⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingK_originalCollaredRelativeIndex_of_selectedAnalyticLoop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingK_originalCollaredRelativeIndex_of_selectedAnalyticLoop

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
