module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHNativePhase
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHAnalyticLoop
public import JainFirst.Pairwise.NativeSelectedContinuationSectionSelectedTangents
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean

/-! Relative Fredholm--Maslov comparison for the literal original finite-H
operators. The normalized packet, actual frames and true end tangent
readbacks produce the analytic loop. The original collared phase evaluates
its degree, with independent necks and the full ordered endpoint paths. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis _root_.JainFirst.Pairwise NativeInterface.V2 Native.StripAnalysis GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
open CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds NativeCylindricalReindex
  NativeCylindricalGraph
open _root_.JainFirst.Unconditional.ContinuationData _root_.JainFirst.Unconditional.CylindricalEndData
  _root_.JainFirst.Unconditional.CylindricalAlignedMembers
open _root_.JainFirst.Unconditional.CylindricalEndData.Boundary
open _root_.JainFirst.Unconditional.ContinuationCollaredMaslov
  _root_.JainFirst.Unconditional.ContinuationActualIndex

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
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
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

variable (W : NativeCylindricalTestWindow hR) (s : Finset E)

local notation "LowerFibre" => compactSupport edge (originalMovedLower G hRef Up hUp axes)
local notation "Low" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.outgoingProfile W) LowerFibre
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Labels" => stripLabels Low High
local notation "Native" => originalCollaredNativeSections G φ edge hRef Up hUp hR W axes s
local notation "Pheight" => originalHeightData hRef Up hUp axes (∅, false)
local notation "hsmooth" => contDiff_cylindricalTestProfile (NativeCylindricalTestWindow.H W)
  (NativeCylindricalTestWindow.C W + 1)
local notation "jlo" => lowerEmbedding G φ edge Pheight hsmooth
local notation "jhi" => upperEmbedding edge hR s
local notation "Ref" => mixedStageCobordismRelativeReference RD
local notation "Track" f:max T:max => lowerTrack G edge hRef Up hUp W axes f T

/-- From the two actual normalized state packets, construct the analytic
loop and identify its degree with the original finite-H collared class.
No relative-loop or target index equality is an input. -/
theorem finiteH_originalCollaredRelativeIndex_of_normalizedStates
    {forward : Bool} (T : Bool → ℝ)
    (D₀ : Bool → ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD))
    {input output : C(ChordInterval,Target)}
    (u : ∀ i, ContinuationStrip (D₀ i) (Track forward (T i)) (fun _ ↦ High) input output)
    (hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate)
    (hStat : ∀ i d t, (u i).map (face d,t) = (u i).map (face d,chordStart))
    (F : ∀ i, CobordismFixedBoundaryAmbientFrame incl
      (finiteHTaperedCenter W forward (T i) (u i).map))
    (hRotation : ∀ i, MovingFrameRotationData
      (finiteHTaperedCenter W forward (T i) (u i).map) (F i))
    (δ : ℝ) (P : Bool → Bool → ℝ → Submodule ℝ Fibre)
    (L : ∀ i, StripW1p δ (P i) 4 →L[ℝ] StripLp (E := Fibre) 4)
    (Q : Bool → Bool → Bool → Submodule ℝ Fibre) (gain : Bool → ℝ)
    (Jmid : Bool → AlmostComplexStructure Fibre)
    (a : ∀ i, FiniteHNormalizedAnalyticPacket δ (P i) (Q i) gain
      (hω.symplecticFormAt ((finiteHTaperedCenter W forward (T i) (u i).map) (mid,mid)))
      (Jmid i) (L i)) :
    let v (i : Bool) := finiteHTaperedCenter W forward (T i) (u i).map
    let lo := lowerBrane G φ edge Pheight (contDiff_movingProfile_at_boundary W forward chordStart)
    let hi := upperBrane edge hR s
    ∀ (hvlo : ∀ i t, v i (t,chordStart) ∈ range jlo)
      (hvhi : ∀ i t, v i (t,chordFinish) ∈ range jhi),
    (∀ i, P i = cobordismFixedBoundaryTracePlanes jlo jhi (v i) (F i).frame (hvlo i) (hvhi i)) →
    (∀ i d side w, w ∈ continuationIndexNormalizedEndPlanes (Q i) gain d side ↔
      (if side = true then hi else lo).TangentAt ((u i).map (face d,chordStart))
        (finiteHPhysicalVerticalFrame W forward (T i) (u i).map (F i) (face d,chordStart) w)) →
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference W (continuous_compactClock forward (T false))
        (continuous_compactClock forward (T true)) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (by rw [compactClock_chordStart,compactClock_chordStart])
        (by rw [compactClock_chordFinish,compactClock_chordFinish])
    (L false).IsFredholm ∧ (L true).IsFredholm ∧
      (L false).index - (L true).index = (Native).maslov BOrig := by
  intro v lo hi hvlo hvhi hPlanes hNorm BOrig
  have hCopies (d : Bool) (t : ChordInterval) :
      (u false).map (face d,t) = (u true).map (face d,t) := by
    cases d
    · exact ((u false).atOutput t).trans ((u true).atOutput t).symm
    · exact ((u false).atInput t).trans ((u true).atInput t).symm
  let B (d side : Bool) : BraneData Model Target := if side = true then
    (cobordismFixedBoundary_embeddingBrane jhi).continuationGaugeImage
      (planarGaugeDiffeomorph W ((1-(chordFinish : ℝ))*compactClock forward (T false) (face d)))
    else (cobordismFixedBoundary_embeddingBrane jlo).continuationGaugeImage
      (planarGaugeDiffeomorph W ((1-(chordStart : ℝ))*compactClock forward (T false) (face d)))
  have hEndClock (d : Bool) : compactClock forward (T false) (face d) =
      NativeCylindricalSelectedComparison.movingBoundaryClock forward chordStart := by
    rw [movingBoundaryClock_chordStart]
    cases d
    · exact compactClock_chordStart forward (T false)
    · exact compactClock_chordFinish forward (T false)
  have hTaper (d : Bool) (t : ChordInterval) :
      (1-(t : ℝ))*compactClock forward (T false) (face d) =
        taperedGaugeClock forward (chordStart,t) := by
    rw [hEndClock]
    rfl
  have hBrane (d side : Bool) : B d side = if side = true then hi else lo := by
    cases side
    · change (cobordismFixedBoundary_embeddingBrane jlo).continuationGaugeImage
        (planarGaugeDiffeomorph W ((1-(chordStart : ℝ))*compactClock forward (T false) (face d))) = lo
      rw [hTaper]
      exact gaugeImage_outgoingLower_eq_movingLower G φ edge Pheight W forward hsmooth chordStart
    · change (cobordismFixedBoundary_embeddingBrane jhi).continuationGaugeImage
        (planarGaugeDiffeomorph W ((1-(chordFinish : ℝ))*compactClock forward (T false) (face d))) = hi
      rw [hTaper]
      exact gaugeImage_upper_eq_upper edge W forward s chordStart
  have hEndTrace (i d side : Bool) (w : Fibre) :
      w ∈ continuationIndexNormalizedEndPlanes (Q i) gain d side ↔
        (B d side).TangentAt ((u i).map (face d,chordStart))
          (finiteHPhysicalVerticalFrame W forward (T i) (u i).map (F i) (face d,chordStart) w) := by
    rw [hBrane]
    exact hNorm i d side w
  obtain ⟨n,e,read,r,hRead,hRound,hRoundEnd,frames,Θ,hFrames,hΘ,hFred₀,hFred₁,hIndex⟩ :=
    finiteH_originalAnalyticLoop_of_normalizedStates W forward T hω (fun i ↦ (u i).map)
      hCopies hStat jlo jhi F hRotation δ P L Q gain Jmid a hEndTrace
  obtain ⟨Γ,hMaslov,hNative⟩ :=
    exists_finiteH_nativePhase_of_originalCollaredPair (G := G) (φ := φ) (edge := edge) (axes := axes)
      W s (T false) (T true) (u false) (u true)
      (F false) (F true) (e false) (e true) (read false) (read true) (r false) (r true)
      (hRead false) (hRead true) (hRound false) (hRound true) (hRoundEnd false) (hRoundEnd true)
      (P false) (P true) (hvlo false) (hvhi false) (hvlo true) (hvhi true) (hPlanes false) (hPlanes true)
  have hDegree : (L false).index - (L true).index = Circle.degree Γ :=
    selectedOrderedEnds_originalWeightedIndex_difference δ (P false) (P true) (L false) (L true)
      (i₀ := (L false).index) (i₁ := (L true).index) rfl rfl
      (isMaximalTotallyReal_realSubspace (n := Fin (n+1)))
      (mixedStageCobordismRelativeReference_isRealForm RD) (e false) (e true) (read false) (read true)
      (frames false) (frames true) (hFrames false) (hFrames true) Θ Γ hIndex hΘ hNative
  exact ⟨hFred₀,hFred₁,hDegree.trans hMaslov.symm⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollaredRelativeIndex_of_normalizedStates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_originalCollaredRelativeIndex_of_normalizedStates

end JainFirst.Unconditional.ContinuationActualIndexAttachment
