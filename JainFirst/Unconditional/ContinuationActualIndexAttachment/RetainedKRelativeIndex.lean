module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKOriginalCollaredRelativeIndex

/-!
# Relative Maslov index of the original one-way continuation state operators

For two original continuation strips with the same complete ordered endpoints,
the actual packet constructs the signed spectra and full end jets at the
original positive weight. We retain the derived trace projections, construct
the common measured end coordinates and compute the analytic relative loop.
Its degree is then identified with the Maslov character of the literal
original collared signed difference.

The final theorem has no Fredholm, index, spectral-gap, end-jet, projection,
analytic-loop or Maslov-equality premise. The original tube, rotation and
physical boundary/trace certificates remain explicit. They refer to the same
original state derivative and are not replaced by a separately selected chart.
This is the relative formula used in the paper, not an absolute grading of an
open strip class.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace Native.StripAnalysis
open NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
open JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCollaredMaslov

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {V E Z : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (RD → ℂ))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Square" => ChordInterval × ChordInterval
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "edgeCoord" d:max => ite (d = true) (1 : ℝ) 0
local notation "mid" => stripTransportMidpoint
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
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
local notation "Track" v:max => movingLowerTrack G edge hRef Up hUp WB axes v

/-- Compute the original relative Fredholm--Maslov identity for the same
two one-way state blocks at the original packet weight. The physical tube
certificates are explicit; the complete analytic index comparison and
identification with the actual collared class are conclusions. -/
theorem retainedK_originalCollaredRelativeIndex_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Bool → Family G φ edge hRef Up hUp hR WB s axes Datum forward)
    (a₀ : Bool → HilbertParameters)
    {input : HamiltonianChord Datum ((Track forward) chordFinish) High}
    {output : HamiltonianChord Datum ((Track forward) chordStart) High}
    (u : ∀ i, ContinuationStrip ((K i).family.data (a₀ i))
      (Track forward) (fun _ ↦ High) input.val output.val)
    (hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsNondegenerate)
    (F : ∀ i, CobordismFixedBoundaryAmbientFrame incl
      (planarGaugePullbackCenter WB forward (u i).map))
    (hRotation : ∀ i, MovingFrameRotationData
      (planarGaugePullbackCenter WB forward (u i).map) (F i))
    (c : C(ChordInterval,ℝ))
    (hc : ∀ r, c (stripParameter r) = continuationBoundedLength 1 r)
    (planes : Bool → Bool → ℝ → Submodule ℝ Fibre)
    (S : ∀ i, SpatialStripTube Model (M := Target) δ (planes i))
    (Ψ : ∀ i, StripW1p δ (planes i) 4 × HilbertParameters → StripLp (E := Fibre) 4)
    (L : ∀ i, StripW1p δ (planes i) 4 →L[ℝ] StripLp (E := Fibre) 4)
    (C : ∀ i, JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients
      (Z := Z) (S i) (K i).family (a₀ i) (Ψ i) (L i)) :
    let Pheight := originalHeightData hRef Up hUp axes (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile :=
      contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
    let jlo := lowerEmbedding G φ edge Pheight σ₀
    let jhi := upperEmbedding edge hR s
    let v (i : Bool) := planarGaugePullbackCenter WB forward (u i).map
    let B (η : ChordInterval) (side : Bool) : BraneData Model Target :=
      if side = true then (cobordismFixedBoundary_embeddingBrane jhi).continuationGaugeImage
        (planarGaugeDiffeomorph WB (taperedGaugeClock forward (η,chordFinish)))
      else (cobordismFixedBoundary_embeddingBrane jlo).continuationGaugeImage
        (planarGaugeDiffeomorph WB (taperedGaugeClock forward (η,chordStart)))
    ∀ (T : ∀ i, CobordismFixedBoundaryCompactTube incl jlo jhi (v i) (F i).matrix),
    (∀ i, (S i).radius ≤ (T i).radius) →
    (∀ i η w, (S i).compactTube (η,w) =
      planarGaugeMotion WB (taperedGaugeClock forward η) ((T i).tube (η,w))) →
    ∀ (hvlo : ∀ i t, v i (t,chordStart) ∈ range jlo)
      (hvhi : ∀ i t, v i (t,chordFinish) ∈ range jhi),
    (∀ i, planes i = cobordismFixedBoundaryTracePlanes jlo jhi (v i) (F i).frame (hvlo i) (hvhi i)) →
    (∀ η side, hω.IsLagrangianEmbedding (B η side).model (B η side).embedding) →
    (∀ i side t, stripMap ((S i).map 0) (t,edgeCoord side) ∈ (B (stripParameter t) side).support) →
    (∀ i side t w, (S i).frame 0 (t,edgeCoord side) w ∈ planes i side t ↔
      (B (stripParameter t) side).TangentAt (stripMap ((S i).map 0) (t,edgeCoord side)) w) →
    let BOrig : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker :=
      actualCollaredClosedDifference WB (continuous_movingBoundaryClock forward)
        (continuous_movingBoundaryClock forward) (u false) (u true) LowerFibre High
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) rfl rfl
    (L false).IsFredholm ∧ (L true).IsFredholm ∧
      (L false).index - (L true).index = (Native).maslov BOrig := by
  intro Pheight σ₀ jlo jhi v B T hRadius hTube hvlo hvhi hPlanes hBraneLag hSupport hTrace BOrig
  have hCopies (d : Bool) (t : ChordInterval) :
      (u false).map (face d,t) = (u true).map (face d,t) := by
    cases d
    · exact ((u false).atOutput t).trans ((u true).atOutput t).symm
    · exact ((u false).atInput t).trans ((u true).atInput t).symm
  have hStat (i d : Bool) (t : ChordInterval) :
      (u i).map (face d,t) = (u i).map (face d,chordStart) := by
    cases d
    · exact ((u i).atOutput t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian Datum
          (retainedData_hamiltonian_zero hQ W s p b) output t).trans ((u i).atOutput chordStart).symm)
    · exact ((u i).atInput t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian Datum
          (retainedData_hamiltonian_zero hQ W s p b) input t).trans ((u i).atInput chordStart).symm)
  let x (i d : Bool) := (u i).map (face d,chordStart)
  let κ (d : Bool) := movingBoundaryClock forward (face d)
  let gain (i d : Bool) := κ d * selectedPlanarProfileDerivative WB
    (planarGaugeMotion WB (-κ d) (x i d)).1.1
  have hGain (i : Bool) : gain i = gain false := by
    funext d
    cases i
    · rfl
    · dsimp only [gain,x]
      rw [← hCopies d chordStart]
  let χ (i : Bool) := compactContinuationPhysicalFeature forward c
    (cobordismFixedBoundaryFeature incl (v i) (F i).matrix)
  let Jmid (i : Bool) := ((ContinuationData.ofStripData Datum).targetStructure
      (χ i (mid,mid)).1 ((u i).map (mid,mid))).transport
    (retainedMovingPhysicalVerticalFrame WB forward (u i).map (F i) (mid,mid)).symm.toLinearEquiv
  have hPackets (i : Bool) : ∃ Qend : Bool → Bool → Submodule ℝ Fibre,
      Nonempty (FiniteHNormalizedAnalyticPacket δ (planes i) Qend (gain false)
        (hω.symplecticFormAt (v i (mid,mid))) (Jmid i) (L i)) ∧
      ∀ d side w, w ∈ continuationIndexNormalizedEndPlanes Qend (gain false) d side ↔
        (B (face d) side).TangentAt (x i d)
          (retainedMovingPhysicalVerticalFrame WB forward (u i).map (F i) (face d,chordStart) w) := by
    have h := retainedK_normalizedState_of_originalPacketWeight hQ W s p b
      ordinaryAxes H aL hPacket he (K i) (a₀ i) (u i) hω (F i) (hRotation i)
      c hc (S i) (C i) (T i) (hRadius i) (hTube i) (hvlo i) (hvhi i)
      (hPlanes i) hBraneLag (hSupport i) (hTrace i)
    change ∃ Qend : Bool → Bool → Submodule ℝ Fibre,
      Nonempty (FiniteHNormalizedAnalyticPacket δ (planes i) Qend (gain i)
        (hω.symplecticFormAt (v i (mid,mid))) (Jmid i) (L i)) ∧
      ∀ d side w, w ∈ continuationIndexNormalizedEndPlanes Qend (gain i) d side ↔
        (B (face d) side).TangentAt (x i d)
          (retainedMovingPhysicalVerticalFrame WB forward (u i).map (F i) (face d,chordStart) w) at h
    simpa only [hGain i] using h
  choose Qend packet hEnd using hPackets
  let A (i : Bool) := Classical.choice (packet i)
  obtain ⟨n,e,read,r,hRead,hRound,hRoundEnd,frames,Θ,hFrames,hΘ,hFred₀,hFred₁,hIndex⟩ :=
    retainedK_originalAnalyticLoop_of_normalizedStates WB forward hω (fun i ↦ (u i).map)
      hCopies hStat jlo jhi F hRotation δ planes L Qend (gain false) Jmid A hEnd
  apply retainedMovingK_originalCollaredRelativeIndex_of_selectedAnalyticLoop hQ W s p b
    (K false) (K true) (a₀ false) (a₀ true) (u false) (u true) (F false) (F true)
    (e false) (e true) (read false) (read true) (r false) (r true)
    (hRead false) (hRead true) (hRound false) (hRound true) (hRoundEnd false) (hRoundEnd true)
    (planes false) (planes true) δ (L false) (L true)
    ⟨frames false,frames true,Θ,hFrames false,hFrames true,hΘ,hFred₀,hFred₁,hIndex⟩
    (hvlo false) (hvhi false) (hvlo true) (hvhi true) (hPlanes false) (hPlanes true)

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalCollaredRelativeIndex_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedK_originalCollaredRelativeIndex_of_originalPacketWeight

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
