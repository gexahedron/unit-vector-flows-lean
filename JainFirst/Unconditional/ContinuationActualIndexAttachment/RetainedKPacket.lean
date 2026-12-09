module

public import JainFirst.Unconditional.ContinuationActualIndex.SelectedMovingPacketSignedSpectra
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState
public import JainFirst.Unconditional.ContinuationActualIndex.ActualBufferedRetainedContinuationEndJetWitnesses
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation

/-!
# Original packet input for the one-way state and trace reduction

The published original packet supplies the actual positive weight, the two
signed spectral realizations, and full endpoint jets. The conclusion retains
the computed smooth trace projections and their physical end-plane readbacks
on the original state operator. These are the data needed by the original
collared relative-index comparison; no index or loop identity is supplied.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 GraphTrace
  NativeCylindricalReindex NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeCylindricalCommonWeightPicker
  JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "PacketTarget" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "PacketModel" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "PacketFibre" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "packetIncl" => cobordismFixedBoundary_fullAmbientInclusion
local notation "edgeCoord" tag:max => ite (tag = true) (1 : ℝ) 0

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E Z : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local instance originalPacketKTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance originalPacketKTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

/-- The original selected packet supplies the signed gaps and full end jets at
its unchanged weight. The state-index conclusion is for the supplied original
operator, on the original lower and upper embeddings and the same moving
frame. The physical tube and its Lagrangian/trace readouts remain inputs. -/
theorem retainedK_normalizedState_of_originalPacketWeight
    (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (H : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
    {δ : ℝ} (hPacket : OriginalPacketCylindricalWeight hQ W ordinaryAxes H aL δ)
    (he : edge ∉ s) {forward : Bool}
    (K : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR (WB W) s a
      (retainedData hQ W p s b) forward)
    (a₀ : HilbertParameters)
    {input : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) (WB W) a forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord (retainedData hQ W p s b)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) (WB W) a forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data a₀)
      (movingLowerTrack G edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) (WB W) a forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
    (hω : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsNondegenerate)
    (F : CobordismFixedBoundaryAmbientFrame (packetIncl (RemainingDart edge))
      (planarGaugePullbackCenter (WB W) forward u.map))
    (hRotation : MovingFrameRotationData (planarGaugePullbackCenter (WB W) forward u.map) F)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    {planes : Bool → ℝ → Submodule ℝ (PacketFibre (RemainingDart edge))}
    (S : SpatialStripTube (PacketModel (RemainingDart edge)) (M := PacketTarget (RemainingDart edge)) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := PacketFibre (RemainingDart edge)) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := PacketFibre (RemainingDart edge)) 4}
    (C : JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients
      (Z := Z) S K.family a₀ Ψ L) :
    let P := originalHeightData (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a (∅, false)
    let σ₀ : ContDiff ℝ ∞ (WB W).outgoingProfile := contDiff_cylindricalTestProfile (WB W).H ((WB W).C + 1)
    let j₀ := lowerEmbedding G φ edge P σ₀
    let j₁ := upperEmbedding edge hR s
    let v := planarGaugePullbackCenter (WB W) forward u.map
    let χ := compactContinuationPhysicalFeature forward c
      (cobordismFixedBoundaryFeature (packetIncl (RemainingDart edge)) v F.matrix)
    let B (η : ChordInterval) (side : Bool) :
        BraneData (PacketModel (RemainingDart edge)) (PacketTarget (RemainingDart edge)) :=
      if side = true then (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        (planarGaugeDiffeomorph (WB W) (taperedGaugeClock forward (η,chordFinish)))
      else (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
        (planarGaugeDiffeomorph (WB W) (taperedGaugeClock forward (η,chordStart)))
    ∀ (T : CobordismFixedBoundaryCompactTube (packetIncl (RemainingDart edge)) j₀ j₁ v F.matrix),
    S.radius ≤ T.radius →
    (∀ η w, S.compactTube (η,w) =
      planarGaugeMotion (WB W) (taperedGaugeClock forward η) (T.tube (η,w))) →
    ∀ (hv₀ : ∀ t, v (t,chordStart) ∈ range j₀) (hv₁ : ∀ t, v (t,chordFinish) ∈ range j₁),
    planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁ →
    (∀ η side, hω.IsLagrangianEmbedding (B η side).model (B η side).embedding) →
    (∀ side t, stripMap (S.map 0) (t,edgeCoord side) ∈ (B (stripParameter t) side).support) →
    (∀ side t w, S.frame 0 (t,edgeCoord side) w ∈ planes side t ↔
      (B (stripParameter t) side).TangentAt (stripMap (S.map 0) (t,edgeCoord side)) w) →
    let x (d : Bool) := u.map (ite (d = true) chordFinish chordStart,chordStart)
    let κ (d : Bool) := movingBoundaryClock forward (ite (d = true) chordFinish chordStart)
    let gain (d : Bool) := κ d * selectedPlanarProfileDerivative (WB W)
      (planarGaugeMotion (WB W) (-κ d) (x d)).1.1
    let p₀ : ChordInterval × ChordInterval := (stripTransportMidpoint,stripTransportMidpoint)
    let J₀ := ((ContinuationData.ofStripData (retainedData hQ W p s b)).targetStructure (χ p₀).1
      (u.map p₀)).transport
      (retainedMovingPhysicalVerticalFrame (WB W) forward u.map F p₀).symm.toLinearEquiv
    ∃ Qend : Bool → Bool → Submodule ℝ (PacketFibre (RemainingDart edge)),
      Nonempty (FiniteHNormalizedAnalyticPacket δ planes Qend gain
        (hω.symplecticFormAt (v p₀)) J₀ L) ∧
      ∀ d side w, w ∈ continuationIndexNormalizedEndPlanes Qend gain d side ↔
        (B (ite (d = true) chordFinish chordStart) side).TangentAt (x d)
          (retainedMovingPhysicalVerticalFrame (WB W) forward u.map F
            (ite (d = true) chordFinish chordStart,chordStart) w) := by
  intro P σ₀ j₀ j₁ v χ B T hrT hTube hv₀ hv₁ hPlanes hBraneLag hSupport hTrace
  obtain ⟨g,_hOut,_hIn,hChord,gap,hWeight,hSpectra⟩ :=
    exists_selectedMoving_signedSpectra_of_originalPacketWeight hQ W s p b ordinaryAxes H aL hPacket he K a₀ u
  obtain ⟨_,_,_,_,_,hOutgoing,hIncoming,_,_,_,_⟩ := hPacket
  obtain ⟨rp,rn,hrp,hrn,hδp,hδn,hp,hn,_,_⟩ :=
    actualBufferedRetainedContinuationEndJetWitnesses hQ W s p b (hOutgoing s) (hIncoming s he) K a₀ u
  have hEnd : ContinuationStripFullEndJets u δ :=
    ⟨rp,rn,hrp,hrn,hδp,hδn,hp,hn,continuationGlobalClosedStripJets_of_twoEnds u
      input.property.2.2.1 output.property.2.2.1 hrp hrn hp hn⟩
  exact retainedK_normalizedState_of_originalSelectedSpectra (j₀ := j₀) (j₁ := j₁)
    hR (WB W) forward (retainedData hQ W p s b) K.family hω
    (retainedData_hamiltonian_zero hQ W s p b) a₀ u F hRotation T c hc hEnd S C hrT hTube
    hv₀ hv₁ hPlanes hBraneLag hSupport hTrace g hChord gap hWeight hSpectra

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalPacketWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedK_normalizedState_of_originalPacketWeight

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
