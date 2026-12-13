module

public import JainFirst.Unconditional.HomotopyEndBreakingPreglue.Main
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingPaper
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceSelected
public import JainFirst.Unconditional.MovingEndFrames.Family

/-! The strip bounds at the original autonomous and moving members of the retained homotopy. -/


@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology MeasureTheory Metric
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 14500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option Elab.async false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingEndMembersTraceAtlas : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingEndMembersTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)
open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "S₀" => Floer.closedStrip
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Track" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)
local notation "High" => (upperBrane edge hR s).support
local notation "Chord" d:max => HamiltonianChord Datum (Track d chordStart) High
local notation "Low" d:max T:max => lowerTrack G edge hRef Up hUp WB a d T
local notation "Lo" d:max => lowerEmbedding G φ edge P₀ (profile_smooth WB d 0 chordStart)
local notation "Hi" => upperEmbedding edge hR s
local notation "mid" => stripTransportMidpoint

variable {forward : Bool}
  (Kplus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bplus bminus : HilbertParameters) (T₀ δ : ℝ) (c : HilbertParameters × HilbertParameters)

local notation "Data" T:max => translatedData Kplus.family Kminus.family bplus bminus T c
local notation "Moving" i:max o:max => ContinuationStrip (Data T₀) (Low forward T₀)
  (fun _ ↦ High) (i).val (o).val
local notation "Retained" => EndFamilyAt WB forward (Lo forward) Hi K₀ T₀ δ
  Kplus.family Kminus.family bplus bminus c


include Kplus in
theorem autonomous_end_bound (he : edge ∉ s) {x y : Chord forward} (u : Strip Datum x y) :
    ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun w ↦ incl (stripMap u.map w)) S₀ z‖ ≤ B := by
  have hSymp : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)
  have hH := retainedData_hamiltonian_zero hQ W s p b
  let σ₀ : ContDiff ℝ ∞ (WB).outgoingProfile := contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
  let σ₁ : ContDiff ℝ ∞ (WB).incomingProfile := contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
  let Lout := lowerBrane G φ edge P₀ σ₀
  let Lin := lowerBrane G φ edge P₀ σ₁
  let Ub := upperBrane edge hR s
  have : Lout.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold Lout.model ∞ Lout.carrier := lowerBrane_isManifold G φ edge P₀ σ₀
  have : Lin.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  have : IsManifold Lin.model ∞ Lin.carrier := lowerBrane_isManifold G φ edge P₀ σ₁
  have : Ub.model.Boundaryless :=
    inferInstanceAs ((IT).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  have : IsManifold Ub.model ∞ Ub.carrier := upperBrane_isManifold edge hR s
  have hLagOut := lowerBrane_isLagrangian G φ edge P₀ σ₀
  have hLagIn := lowerBrane_isLagrangian G φ edge P₀ σ₁
  have hLagUp := upperBrane_isLagrangian edge hR s
  have htOut : ∀ p q, Lout.embedding p = Ub.embedding q →
      IsCompl (LinearMap.range (mfderiv Lout.model _ Lout.embedding p).toLinearMap)
        (LinearMap.range (mfderiv Ub.model _ Ub.embedding q).toLinearMap) := fun p q hpq ↦
    retained_outgoing_tangent_isCompl G φ edge hR WB hRef Up hUp a (paperEnd hQ) s p q hpq
  have htIn : ∀ p q, Lin.embedding p = Ub.embedding q →
      IsCompl (LinearMap.range (mfderiv Lin.model _ Lin.embedding p).toLinearMap)
        (LinearMap.range (mfderiv Ub.model _ Ub.embedding q).toLinearMap) := fun p q hpq ↦
    retained_incoming_tangent_isCompl G φ edge hR WB hRef Up hUp a (paperEnd hQ) s he p q hpq
  have hStart : Track forward chordStart = if forward then Lout.support else Lin.support :=
    Kplus.lower_negative_collar chordStart (Or.inl rfl)
  have hUout : ∀ {L : Set (CobordismFixedBoundaryAmbient (RD → UnitSphere))} (_ : L = Lout.support)
      {x y : HamiltonianChord (retainedData hQ W p s b) L Ub.support}
      (u : Strip (retainedData hQ W p s b) x y),
      ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B := by
    intro L hL x y u
    exact exists_continuation_fderiv_bound_zeroH hSymp hH hLagOut hLagOut hLagUp htOut htOut
      hL.symm hL.symm rfl
      (JainFirst.Unconditional.ContinuationChordEnds.ofStripData_exactOnStripData _ _)
      (JainFirst.Unconditional.ContinuationChordEnds.ofStripData_exactOnStripData _ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      u.toContinuation x rfl y rfl incl (cobordismFixedBoundary_fullAmbientInclusion RD).contMDiff
  have hUin : ∀ {L : Set (CobordismFixedBoundaryAmbient (RD → UnitSphere))} (_ : L = Lin.support)
      {x y : HamiltonianChord (retainedData hQ W p s b) L Ub.support}
      (u : Strip (retainedData hQ W p s b) x y),
      ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B := by
    intro L hL x y u
    exact exists_continuation_fderiv_bound_zeroH hSymp hH hLagIn hLagIn hLagUp htIn htIn
      hL.symm hL.symm rfl
      (JainFirst.Unconditional.ContinuationChordEnds.ofStripData_exactOnStripData _ _)
      (JainFirst.Unconditional.ContinuationChordEnds.ofStripData_exactOnStripData _ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      u.toContinuation x rfl y rfl incl (cobordismFixedBoundary_fullAmbientInclusion RD).contMDiff
  have hUend : ∀ {L : Set (CobordismFixedBoundaryAmbient (RD → UnitSphere))}
      (_ : L = Lout.support ∨ L = Lin.support)
      {x y : HamiltonianChord (retainedData hQ W p s b) L Ub.support}
      (u : Strip (retainedData hQ W p s b) x y),
      ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B := by
    intro L hL x y u
    rcases hL with h | h
    · exact hUout h u
    · exact hUin h u
  refine hUend ?_ u
  rw [hStart]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem moving_end_bound
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    {x y : Chord forward} (w : Moving x y) :
    ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun q ↦ incl (stripMap w.map q)) S₀ z‖ ≤ B := by
  have hw := movingRelativeContinuation_fullEndJets_of_retainedRates hQ W s p b
    outgoing incoming Kplus Kminus bplus bminus T₀ c w
  obtain ⟨B,_,hB⟩ := global_firstJet_bound_of_continuationStripFullEndJets hw incl (incl).contMDiff
  exact ⟨B,hB⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
