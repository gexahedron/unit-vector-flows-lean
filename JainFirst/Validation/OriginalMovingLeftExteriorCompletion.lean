module

public import JainFirst.Unconditional.ContinuationChordMatching.Complete
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces

/-!
# Actual left retained endpoint completion, without a new reference

PRIVATE SOURCE ONLY. Compiler and the literal Std3 guard are UNRUN.
Public pin: 557c6f5fc494642d39a54537dd11316f742d1754.

This is the original-holder completion body specialized to the left
exterior label Lret chordStart. The same hQ, W, stage, p,b and direction
are retained. Depending on direction, this physical label is incoming or
outgoing; both original endpoint-regime certificates are derived, not
renamed. The required edge-not-in-stage premise is kept.

This root only supplies the public LimitLevelsComplete receiver for
the exact endpoint. It extracts no map, chooses no full path and does
not claim that a prelimit source is autonomous.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Private.OriginalMovingLeftExteriorCompletion

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.Unconditional.ContinuationHomotopySmallEnergy
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper axes Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR axes Uref Q)
  (W : NativeCylindricalTestWindow hR) (stage : Finset E) (p b : HilbertParameters)
  {direction : Bool}

local notation "R2" => ℝ × ℝ
local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "form" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p stage b
local notation "Lret" => movingLowerTrack G edge hRef upper hUpper WB axes direction
local notation "Uret" => (upperBrane edge hR stage).support
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper axes))



local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold 𝓘(ℝ,(ℝ × ℝ) × ℝ) ∞ (GraphTrace.cylindricalTrace hR) :=
  GraphTrace.cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The actual left retained endpoint supplies the public full-chord
completion theorem. This is not an A-image or newly chosen reference. -/
theorem actual_left_retained_limit_levels_complete
    (he : edge ∉ stage) :
    LimitLevelsComplete (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret chordStart) (fun _ ↦ Uret) Aret Aret
      (Lret chordStart) Uret (Lret chordStart) Uret := by
  let Physical := originalHeightData hRef upper hUpper axes
  let Lout := lowerBrane G φ edge (Physical (∅,false))
    (contDiff_cylindricalTestProfile (WB).H ((WB).C+1))
  let Lin := lowerBrane G φ edge (Physical (∅,false))
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C-2))
  have hω : form.IsSymplectic :=
    cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)
  have hH := retainedData_hamiltonian_zero hQ W stage p b
  have hEnd (i : Finset E × Bool) :
      NondegenerateChordEndpoints (I₀ := nativeVertexModel V) (I₁ := nativeStageModel i.1)
        (Physical i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i) := by
    have h := (hQ 0 i).2.2.2.2.2.1
    rw [(hQ 0 i).2.2.2.2.1] at h
    exact h
  let _ : Lout.model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : IsManifold Lout.model ∞ Lout.carrier := lowerBrane_isManifold G φ edge _ _
  let _ : Lin.model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : IsManifold Lin.model ∞ Lin.carrier := lowerBrane_isManifold G φ edge _ _
  let _ : (upperBrane edge hR stage).model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod
      (nativeStageModel (remainingActive edge stage))).Boundaryless
  let _ : IsManifold (upperBrane edge hR stage).model ∞
      (upperBrane edge hR stage).carrier := upperBrane_isManifold edge hR stage
  let ι := cobordismFixedBoundary_fullAmbientInclusion RD
  have hι := ι.toContMDiffMap.contMDiff
  have hιe := ι.isSmoothEmbedding_toFun.isEmbedding
  have regOut := cylindricalEdgeOutgoing_endpointRegime G φ edge hRef upper hUpper hR
    WB axes hEnd Aret hH stage
  have regIn := cylindricalEdgeIncoming_endpointRegime G φ edge hRef upper hUpper hR
    WB axes hEnd Aret hH stage he
  have cOut := cylindricalLowerBrane_support_isClosed G φ edge (Physical (∅,false))
    (contDiff_cylindricalTestProfile (WB).H ((WB).C+1))
  have cIn := cylindricalLowerBrane_support_isClosed G φ edge (Physical (∅,false))
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C-2))
  have cUp := cylindricalUpperBrane_support_isClosed edge hR stage
  have hIn : Lin.support = cobordismFixedBoundaryLower (WB).incomingProfile
      (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) :=
    lowerBrane_support G φ edge (Physical (∅,false))
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C-2))
  have hOut : Lout.support = cobordismFixedBoundaryLower (WB).outgoingProfile
      (compactSupport edge (originalMovedLower G hRef upper hUpper axes)) :=
    lowerBrane_support G φ edge (Physical (∅,false))
      (contDiff_cylindricalTestProfile (WB).H ((WB).C+1))
  have hLower : Lret chordStart = if false = direction then Lin.support else Lout.support := by
    change Lret (if false then chordFinish else chordStart) = _
    rw [retained_cylindrical_tail_lower_eq G edge hRef upper hUpper WB axes direction false]
    split_ifs
    · exact hIn.symm
    · exact hOut.symm
  rw [hLower]
  split_ifs
  · exact limitLevelsComplete_autonomous hω hι hιe regIn cIn cUp rfl rfl
  · exact limitLevelsComplete_autonomous hω hι hιe regOut cOut cUp rfl rfl


end JainFirst.Private.OriginalMovingLeftExteriorCompletion

/-- info: 'JainFirst.Private.OriginalMovingLeftExteriorCompletion.actual_left_retained_limit_levels_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingLeftExteriorCompletion.actual_left_retained_limit_levels_complete
