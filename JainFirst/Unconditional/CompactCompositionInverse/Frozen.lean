module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Physical first jets for two data that agree at shifted source points. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance exteriorFrozenFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance exteriorFrozenJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance exteriorFrozenJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))
local notation "Jet" => E × E × E
variable {P : Bool → ℝ → Submodule ℝ E} (S : SpatialStripTube I (M := M) δ P)

def referenceJet (D : ContinuationData form) (z : Point) : (E × E × E) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)) +
    (S.continuationPrincipalInFrame D z 0).comp
      ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))) +
    (fderiv ℝ (S.continuationZerothResidualInFrame D z) 0).comp (ContinuousLinearMap.fst ℝ E (E × E))

private theorem frozen_zeroth {D DH : ContinuationData form} {z z' : Point}
    (hd : AgreesAt DH D z z') (v : E) :
    S.pairZerothResidualInFrame (pointFrozenStripData D z') z v =
      S.continuationZerothResidualInFrame DH z v := by
  classical
  by_cases hv : v ∈ ball 0 S.radius
  · simp only [SpatialStripTube.pairZerothResidualInFrame,
      SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hv,
      pointFrozenStripData_structure, pointFrozenStripData_hamiltonian, hd.1,hd.2]
  · simp only [SpatialStripTube.pairZerothResidualInFrame,
      SpatialStripTube.continuationZerothResidualInFrame, dite_eq_right hv]

private theorem frozen_jet {D DH : ContinuationData form} {z z' : Point}
    (hd : AgreesAt DH D z z') (j : E × E × E) :
    referenceJet S DH z j =
      S.shiftedPairFirstJet (pointFrozenStripData D z') (fun _ : Point ↦ (0 : E)) z j := by
  have hp : S.pairPrincipalInFrame (pointFrozenStripData D z') z 0 =
      S.continuationPrincipalInFrame DH z 0 := by
    classical
    simp only [SpatialStripTube.pairPrincipalInFrame, SpatialStripTube.continuationPrincipalInFrame,
      dite_eq_left (mem_ball_self S.radius_pos), pointFrozenStripData_structure,hd.2]
  have hz : S.pairZerothResidualInFrame (pointFrozenStripData D z') z =
      S.continuationZerothResidualInFrame DH z := funext (frozen_zeroth S hd)
  have he : S.shiftedPairResidual (fun _ : Point ↦ (0 : E)) (pointFrozenStripData D z') z =
      S.continuationZerothResidualInFrame DH z := by
    funext x
    simp only [SpatialStripTube.shiftedPairResidual,fderivWithin_const_apply,
      zero_apply,map_zero,zero_add,hz]
  rw [SpatialStripTube.shiftedPairFirstJet,hp,he]
  rfl

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
