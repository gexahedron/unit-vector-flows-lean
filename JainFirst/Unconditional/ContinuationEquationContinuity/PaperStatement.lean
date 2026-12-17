module

public import JainFirst.Unconditional.ContinuationEquationContinuity.CompactClass
public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingClass
public import JainFirst.Unconditional.ContinuationBreakingFrames.Admissible

/-!
# Continuity for every original paper breaking problem

The match below copies every original datum, track, brane, coordinate, end path,
family member and weight of `PaperAdmissibleFrames`. Each matched breaking now
selects a single member of the same original admissible frame type, with actual
original-weight source gauges and the full local native/C1 equation conclusion
at every base neck. The forgetful theorem checks the nine original branches.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Point" => ℝ × ℝ

section Paper

open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalEdgeFirst
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.CylindricalGraphFredholm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "D" => Dart E
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "CFibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "CAmb" => (D → Vec3)
local notation "CFeature" => (ℝ × CobordismFixedBoundaryFeatures CFibre CAmb)
local notation "CJet" => (CFeature × (Point →L[ℝ] CFeature))
local notation "CIncl" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "RD" => RemainingDart edge
local notation "MFibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (RD → EuclideanSpace ℝ (Fin 2)))
local notation "MAmb" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "MFeatureBase" => CobordismFixedBoundaryFeatures MFibre MAmb
local notation "MFeature" => (Point × (ℝ × MFeatureBase))
local notation "MJet" => (MFeature × (Point →L[ℝ] MFeature))
local notation "MIncl" => cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)

-- the instances of the statement (Interfaces.lean), reused so that the types agree syntactically
attribute [local instance] compactFramesJetProper movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold

/-- The full local native/C1 equation contract for every original paper
breaking, with one original admissible family chosen before the base neck. -/
def PaperContinuousFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) : Prop :=
  match problem with
  | .ordinary Pm Pp s Kf => ∀ b,
      CompactContinuousFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ edgeStage s) (fun _ ↦ B₀) (fun _ ↦ nativeStageBrane s) δ (Pm.data s) (Pp.data s)
        G.vertexConstraint (edgeStage s) G.vertexConstraint (edgeStage s)
        (stageCoordinates G φ Pm s) (stageCoordinates G φ Pp s)
  | .compactPhysical i Kf => ∀ b,
      CompactContinuousFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ B₀) (fun _ ↦ Y i) δ (Physical i) (Physical i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
        (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
        (cylCompactCoordinates G φ hR small edge _ i (paperEnd hQ i))
  | .compactFinal i Kf => ∀ b,
      CompactContinuousFramesOf (Kf.family.data b)
        (fun _ ↦ chordFinalLower (Physical i) G.vertexConstraint) (fun _ ↦ (Y i).support)
        (fun _ ↦ ContinuationWeight.chordFinalLowerBrane (Physical i) B₀) (fun _ ↦ Y i) δ
        (originalFinalData hRef Up hUp a i) (originalFinalData hRef Up hUp a i)
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support
        (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
        (cylFinalCoordinates G φ hR small edge _ _ rfl i (paperEnd hQ i))
  | .ordinaryToIncoming Pord s Kf => ∀ b,
      CompactContinuousFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Pord.data s) (Physical (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
        (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
  | .incomingToOrdinary Pord s Kf => ∀ b,
      CompactContinuousFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Physical (s, false)) (Pord.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (cylCompactCoordinates G φ hR small edge _ (s, false) (paperEnd hQ (s, false)))
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
  | .selectedCompact pminus pplus i Kf => ∀ b,
      CompactContinuousFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y i).support) (fun _ ↦ B₀) (fun _ ↦ Y i) δ (Q.data pminus i) (Q.data pplus i)
        G.vertexConstraint (Y i).support G.vertexConstraint (Y i).support
        (cylCompactCoordinates G φ hR small edge _ i (hQ pminus i).2.2.2.2.2.1)
        (cylCompactCoordinates G φ hR small edge _ i (hQ pplus i).2.2.2.2.2.1)
  | .ordinaryToSelectedIncoming Pord s p Kf => ∀ b,
      CompactContinuousFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Pord.data s) (Q.data p (s, false))
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
        (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
  | .selectedIncomingToOrdinary Pord s p Kf => ∀ b,
      CompactContinuousFramesOf (Kf.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (Y (s, false)).support) (fun _ ↦ B₀) (fun _ ↦ Y (s, false)) δ
        (Q.data p (s, false)) (Pord.data s)
        G.vertexConstraint (Y (s, false)).support G.vertexConstraint (Y (s, false)).support
        (cylCompactCoordinates G φ hR small edge _ (s, false) (hQ p (s, false)).2.2.2.2.2.1)
        (stageCoordinatesOn G φ Pord s
          (NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s).symm)
  | .selectedMoving s he p bCyl forward Kf => ∀ c,
      MovingContinuousFramesOf WB forward (Kf.family.data c)
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward)
        (fun _ ↦ (upperBrane edge hR s).support)
        (regularityMovingLowerBrane (G := G) (φ := φ) (edge := edge) (a := a) hRef Up hUp WB forward)
        (regularityMovingUpperBrane (edge := edge) WB s forward) δ
        (retainedData hQ W p s bCyl) (retainedData hQ W p s bCyl)
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
          chordStart) (upperBrane edge hR s).support
        (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward
          chordFinish) (upperBrane edge hR s).support
        (movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ) _
          (retainedData_hamiltonian_zero hQ W s p bCyl) s he forward chordStart (!forward)
          (track_start_eq G φ edge hR hRef Up hUp WB a forward Kf.lower_negative_collar))
        (movingCollarCoordinates G φ edge hR hRef Up hUp WB a (paperEnd hQ) _
          (retainedData_hamiltonian_zero hQ W s p bCyl) s he forward chordFinish forward
          (track_finish_eq G φ edge hR hRef Up hUp WB a forward Kf.lower_positive_collar))

/-- Forgetting continuity preserves all original admissible data, branch
by branch, without changing the selected continuation problem or weight. -/
theorem PaperContinuousFrames.toAdmissible (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) (δ : ℝ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL)
    (h : PaperContinuousFrames hQ W ordinaryAxes F aL δ problem) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ problem := by
  cases problem with
  | ordinary Pm Pp s Kf => exact fun b ↦ (h b).toAdmissible
  | compactPhysical i Kf => exact fun b ↦ (h b).toAdmissible
  | compactFinal i Kf => exact fun b ↦ (h b).toAdmissible
  | ordinaryToIncoming Pord s Kf => exact fun b ↦ (h b).toAdmissible
  | incomingToOrdinary Pord s Kf => exact fun b ↦ (h b).toAdmissible
  | selectedCompact pminus pplus i Kf => exact fun b ↦ (h b).toAdmissible
  | ordinaryToSelectedIncoming Pord s p Kf => exact fun b ↦ (h b).toAdmissible
  | selectedIncomingToOrdinary Pord s p Kf => exact fun b ↦ (h b).toAdmissible
  | selectedMoving s he p bCyl forward Kf => exact fun c ↦ (h c).toAdmissible

end Paper

end JainFirst.Unconditional.ContinuationEquationContinuity
