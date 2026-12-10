module

public import JainFirst.Unconditional.ContinuationEquationContinuity.PaperCompact
public import JainFirst.Unconditional.ContinuationEquationContinuity.MovingPaper

/-!
# Every original paper continuation breaking has a coherent continuous family

This is the all-nine-constructor assembly. Its statement preserves the exact
original data and weight. In the proof each frame family is chosen once before
its base neck, and the original source gauges and fixed-ball native/C1 equation
conclusion are then supplied at every base. Acceptance requires fresh strict
elaboration of this entire dependency chain and the exhaustive origin audit.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a

/-- The full local continuation equation continuity conclusion for all
nine original paper continuation constructors, every stored member and both
breaking signs, at the same original nonnegative weight. All extra geometric
and analytic hypotheses are discharged from the existing original facts. -/
theorem paperContinuousFrames (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperContinuousFrames hQ W ordinaryAxes F aL δ problem :=
  paperContinuousFrames_of_moving hQ W hδ
    (fun s he p bCyl forward Kf ↦
      paperContinuousFrames_moving hQ W ordinaryAxes F aL hδ s he p bCyl forward Kf) problem

/-- The continuous producers still satisfy the exact original admissible
frame statement, with the original continuation datum, branes and preglues. -/
theorem paperContinuousFrames_admissible (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperAdmissibleFrames hQ W ordinaryAxes F aL δ problem :=
  PaperContinuousFrames.toAdmissible hQ W ordinaryAxes F aL δ problem
    (paperContinuousFrames hQ W ordinaryAxes F aL hδ problem)

/-- Forgetting to preglues preserves the complete original paper problem. -/
theorem paperContinuousFrames_toPreglue (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    (problem : PaperContinuation hQ W ordinaryAxes F aL) :
    PaperBreakingPreglue hQ W ordinaryAxes F aL problem :=
  PaperBreakingFrames.toPreglue hQ W ordinaryAxes F aL δ problem
    (PaperAdmissibleFrames.toFrames hQ W ordinaryAxes F aL δ problem
      (paperContinuousFrames_admissible hQ W ordinaryAxes F aL hδ problem))

end JainFirst.Unconditional.ContinuationEquationContinuity
