module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Main
public import JainFirst.Pairwise.NativeBaseStageRetainedComparison
public import JainFirst.Pairwise.NativeBaseStageRetainedInverseWeight

/-! The selected middle model is invertible, not just onto, in the
exact smooth-weight realization of the same original restored pair
comparison. This supplies the zero-dimensional middle kernel for
every stage, including the empty stage. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames
open Unconditional.StageGluing.RightInverse.Retained
open NativeBaseStageRetained

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes₀ F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ) {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  (u : Strip (P.data stage) middle output) (v : Strip (P.data stage) input middle)

local notation "W" => retainedFrames G φ hw u v

/-- All-stage middle comparison using one witness: the same neck chart
both has invertible smooth transition and compares the restored
operator, at the retained weight and on the retained frames. -/
theorem exists_invertible_middlePatch
    {cap : ℝ} (hcap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap) :
    ∃ N : NeckChart P stage middle,
      (stripJetOperator 0 N.model.planes 4 (N.symbol δ)).IsInvertible ∧
        Nonempty (PatchComparison W N.model.planes (N.symbol δ) 1) := by
  by_cases hs : stage = ∅
  · subst stage
    obtain ⟨N,hN⟩ := hcap.2 F aL axes₀ P middle
    have hInv := stationary_smoothWeightSplice_isInvertible
      (fun side ↦ if side = true then N.model.upperPlane else N.model.lowerPlane) 4
      (N.model.principal 0) δ (hN δ (by rwa [abs_of_pos hw.1]))
    exact ⟨N,hInv,nonempty_baseMiddlePatchComparison G φ P hw input middle output u v
      (retainedFrames G φ hw u v) N⟩
  · obtain ⟨N,hN⟩ := exists_neckChart_invertible P hw hs middle output
    have hInv := stationary_smoothWeightSplice_isInvertible
      (fun side ↦ if side = true then N.model.upperPlane else N.model.lowerPlane) 4
      (N.model.principal 0) δ hN
    exact ⟨N,hInv,middleComparison_of_readback G φ (zerothReadbackWithResidual G φ)
      P hw stage hs input middle output u v N⟩

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_invertible_middlePatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_invertible_middlePatch
