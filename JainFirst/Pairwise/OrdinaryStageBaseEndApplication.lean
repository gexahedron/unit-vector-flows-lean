module

public import JainFirst.Pairwise.OrdinaryStageBaseEndNondegenerate
public import JainFirst.Pairwise.OrdinaryStageBaseEndBlockGap
public import JainFirst.Unconditional.OrdinaryStage.Interfaces

/-! Apply blockwise endpoint transversality to the selected base stage,
retaining its exact original Hamiltonian time map. -/

@[expose] public noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer Floer.V4 TrineAmbient NativeTrineWeights NativeInterface.V2 GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

/-- The literal original empty-stage endpoints of every ordinary member
are nondegenerate. This does not shrink the chosen analysis weight. -/
theorem baseStage_nondegeneratePair :
    NondegeneratePair
      (I₀ := ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
      (I₁ := nativeStageModel (∅ : Finset E)) (P.data ∅)
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (vertexBraneParam G φ) (nativeStageParam ∅) (chordFlow (P.data ∅) 0) := by
  rw [P.base]
  exact vertexProduct_baseStage_nondegeneratePair G φ (F.data aL) ε
    (F.height aL) P.local_pos P.local_lt_pi

local notation "W" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((EuclideanSpace ℝ (Fin 2)) ×
  ((EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))))
local notation "B" => trineArcBrane
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic (Dart E)).isNondegenerate

local instance baseStageEndExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At the accepted local weight, the original base end operator retains
a larger gap in the summed squared norms of the local end frames. -/
theorem exists_baseStage_summed_block_end_gap_of_pairAcceptance
    (a : V → TrineLevel) (b : NativeStageCarrier (∅ : Finset E))
    (hmatch : chordFlow (P.data ∅) 0 1 (vertexBraneParam G φ a) = nativeStageParam ∅ b)
    {δ : ℝ} {γ : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (B false) (B true) 4 δ (chordFlow (F.data aL) 0) γ) :
    let x := vertexBraneParam G φ a
    let J := chordFlowPulledStructure (P.data ∅) hσ x
    ∃ (R : V → Z ≃L[ℝ] Z) (gap : ℝ), δ < gap ∧
      (∀ w : W, (∀ v, R v (vertexEndRead G φ v w) = 0) → w = 0) ∧
      ∀ w : ℝ → W, ContDiffOn ℝ 1 w (Icc 0 1) →
        w 0 ∈ baseLowerFlowPlane G φ a →
        w 1 ∈ baseUpperFlowPlane G φ (fun _ ↦ F.data aL) x b →
        gap ^ 2 * (∑ v, ∫ t in Icc (0 : ℝ) 1, ‖R v (vertexEndRead G φ v (w t))‖ ^ 2) ≤
          ∑ v, ∫ t in Icc (0 : ℝ) 1,
            ‖R v (vertexEndRead G φ v (asymptoticOperator J (fun _ ↦ 0) w t))‖ ^ 2 := by
  rcases hAcc with ⟨_,hδ,_,_,_,_,_,hGaps,_,_,_⟩
  rw [P.base] at hmatch ⊢
  exact exists_baseStage_summed_block_end_gap G φ (fun _ ↦ F.data aL) a b hmatch hδ
    (fun _ c ↦ ⟨γ c, (hGaps c).1.2, (hGaps c).2⟩)

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStage_nondegeneratePair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStage_nondegeneratePair

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_summed_block_end_gap_of_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.exists_baseStage_summed_block_end_gap_of_pairAcceptance
