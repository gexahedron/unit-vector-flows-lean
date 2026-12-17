module

public import JainFirst.Pairwise.NativeTrineSliceCloseness
public import JainFirst.Unconditional.CollarValueUniqueness.Consumer
import all JainFirst.Unconditional.CollarValueUniqueness.Consumer
import all JainFirst.Unconditional.TrineCoherentCorrections.Interfaces
import all JainFirst.Pairwise.NativeTrineSliceCloseness

/-! Local-S slice coverage feeds value uniqueness on the same retained correction family. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.CollarValueUniqueness.Consumer
open JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate}
  {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)
  (b : TrineHeightBrokenConfigurations (F.data a))

local notation "D" => F.data a

/-- At the original selected local-S datum, every sufficiently late strip
at this broken pair is a translate of the actual retained tube solution. -/
theorem exists_trine_stripCover_on_original_packet
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ w : ℕ → Strip D b.1 b.2.1,
      StripBrokenConverges D w (A.branches b).left.representative
        (A.branches b).right.representative →
      ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, N < R ∧ R₁ < R ∧ ∃ a' : ℝ, ∀ z ∈ Floer.closedStrip,
        stripMap ((trineTube C b hN R).map (trineSol C b hN R)) z =
          stripMap (w m).map (z + (a',0)) := by
  obtain ⟨_, _, N, hN, hCover⟩ := trine_stripCover_selected ε hε hπ F a hPacket C
  refine ⟨N, hN, (hCover b).2 (A.branches b).left.representative (A.branches b).right.representative
    (fun R ↦ originalLocalS_phasePair (Csl b) (max R N)) ?_
    (originalLocalS_sliceCloseness A b (Csl b) hPacket N (C.original_neck_le.trans hN))⟩
  intro R _ x hx
  change x ∈ (C.right_inverse b (max R N) (trine_neck_le_max C hN R)).range
  rw [C.inverse_range]
  change ((Csl b).left.test.sourceFunctional hδ (max R N) (A.branches b).inverse.left_alignment) x = 0 ∧
    ((Csl b).right.test.sourceFunctional hδ (-(max R N)) (A.branches b).inverse.right_alignment) x = 0
  exact ⟨congrFun hx (0 : Fin 2), congrFun hx (1 : Fin 2)⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.exists_trine_stripCover_on_original_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.exists_trine_stripCover_on_original_packet
