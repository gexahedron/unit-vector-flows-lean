module

public import JainFirst.Unconditional.Extraction.PositiveFaceBuildings
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BubblesOnFullQuotient
import all JainFirst.Unconditional.Extraction.PositiveFaceBuildings
import all JainFirst.NativeInterface.V2.Boundary

/-! Bubble-free positive-edge shape descends through the actual geometric
quotient. Thus the witness given by FullConverges, not an unrelated
representative of the same orbit, supplies the classified building. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- No sphere or disc component, diagnosed by its actual (nonempty)
full chord list rather than by an arbitrary element of the quotient. -/
def BubbleFreeBoundary (B : ParametrizedBuilding D J) : Prop :=
  0 < B.val.edges ∧ ¬ (nativeBubbleVertices B).Nonempty

private theorem component_main_iff_has_ends (c : BuildingComponent D J) :
    (match c with | .main .. => True | _ => False) ↔ (c.ends D J).length ≠ 0 := by
  cases c <;> simp [BuildingComponent.ends]

/-- Both original quotient invariants apply to the literal source
representatives. Reuse the bubble-presence and edge-count descent. -/
theorem bubbleFreeBoundary_iff_of_fullBuilding_eq {B C : ParametrizedBuilding D J}
    (h : Quotient.mk _ B = (Quotient.mk (buildingSetoid D J) C : FullBuilding D J)) :
    BubbleFreeBoundary B ↔ BubbleFreeBoundary C := by
  have hEdge := (buildingSetoid_accounting D J (Quotient.exact h)).2.2
  have hBubble := native_bubble_nonempty_iff_of_original_geometric_relation (Quotient.exact h)
  simp only [BubbleFreeBoundary,hEdge,hBubble]

/-- The exact full convergence witness inherits the bubble-free boundary
qualifier from the native full quotient point. -/
theorem bubbleFreeBoundary_witness_of_fullConverges
    {n : ℕ} {X : Fin (n+1) → O} {x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {u : ℕ → D.Configurations X x z}
    {T : FullBuilding D J} (h : FullConverges D J X x z u T)
    (hB : BubbleFreeBoundary T.out) :
    ∃ B : ParametrizedBuilding D J,Quotient.mk _ B = T ∧
      ParametrizedConverges D J X x z u B ∧ 0 < B.val.edges ∧
      ∀ i,match B.val.component i with | .main .. => True | _ => False := by
  obtain ⟨B,he,hConv⟩ := h
  have hOut : Quotient.mk (buildingSetoid D J) T.out = T := Quotient.out_eq T
  have hB' := (bubbleFreeBoundary_iff_of_fullBuilding_eq (he.trans hOut.symm)).2 hB
  refine ⟨B,he,hConv,hB'.1,fun i ↦ (component_main_iff_has_ends _).2 ?_⟩
  intro hEmpty
  exact hB'.2 ⟨i,(mem_nativeBubbleVertices _ _).2 hEmpty⟩

/-- Conversely, the actual canonical positive broken face has no bubbles
and one breaking edge, independently of its chosen quotient representative. -/
theorem positiveFaceBuilding_bubbleFreeBoundary
    {n : ℕ} (X : Fin (n+1) → O) (x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (hU : UnaryComponentStable D J)
    (f : Floer.V2.PositiveBroken D X x z) :
    BubbleFreeBoundary (positiveFaceBuilding D J X x z hU f).out := by
  let B : ParametrizedBuilding D J :=
    ⟨positiveFaceData D J X x z f,positiveFaceData_valid D J X x z hU f⟩
  have hMain : ∀ i : Fin 2,
      match (positiveFaceData D J X x z f).component i with | .main .. => True | _ => False := by
    intro i
    fin_cases i <;> exact True.intro
  have hData : BubbleFreeBoundary B := by
    refine ⟨Nat.one_pos,?_⟩
    rintro ⟨i,hi⟩
    exact (component_main_iff_has_ends _).1 (hMain i) ((mem_nativeBubbleVertices _ _).1 hi)
  have hOut : Quotient.mk (buildingSetoid D J) (positiveFaceBuilding D J X x z hU f).out =
      Quotient.mk (buildingSetoid D J) B := by
    rw [Quotient.out_eq,positiveFaceBuilding]
  exact (bubbleFreeBoundary_iff_of_fullBuilding_eq hOut).2 hData

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.bubbleFreeBoundary_witness_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.bubbleFreeBoundary_witness_of_fullConverges

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.positiveFaceBuilding_bubbleFreeBoundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.positiveFaceBuilding_bubbleFreeBoundary
