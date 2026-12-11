module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestPostorderFrontier
public import Mathlib.Data.Finset.Card

/-!
# Finite postorder induction on the original bubble forest

This is the finite induction used after the actual ready-node construction.
It retains the original parent relation and processes each original node
once. Its state predicate is an induction predicate; this module supplies
neither a geometric cut nor a class-conservation assumption.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

namespace MatchedNativeBubbleForest

variable {ρ : Type*} {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
  {roots : ρ → NativeBubbleRootDatum form}
  (F : MatchedNativeBubbleForest P roots)

/-- Any state property preserved by the actual ready-node update reaches
the full original forest from a downward-closed processed set. The
remaining-cardinality measure decreases at every update. -/
theorem processed_state_induction
    (State : Finset (Fin N) → Prop)
    (hStep : ∀ (done : Finset (Fin N)) (node : Fin N),
      (∀ i ∈ done,∀ child,F.IsParent i child → child ∈ done) →
      node ∉ done →
      (∀ child,F.IsParent node child → child ∈ done) →
      State done → State (insert node done))
    (done : Finset (Fin N))
    (hClosed : ∀ i ∈ done,∀ child,F.IsParent i child → child ∈ done)
    (hState : State done) :
    State Finset.univ := by
  classical
  let remaining (s : Finset (Fin N)) := (Finset.univ \ s).card
  have hFinish : ∀ k,∀ s : Finset (Fin N),remaining s = k →
      (∀ i ∈ s,∀ child,F.IsParent i child → child ∈ s) →
      State s → State Finset.univ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro s hCard hChildren hs
      by_cases hAll : ∀ i,i ∈ s
      · have hEq : s = Finset.univ := by
          ext i
          simp only [Finset.mem_univ,iff_true]
          exact hAll i
        simpa only [hEq] using hs
      · push Not at hAll
        obtain ⟨node,hNode,hReady⟩ :=
          F.exists_unprocessed_node_with_processed_children s hAll
        have hComplement :
            Finset.univ \ insert node s = (Finset.univ \ s).erase node := by
          ext i
          simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,
            Finset.mem_insert,Finset.mem_erase]
          tauto
        have hDecrease : remaining (insert node s) < k := by
          change (Finset.univ \ insert node s).card < k
          rw [hComplement,← hCard]
          exact Finset.card_erase_lt_of_mem (by
            simpa only [Finset.mem_sdiff,Finset.mem_univ,true_and] using hNode)
        exact ih (remaining (insert node s)) hDecrease (insert node s) rfl
          (F.insert_ready_preserves_processed_children s node hChildren hReady)
          (hStep s node hChildren hNode hReady hs)
  exact hFinish (remaining done) done rfl hClosed hState

/-- After every original bubble has been processed, the exposed cuts are
exactly the original forest roots, with no bubble parent remaining. -/
theorem fully_processed_frontier_eq_roots :
    {i | i ∈ (Finset.univ : Finset (Fin N)) ∧
      ∀ parent,F.IsParent parent i → parent ∉ (Finset.univ : Finset (Fin N))} =
      {i | F.parent i = none} := by
  ext i
  constructor
  · rintro ⟨_,h⟩
    cases hp : F.parent i with
    | none => exact hp
    | some row =>
      exact (h row.1 ⟨row.2,hp⟩ (Finset.mem_univ _)).elim
  · intro hp
    refine ⟨Finset.mem_univ _,?_⟩
    intro parent ⟨q,hq⟩ _
    rw [hp] at hq
    cases hq

end MatchedNativeBubbleForest
end JainFirst.Unconditional.ContinuationBubbles

#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.processed_state_induction
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.fully_processed_frontier_eq_roots
