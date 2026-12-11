module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestAntichainFootprintSeparation


/-! Postorder frontiers retain the original forest and all its parent rows. -/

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

local notation "R2" => (ℝ × ℝ)


namespace MatchedNativeBubbleForest

variable {ρ : Type*} {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
  {roots : ρ → NativeBubbleRootDatum form}
  (F : MatchedNativeBubbleForest P roots)

/-- Children precede their parent in a well-founded relation on the finite original chart family. -/
theorem child_wellFounded : WellFounded (Function.swap F.IsParent) := by
  let R (i j : Fin N) := NativeScaleBelow P.scale i j
  let _ : IsTrans (Fin N) R := ⟨fun _ _ _ h₁ h₂ ↦ nativeScaleBelow_trans P.scale_nonzero h₁ h₂⟩
  let _ : Std.Irrefl R := ⟨nativeScaleBelow_irrefl P.scale_nonzero⟩
  apply Subrelation.wf (r := R) (q := Function.swap F.IsParent) ?_ (Finite.wellFounded_of_trans_of_irrefl R)
  rintro i j ⟨z,h⟩
  exact (F.parent_site h).2.2.2.2

/-- An unprocessed original node whose direct children are all processed
exists whenever some node remains unprocessed. -/
theorem exists_unprocessed_node_with_processed_children
    (done : Finset (Fin N)) (hMissing : ∃ i,i ∉ done) :
    ∃ i,i ∉ done ∧ ∀ child,F.IsParent i child → child ∈ done := by
  classical
  have h (i : Fin N) : i ∉ done →
      ∃ j,j ∉ done ∧ ∀ child,F.IsParent j child → child ∈ done := by
    induction i using F.child_wellFounded.induction with
    | h i ih =>
      intro hi
      by_cases hReady : ∀ child,F.IsParent i child → child ∈ done
      · exact ⟨i,hi,hReady⟩
      · push Not at hReady
        obtain ⟨child,hChild,hNot⟩ := hReady
        exact ih child hChild hNot
  obtain ⟨i,hi⟩ := hMissing
  exact h i hi

/-- A downward-closed processed set has an antichain frontier in the
original parent paths, including processed original internal nodes. -/
theorem processed_frontier_is_antichain
    (done : Finset (Fin N))
    (hClosed : ∀ i ∈ done,∀ child,F.IsParent i child → child ∈ done) :
    {i | i ∈ done ∧ ∀ parent,F.IsParent parent i → parent ∉ done}.Pairwise
      (fun i j ↦ ¬ Relation.ReflTransGen (Function.swap F.IsParent) i j) := by
  have hPathEq {i j : Fin N}
      (hi : i ∈ done ∧ ∀ parent,F.IsParent parent i → parent ∉ done)
      (hp : Relation.ReflTransGen (Function.swap F.IsParent) i j) :
      j ∈ done → i = j := by
    induction hp with
    | refl => exact fun _ ↦ rfl
    | @tail j k hp hEdge ih =>
      intro hk
      have hj : j ∈ done := hClosed k hk j hEdge
      have hij : i = j := ih hj
      subst j
      exact (hi.2 k hEdge hk).elim
  intro i hi j hj hij hp
  exact hij (hPathEq hi hp hj.1)

/-- Inserting a ready node preserves closure under every original child. -/
theorem insert_ready_preserves_processed_children
    (done : Finset (Fin N)) (node : Fin N)
    (hClosed : ∀ i ∈ done,∀ child,F.IsParent i child → child ∈ done)
    (hReady : ∀ child,F.IsParent node child → child ∈ done) :
    ∀ i ∈ insert node done,∀ child,F.IsParent i child → child ∈ insert node done := by
  intro i hi child hChild
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact Finset.mem_insert_of_mem (hReady child hChild)
  · exact Finset.mem_insert_of_mem (hClosed i hi child hChild)

/-- Processing the next original node replaces its direct children
on the frontier by that node and retains every other frontier component. -/
theorem insert_node_frontier
    (done : Finset (Fin N)) (node : Fin N) (hNode : node ∉ done)
    (hClosed : ∀ i ∈ done,∀ child,F.IsParent i child → child ∈ done) :
    {i | i ∈ insert node done ∧
      ∀ parent,F.IsParent parent i → parent ∉ insert node done} =
      insert node ({i | i ∈ done ∧ ∀ parent,F.IsParent parent i → parent ∉ done} \
        {i | F.IsParent node i}) := by
  classical
  ext i
  constructor
  · intro hi
    rcases Finset.mem_insert.mp hi.1 with hEq | hDone
    · exact Or.inl hEq
    · refine Or.inr ⟨⟨hDone,?_⟩,?_⟩
      · intro parent hParent hMem
        exact hi.2 parent hParent (Finset.mem_insert_of_mem hMem)
      · intro hChild
        exact hi.2 node hChild (Finset.mem_insert_self _ _)
  · rintro (hEq | ⟨hi,hNotChild⟩)
    · subst i
      refine ⟨Finset.mem_insert_self _ _,?_⟩
      intro parent hParent hMem
      rcases Finset.mem_insert.mp hMem with hEq | hMem
      · have hSelf : F.IsParent node node := by simpa only [hEq] using hParent
        exact F.parent_wellFounded.irrefl.irrefl node hSelf
      · exact hNode (hClosed parent hMem node hParent)
    · refine ⟨Finset.mem_insert_of_mem hi.1,?_⟩
      intro parent hParent hMem
      rcases Finset.mem_insert.mp hMem with rfl | hMem
      · exact hNotChild hParent
      · exact hi.2 parent hParent hMem


/-- Every direct child of a ready unprocessed original node is on the
current processed frontier. The literal parent function makes this
statement independent of any chosen enumeration of the forest. -/
theorem ready_child_mem_processed_frontier
    (done : Finset (Fin N)) (node : Fin N) (hNode : node ∉ done)
    (hReady : ∀ child,F.IsParent node child → child ∈ done)
    {child : Fin N} (hChild : F.IsParent node child) :
    child ∈ done ∧ ∀ parent,F.IsParent parent child → parent ∉ done := by
  refine ⟨hReady child hChild,?_⟩
  intro parent hParent
  obtain ⟨q,hq⟩ := hChild
  obtain ⟨p,hp⟩ := hParent
  have hEq : parent = node := congrArg Prod.fst (Option.some.inj (hp.symm.trans hq))
  simpa only [hEq] using hNode

/-- At the next ready node, every currently exposed original cut is
either one of its direct-child cuts or belongs to a path-incomparable
branch. This supplies the classification needed by local parent
readback outside all frontier supports. -/
theorem processed_frontier_at_ready_node_cases
    (done : Finset (Fin N)) (node : Fin N) (hNode : node ∉ done)
    (hClosed : ∀ i ∈ done,∀ child,F.IsParent i child → child ∈ done)
    (hReady : ∀ child,F.IsParent node child → child ∈ done)
    {j : Fin N}
    (hj : j ∈ done ∧ ∀ parent,F.IsParent parent j → parent ∉ done) :
    (∃ q,F.parent j = some (node,q)) ∨
      (j ≠ node ∧
        ¬ Relation.ReflTransGen (Function.swap F.IsParent) j node ∧
        ¬ Relation.ReflTransGen (Function.swap F.IsParent) node j) := by
  have hDown {a b : Fin N}
      (hp : Relation.ReflTransGen (Function.swap F.IsParent) a b) :
      b ∈ done → a ∈ done := by
    induction hp with
    | refl => exact fun h ↦ h
    | @tail b c hp hEdge ih =>
      intro hc
      exact ih (hClosed c hc b hEdge)
  have hFrontPathEq {b : Fin N}
      (hp : Relation.ReflTransGen (Function.swap F.IsParent) j b) :
      b ∈ done → j = b := by
    induction hp with
    | refl => exact fun _ ↦ rfl
    | @tail b c hp hEdge ih =>
      intro hc
      have hb : b ∈ done := hClosed c hc b hEdge
      have hjb : j = b := ih hb
      subst b
      exact (hj.2 c hEdge hc).elim
  have hNe : j ≠ node := fun h ↦ hNode (h ▸ hj.1)
  by_cases hChild : F.IsParent node j
  · exact Or.inl hChild
  · refine Or.inr ⟨hNe,?_,?_⟩
    · intro hp
      cases hp with
      | refl => exact hNe rfl
      | @tail middle last hPath hEdge =>
        have hjMiddle : j = middle := hFrontPathEq hPath (hReady middle hEdge)
        apply hChild
        simpa only [hjMiddle] using hEdge
    · intro hp
      exact hNode (hDown hp hj.1)

end MatchedNativeBubbleForest
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.child_wellFounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.child_wellFounded

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.exists_unprocessed_node_with_processed_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.exists_unprocessed_node_with_processed_children

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.processed_frontier_is_antichain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.processed_frontier_is_antichain

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.insert_ready_preserves_processed_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.insert_ready_preserves_processed_children

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.insert_node_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.insert_node_frontier

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.ready_child_mem_processed_frontier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.ready_child_mem_processed_frontier

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.processed_frontier_at_ready_node_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.processed_frontier_at_ready_node_cases
