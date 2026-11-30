module

public import JainFirst.Graph
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
import all Mathlib.Combinatorics.Graph.Connected.EdgeCut

/-!
# Orientations of Mathlib multigraphs

The graph formulation of Jain's conjecture uses explicit tails and heads. This file relates
its cut condition to Mathlib's `Graph.IsBridge` and transports the target to Mathlib graphs.
-/

public section

namespace JainFirst

universe u v

/-- A choice of a tail and a head for every edge of a Mathlib multigraph. -/
structure Orientation {V E : Type*} (H : _root_.Graph V E) extends
    Graph H.vertexSet H.edgeSet where
  isLink (e : H.edgeSet) : H.IsLink e (tail e) (head e)

namespace Orientation

variable {V E : Type*} {H : _root_.Graph V E} (o : Orientation H)

/-- A Mathlib multigraph admits an orientation, by choosing an ordered pair of ends per edge. -/
theorem nonempty_orientation (H : _root_.Graph V E) : Nonempty (Orientation H) := by
  classical
  have h (e : H.edgeSet) : ∃ x y : H.vertexSet, H.IsLink e x y := by
    obtain ⟨x, y, hxy⟩ := _root_.Graph.exists_isLink_of_mem_edgeSet e.property
    exact ⟨⟨x, hxy.left_mem⟩, ⟨y, hxy.right_mem⟩, hxy⟩
  choose tail head hlink using h
  exact ⟨⟨⟨tail, head⟩, hlink⟩⟩

private noncomputable def cutColor (S : Set V) (x : V) : Bool :=
  @decide (x ∈ S) (Classical.propDecidable (x ∈ S))

private theorem crosses_iff_mem_edgeCut (S : Set V) (e : H.edgeSet) :
    cutColor S (o.tail e) ≠ cutColor S (o.head e) ↔ e.val ∈ H.edgeCut S := by
  classical
  rw [(o.isLink e).mem_edgeCut_iff]
  by_cases ht : (o.tail e : V) ∈ S <;> by_cases hh : (o.head e : V) ∈ S <;>
    simp [cutColor, ht, hh]

/-- The cut condition on an orientation is equivalent to Mathlib's absence of bridges. -/
theorem bridgeless_iff : o.toGraph.Bridgeless ↔ ∀ e : E, ¬ H.IsBridge e := by
  classical
  constructor
  · intro h e heBridge
    obtain ⟨S, _, hS⟩ := heBridge.isEdgeCut_singleton.exists_edgeCut
    have he : e ∈ H.edgeCut S := by simp [hS]
    let e' : H.edgeSet := ⟨e, H.edgeCut_subset_edgeSet he⟩
    obtain ⟨f, hfe, hf⟩ := h (fun v => cutColor S v.val) e'
      ((o.crosses_iff_mem_edgeCut S e').mpr he)
    have hf' := (o.crosses_iff_mem_edgeCut S f).mp hf
    rw [hS, Set.mem_singleton_iff] at hf'
    exact hfe (Subtype.ext hf')
  · intro h cut e he
    let S : Set V := {v | ∃ hV : v ∈ H.vertexSet, cut ⟨v, hV⟩ = true}
    have hdec (v : H.vertexSet) : cutColor S v.val = cut v := by
      have hs : v.val ∈ S ↔ cut v = true :=
        ⟨fun ⟨_, hc⟩ => hc, fun hc => ⟨v.property, hc⟩⟩
      cases hv : cut v <;> simp [cutColor, hs, hv]
    have hmem (a : H.edgeSet) :
        cut (o.tail a) ≠ cut (o.head a) ↔ a.val ∈ H.edgeCut S := by
      have ha := o.crosses_iff_mem_edgeCut S a
      rw [hdec (o.tail a), hdec (o.head a)] at ha
      exact ha
    by_contra hnone
    apply h e
    change H.IsEdgeCut {e.val}
    unfold _root_.Graph.IsEdgeCut
    refine ⟨S, ?_⟩
    ext f
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · let f' : H.edgeSet := ⟨f, H.edgeCut_subset_edgeSet hf⟩
      have hfe : f' = e := by
        by_contra hne
        exact hnone ⟨f', hne, (hmem f').mpr hf⟩
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hfe)
    · rw [Set.mem_singleton_iff.mp hf]
      exact (hmem e).mp he

end Orientation

/-- A proof of the endpoint formulation gives a flow for any orientation of a finite
Mathlib multigraph with no bridges. -/
theorem exists_unitFlow_mathlibGraph_of_jainFirst {V : Type u} {E : Type v} (H : _root_.Graph V E)
    [Fintype H.vertexSet] [Fintype H.edgeSet] (hJ : JainFirstConjecture.{u, v})
    (o : Orientation H) (hH : ∀ e, ¬ H.IsBridge e) : ∃ x, o.toGraph.IsUnitFlow x :=
  hJ o.toGraph (o.bridgeless_iff.mpr hH)

end JainFirst
