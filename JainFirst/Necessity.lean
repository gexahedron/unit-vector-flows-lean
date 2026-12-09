module

public import JainFirst.Graph

/-!
# Necessity of bridgelessness for unit-vector flows

Summing the divergence over one side of a vertex cut gives the signed sum of the flow values
on the edges crossing the cut. If a single edge crosses, its value is therefore zero. So a
graph carrying a nowhere-zero flow, in particular a unit-vector flow, is bridgeless.
Combined with Jain's first conjecture this gives the equivalence of Theorem 1.1 of the paper
on `S²`-flows of bridgeless graphs.
-/

@[expose] public section

open scoped BigOperators

namespace JainFirst

universe u v

namespace Graph

variable {V : Type u} {E : Type v} (G : Graph V E)

/-- The divergence summed over the vertices of one side of a cut is the signed sum of the
edge values, where only the edges crossing the cut contribute. -/
theorem sum_divergence_cut {A : Type*} [AddCommGroup A] [Fintype V] [Fintype E]
    (x : E → A) (cut : V → Bool) :
    (∑ w, if cut w then G.divergence x w else 0) =
      ∑ e, ((if cut (G.tail e) then x e else 0) - if cut (G.head e) then x e else 0) := by
  classical
  have key (p : E → V) : (∑ w, if cut w then (∑ e, if p e = w then x e else 0) else 0) =
      ∑ e, if cut (p e) then x e else 0 := by
    have h (w : V) : (if cut w then (∑ e, if p e = w then x e else 0) else 0) =
        ∑ e, if cut w then (if p e = w then x e else 0) else 0 := by
      split_ifs <;> simp
    simp_rw [h]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single (p e)]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · simp
  have hsplit (w : V) : (if cut w then G.divergence x w else 0) =
      (if cut w then (∑ e, if G.tail e = w then x e else 0) else 0) -
        if cut w then (∑ e, if G.head e = w then x e else 0) else 0 := by
    split_ifs <;> simp [divergence]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, key, key, ← Finset.sum_sub_distrib]

/-- A nowhere-zero flow with values in an additive group forces the graph to be
bridgeless: the value on a bridge equals the divergence summed over one side. -/
theorem bridgeless_of_divergence_eq_zero {A : Type*} [AddCommGroup A] [Fintype V]
    [Fintype E] {x : E → A} (hx : ∀ e, x e ≠ 0) (hdiv : ∀ w, G.divergence x w = 0) :
    G.Bridgeless := by
  classical
  intro cut e he
  by_contra hno
  push Not at hno
  have hsum := G.sum_divergence_cut x cut
  simp only [hdiv, ite_self, Finset.sum_const_zero] at hsum
  rw [Finset.sum_eq_single e] at hsum
  · apply hx e
    rcases ht : cut (G.tail e) <;> rcases hh : cut (G.head e) <;>
      simp only [ht, hh, ne_eq, not_true_eq_false] at he hsum ⊢ <;> simpa using hsum.symm
  · intro f _ hf
    simp [hno f hf]
  · simp

/-- A graph with a unit-vector flow is bridgeless. -/
theorem bridgeless_of_isUnitFlow [Fintype V] [Fintype E] {x : E → Vec3}
    (hx : G.IsUnitFlow x) : G.Bridgeless :=
  G.bridgeless_of_divergence_eq_zero (fun e h => by simpa [h] using hx.1 e) hx.2

/-- Assuming Jain's first conjecture, a finite multigraph has a unit-vector flow exactly
when it is bridgeless. -/
theorem exists_isUnitFlow_iff_bridgeless_of_conjecture (h : JainFirstConjecture.{u, v})
    [Fintype V] [Fintype E] : (∃ x, G.IsUnitFlow x) ↔ G.Bridgeless :=
  ⟨fun ⟨_, hx⟩ => G.bridgeless_of_isUnitFlow hx, h G⟩

end Graph

/-- Theorem 1.1 of the paper: a finite multigraph, with any orientation of its labelled
edges, admits a real three-dimensional unit-vector flow if and only if it is bridgeless. -/
def JainFirstIff : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E),
    (∃ x, G.IsUnitFlow x) ↔ G.Bridgeless

/-- Jain's first conjecture implies the equivalence of Theorem 1.1, since the converse
direction holds unconditionally. -/
theorem jainFirstIff_of_jainFirstConjecture (h : JainFirstConjecture.{u, v}) :
    JainFirstIff.{u, v} := fun G => G.exists_isUnitFlow_iff_bridgeless_of_conjecture h

end JainFirst
