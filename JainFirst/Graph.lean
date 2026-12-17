module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators

/-!
# Oriented multigraphs and Jain's first conjecture

Vertices and labelled edges are finite types in the conjecture. Each edge has a tail and a
head. Equal endpoints give a loop, and different edge labels may have the same endpoints.
-/

@[expose] public section

open scoped BigOperators

namespace JainFirst

universe u v

/-- A multigraph with a chosen orientation for each labelled edge. -/
structure Graph (V : Type u) (E : Type v) where
  tail : E → V
  head : E → V

/-- The `false` dart is at the tail and the `true` dart is at the head. -/
abbrev Dart (E : Type v) := E × Bool

/-- The usual Euclidean three-dimensional space. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

namespace Graph

variable {V : Type u} {E : Type v} (G : Graph V E)

/-- The incident vertex of a dart. -/
def vertex (d : Dart E) : V := if d.2 then G.head d.1 else G.tail d.1

@[simp] theorem vertex_tail (e : E) : G.vertex (e, false) = G.tail e := rfl

@[simp] theorem vertex_head (e : E) : G.vertex (e, true) = G.head e := rfl

/-- The darts at a vertex. A loop contributes two darts. -/
abbrev Incident (v : V) := {d : Dart E // G.vertex d = v}

/-- A graph is bridgeless when no vertex cut is crossed by exactly one edge. -/
def Bridgeless : Prop :=
  ∀ (cut : V → Bool) (e : E), cut (G.tail e) ≠ cut (G.head e) →
    ∃ f : E, f ≠ e ∧ cut (G.tail f) ≠ cut (G.head f)

/-- No edge has equal endpoints. -/
def Loopless : Prop := ∀ e : E, G.tail e ≠ G.head e

/-- There are exactly three darts at every vertex. -/
def Cubic [Finite E] : Prop := ∀ v : V, Nat.card (G.Incident v) = 3

/-- The outgoing sum minus the incoming sum. A loop occurs once in each sum. -/
noncomputable def divergence {A : Type*} [AddCommGroup A] [Fintype E]
    (x : E → A) (v : V) : A := by
  classical
  exact (∑ e, if G.tail e = v then x e else 0) - ∑ e, if G.head e = v then x e else 0

/-- Divergence is the sum of the signed values on the darts at the given vertex. -/
theorem divergence_eq_sum_incident {A : Type*} [AddCommGroup A] [Fintype E]
    (x : E → A) (v : V) [Fintype (G.Incident v)] :
    G.divergence x v = ∑ d : G.Incident v, if d.val.2 then -x d.val.1 else x d.val.1 := by
  classical
  let t : Dart E → A := fun d => if d.2 then -x d.1 else x d.1
  change G.divergence x v = ∑ d : G.Incident v, t d
  rw [← Finset.sum_subtype (Finset.univ.filter fun d => G.vertex d = v) (by simp) t,
    Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  change G.divergence x v = ∑ e, ((if G.head e = v then -x e else 0) +
    (if G.tail e = v then x e else 0))
  rw [divergence, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v <;>
    simp [ht, hh, sub_eq_add_neg, add_comm]

/-- Every edge vector has Euclidean norm one, and divergence at every vertex is zero. -/
def IsUnitFlow [Fintype E] (x : E → Vec3) : Prop :=
  (∀ e, ‖x e‖ = 1) ∧ ∀ v, G.divergence x v = 0

end Graph

/-- Every finite bridgeless multigraph has a real three-dimensional unit-vector flow for
any assignment of a tail and a head to each of its labelled edges. -/
def JainFirstConjecture : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E),
    G.Bridgeless → ∃ x, G.IsUnitFlow x

end JainFirst
