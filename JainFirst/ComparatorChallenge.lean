module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators

/-!
# Jain's first unit vector flow conjecture

This statement uses finite labelled edges with a chosen orientation.
The cut condition is equivalent to absence of bridges. A unique edge across
a cut disconnects its endpoints when removed. Conversely, after deleting a
bridge, the component of one endpoint defines such a cut.

A flow takes values in the unit sphere of real three-space. The sums below
are taken in the ambient vector space. Reversing an edge and negating its
vector preserves the equations. See the first conjecture in Kamal Jain's
[Unit vector flows](https://www.openproblemgarden.org/op/unit_vector_flows).
-/

@[expose] public section

open scoped BigOperators

namespace JainFirst

universe u v

/-- An oriented multigraph with vertex type `V` and edge type `E`.
An edge can have equal endpoints, and distinct edges may share both endpoints. -/
structure Graph (V : Type u) (E : Type v) where
  /-- Starting vertex of each edge. -/
  tail : E → V
  /-- Ending vertex of each edge. -/
  head : E → V

/-- Real three-space with its Euclidean norm. -/
abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

namespace Graph

variable {V : Type u} {E : Type v} (G : Graph V E)

/-- Every vertex cut crossed by one edge is crossed by a second, distinct edge. -/
def Bridgeless : Prop :=
  ∀ (cut : V → Bool) (e : E), cut (G.tail e) ≠ cut (G.head e) →
    ∃ f : E, f ≠ e ∧ cut (G.tail f) ≠ cut (G.head f)

/-- The sum of outgoing values minus the sum of incoming values at a vertex.
A loop contributes once to each sum and cancels. -/
noncomputable def divergence {A : Type*} [AddCommGroup A] [Fintype E]
    (x : E → A) (v : V) : A := by
  classical
  exact (∑ e, if G.tail e = v then x e else 0) - ∑ e, if G.head e = v then x e else 0

/-- Each edge carries a vector of norm one and every vertex has zero divergence. -/
def IsUnitFlow [Fintype E] (x : E → Vec3) : Prop :=
  (∀ e, ‖x e‖ = 1) ∧ ∀ v, G.divergence x v = 0

end Graph

/-- Every orientation of a finite bridgeless multigraph admits a unit vector flow. -/
def JainFirstConjecture : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E),
    G.Bridgeless → ∃ x, G.IsUnitFlow x

/-- Jain's first conjecture for arbitrary finite vertex and edge types. -/
theorem jainFirstConjecture : JainFirstConjecture.{u,v} := by
  sorry

end JainFirst
