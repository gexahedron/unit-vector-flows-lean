module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.BigOperators

/-!
Independent Comparator challenge for Jain's first conjecture.
This file is compiled separately from the solution. Only the challenge has a hole.
-/

@[expose] public section

open scoped BigOperators

namespace JainFirst

universe u v

structure Graph (V : Type u) (E : Type v) where
  tail : E → V
  head : E → V

abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

namespace Graph

variable {V : Type u} {E : Type v} (G : Graph V E)

def Bridgeless : Prop :=
  ∀ (cut : V → Bool) (e : E), cut (G.tail e) ≠ cut (G.head e) →
    ∃ f : E, f ≠ e ∧ cut (G.tail f) ≠ cut (G.head f)

noncomputable def divergence {A : Type*} [AddCommGroup A] [Fintype E]
    (x : E → A) (v : V) : A := by
  classical
  exact (∑ e, if G.tail e = v then x e else 0) - ∑ e, if G.head e = v then x e else 0

def IsUnitFlow [Fintype E] (x : E → Vec3) : Prop :=
  (∀ e, ‖x e‖ = 1) ∧ ∀ v, G.divergence x v = 0

end Graph

def JainFirstConjecture : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Graph V E),
    G.Bridgeless → ∃ x, G.IsUnitFlow x

/- The challenge must have exactly the expected hole. The solution is checked separately. -/
/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem jainFirstConjecture : JainFirstConjecture.{u,v} := by
  sorry

end JainFirst
