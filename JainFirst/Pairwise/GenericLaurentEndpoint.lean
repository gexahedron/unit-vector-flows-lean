module

public import JainFirst.Pairwise.GenericGraphCirculation
public import JainFirst.Pairwise.LaurentGraphEndpoint
public import JainFirst.Pairwise.SemilinearVertexCancellation

/-!
# Complete counts over the actual generic circulation field

The generic graph circulation supplies all local coefficient involutions in
one field. They extend coefficientwise to the completed count field, fixing
the integral degree variable. The graph endpoint uses that actual field;
no universal count or specialization is an input.

The six geometric witness fields remain assumptions. In particular these
algebraic results do not construct regular curves, compactifications, or
the geometric symmetry gauges.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical

namespace JainFirst.Pairwise

namespace GenericCirculation

variable {V E : Type} [Fintype E] (G : Graph V E) (hb : G.Bridgeless)

/-- The vertex involutions act on complete counts without changing the
degree variable or requiring a second coefficient ring. -/
theorem exists_laurent_vertex_involution (v : V) (φ : Fin 3 ≃ G.Incident v) :
    ∃ σ : LaurentSeries (Coeff E) ≃+* LaurentSeries (Coeff E),
      Function.Involutive σ ∧
      σ (HahnSeries.single 1 (1 : Coeff E)) = HahnSeries.single 1 (1 : Coeff E) ∧
      σ (HahnSeries.C (circulation G hb (φ 0).val.1 : Coeff E)) =
        HahnSeries.C (circulation G hb (φ 0).val.1 : Coeff E) ∧
      σ (HahnSeries.C (circulation G hb (φ 1).val.1 : Coeff E)) =
        HahnSeries.C (circulation G hb (φ 2).val.1 : Coeff E) ∧
      σ (HahnSeries.C (circulation G hb (φ 2).val.1 : Coeff E)) =
        HahnSeries.C (circulation G hb (φ 1).val.1 : Coeff E) := by
  obtain ⟨σ, hi, h₀, h₁, h₂⟩ := exists_vertex_involution G hb v φ
  refine ⟨DiscreteLaurentCounts.coefficientEquiv σ, ?_,
    DiscreteLaurentCounts.coefficientEquiv_variable σ, ?_, ?_, ?_⟩
  · intro x
    ext n
    exact hi (x.coeff n)
  all_goals
    change DiscreteLaurentCounts.coefficientMap σ.toRingHom (HahnSeries.single 0 _) =
      HahnSeries.single 0 _
    rw [DiscreteLaurentCounts.coefficientMap_single]
    apply congrArg (HahnSeries.single 0)
    first | exact h₀ | exact h₁ | exact h₂

end GenericCirculation

/-- The remaining geometric construction for the chosen generic graph field. -/
def GenericLaurentCountWitnessConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ hb : G.Bridgeless,
    Nonempty (LaurentCountWitness G (GenericCirculation.circulation G hb))

/-- Complete counts for the generic circulation suffice for Jain's first
conjecture, with the same existing multigraph reductions. -/
theorem jainFirstConjecture_of_genericLaurentCountWitnesses
    (h : GenericLaurentCountWitnessConstruction) : JainFirstConjecture := by
  apply jainFirst_of_small
  intro V E _ _ G hb
  apply G.exists_unitFlow_of_cubic hb
  intro V E _ _ G hl hc hb
  cases isEmpty_or_nonempty E with
  | inl he =>
    let := he
    exact ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun _ ↦ by simp [Graph.divergence]⟩
  | inr he =>
    let := he
    obtain ⟨W⟩ := h G hl hc hb
    exact G.sphereIntersection_iff.mp W.intersection

end JainFirst.Pairwise
