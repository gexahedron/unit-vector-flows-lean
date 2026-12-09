module

public import JainFirst.GraphBranes
public import JainFirst.Reduction

/-!
# Twisting classes for the graph application

The analytic constructions can use small types. Transporting the graph and
its given weights to finite ordinal types preserves the precise intersection
statement in every universe.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Floer

/-- The coefficient field of the weighted Floer complexes. -/
abbrev K := AlgebraicClosure (ZMod 2)

/-- The twisting class prescribed by the weights on the sphere factors. -/
abbrev twistingClass {D : Type} [Fintype D] (q : D → Kˣ) :=
  sphereBackground K q

/-- The chosen lift of the twisting class to an ambient-boundary pair. -/
abbrev Lift (P : TopPair.{0})
    (χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) P.fst) :=
  BackgroundBrane P (ModuleCat.of ℤ (Additive Kˣ)) χ

/-- For each given system of compatible weights, the two graph constraints admit lifts of
the same ambient twisting class. The lift on a local triangle may be chosen with disc
weights summing to zero. -/
theorem exists_graph_lifts {V E : Type} [Fintype E] (G : Graph V E)
    (hc : G.Cubic) (q : Dart E → Kˣ) (he : ∀ e, q (e, false) = q (e, true))
    (hv : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) :
    Nonempty (Lift G.vertexBranePair (twistingClass q)) ∧
    Nonempty (Lift (Graph.edgeBranePair E) (twistingClass q)) ∧
    ∀ (v : V) (φ : Fin 3 ≃ G.Incident v), ∃ b : Fin 3 → Kˣ,
      (∑ i, (b i : K)) = 0 ∧
      ∃ β : Lift trinePair (trineSphereBackground (fun i ↦ q (φ i).val)),
        ∀ i, β.evaluate (trineDiagonalBasis i) = Additive.ofMul (b i) := by
  obtain ⟨⟨bV, hbV⟩, ⟨bE, hbE⟩⟩ :=
    G.exists_relative_sphereBackground hc K q (fun e ↦ (he e).symm)
  refine ⟨⟨⟨bV, hbV⟩⟩, ⟨⟨bE, hbE⟩⟩, fun v φ ↦ ?_⟩
  let := Fintype.ofFinite (G.Incident v)
  obtain ⟨b, hb, β, _, hβ⟩ :=
    exists_trineBackgroundBrane (fun i ↦ q (φ i).val)
      ((φ.sum_comp fun d ↦ (↑(q d.val) : K)⁻¹).trans (hv v))
  exact ⟨b, hb, β, hβ⟩

section Reindex

universe u v

variable {V : Type u} {E : Type v} {V' E' : Type} (G : Graph V E)
  (ev : V ≃ V') (ee : E ≃ E')

private def reindexed : Graph V' E' :=
  ⟨ev ∘ G.tail ∘ ee.symm, ev ∘ G.head ∘ ee.symm⟩

private def dartEquiv : Dart E ≃ Dart E' := ee.prodCongr (Equiv.refl Bool)

private theorem vertex_reindexed (d : Dart E) :
    (reindexed G ev ee).vertex (dartEquiv ee d) = ev (G.vertex d) := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [dartEquiv, reindexed, Graph.vertex]

private def incidentEquiv (v : V) :
    G.Incident v ≃ (reindexed G ev ee).Incident (ev v) :=
  (dartEquiv ee).subtypeEquiv (fun d ↦ by
    rw [vertex_reindexed]
    exact ev.injective.eq_iff.symm)

end Reindex

/-- A proof of the weighted intersection on small graph types suffices in every universe,
with the same weights transported along the dart equivalence. -/
theorem weightedSphereIntersection_of_small (h : WeightedSphereIntersection.{0}) :
    WeightedSphereIntersection.{v} := by
  intro V E _ _ _ G hlo hc q he hv
  let ev := Fintype.equivFin V
  let ee := Fintype.equivFin E
  let G' := reindexed G ev ee
  let : Nonempty (Fin (Fintype.card E)) := Nonempty.map ee inferInstance
  let q' := q ∘ (dartEquiv ee).symm
  have hlo' : G'.Loopless := fun e hp ↦ hlo (ee.symm e) (ev.injective hp)
  have hc' : G'.Cubic := by
    intro v'
    obtain ⟨v, rfl⟩ := ev.surjective v'
    exact (Nat.card_congr (incidentEquiv G ev ee v)).symm.trans (hc v)
  have he' (e : Fin (Fintype.card E)) : q' (e, false) = q' (e, true) := he (ee.symm e)
  have hv' (v' : Fin (Fintype.card V)) :
      letI := Fintype.ofFinite (G'.Incident v')
      ∑ d : G'.Incident v', (↑(q' d.val) : K)⁻¹ = 0 := by
    obtain ⟨v, rfl⟩ := ev.surjective v'
    let := Fintype.ofFinite (G.Incident v)
    let := Fintype.ofFinite (G'.Incident (ev v))
    rw [← (incidentEquiv G ev ee v).sum_comp]
    simpa [q', incidentEquiv] using hv v
  obtain ⟨u, huV, huE⟩ := h G' hlo' hc' q' he' hv'
  refine ⟨u ∘ dartEquiv ee, ?_, ?_⟩
  · intro v
    let := Fintype.ofFinite (G.Incident v)
    let := Fintype.ofFinite (G'.Incident (ev v))
    simpa [incidentEquiv] using
      ((incidentEquiv G ev ee v).sum_comp (fun d ↦ (u d.val : Vec3))).trans (huV (ev v))
  · intro e
    exact huE (ee e)

end JainFirst.Floer
