module

public import JainFirst.Unconditional.Final.DirectEndpoint
import all JainFirst.Unconditional.Final.DirectEndpoint
import all JainFirst.Unconditional.Final.DirectAnalytic
import all JainFirst.PaperFaithful.RootNative
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations

/-!
# The direct endpoint with the consumed compactification acceptances

`DirectConsumedWitnessConstruction` is `DirectWitnessConstruction` with one change: each of
the three native compactifications (of `D`, of its literal source pullback `S` and of its
literal universal pullback `T`) is required only in its consumed form
`ConsumedCompactificationAcceptance` (finite realized classes at positive arities and the
full-building compactification), without the stable-extraction conjunct, which no consumer
reads. The count premises, the specification facts and the three witness obligations, with
all five universally quantified hypotheses (including the universal-torus parity and ring
boundary), are literally those of `DirectWitnessConstruction`.

It sits between the two existing premises:
`DirectWitnessConstruction → DirectConsumedWitnessConstruction → SourceOnlyWitnessConstruction`,
and the unchanged `JainFirstConjecture` follows from it. Conditional theorems only.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open scoped BigOperators

namespace JainFirst.Unconditional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)

/-- The consumed parts of the three native compactifications of
`PaperFaithful.GraphNativeCompactifications`, on `D` and its literal source and universal
pullbacks, with the same product structure and Maslov functions. -/
@[expose] def ConsumedGraphCompactifications
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)) : Prop :=
  ConsumedCompactificationAcceptance D
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (decoratedMaslov G hc) ∧
    ConsumedCompactificationAcceptance
      (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (pullbackSourceMaslov G hc) ∧
    ConsumedCompactificationAcceptance
      (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label)))
      (fun _ ↦ V4.potentialProductStructure (Dart E))
      (fun _ ↦ decoratedMaslov G hc none)

theorem consumedGraphCompactifications_of_graph
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (h : GraphNativeCompactifications G hc D) : ConsumedGraphCompactifications G hc D :=
  ⟨consumedCompactificationAcceptance_of_native D _ _ h.1,
    consumedCompactificationAcceptance_of_native _ _ _ h.2.1,
    consumedCompactificationAcceptance_of_native _ _ _ h.2.2⟩

end Graph

/-- **The main acceptance test.** `DirectWitnessConstruction` with the three consumed
compactification acceptances in place of the three native ones; `fR fS fT` are derived from
them by `positiveRigidFiniteness_of_consumedCompactification`. -/
@[expose] def DirectConsumedWitnessConstruction : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : ConsumedGraphCompactifications i.graph i.cubic D),
      let fR := positiveRigidFiniteness_of_consumedCompactification D _ _ hN.1
      let fS := positiveRigidFiniteness_of_consumedCompactification _ _ _ hN.2.1
      let fT := positiveRigidFiniteness_of_consumedCompactification _ _ _ hN.2.2
      DirectCountPremises i.graph D fR fS fT ∧ DirectSpecPremises i.graph D ∧
        DirectWitnessesAt i D fG fR fS fT

/-- The briefed premise implies the consumed one: only stable extraction is forgotten. -/
theorem directConsumedWitnessConstruction_of_directWitnessConstruction
    (h : DirectWitnessConstruction) : DirectConsumedWitnessConstruction := by
  intro i
  obtain ⟨D, fG, hN, hC, hspec, hW⟩ := h i
  exact ⟨D, fG, consumedGraphCompactifications_of_graph i.graph i.cubic D hN, hC, hspec, hW⟩

/-- The consumed premise implies the source-only one: the universal pullback supplies only
the hypotheses offered to the witness. -/
theorem sourceOnlyWitnessConstruction_of_directConsumedWitnessConstruction
    (h : DirectConsumedWitnessConstruction) : SourceOnlyWitnessConstruction := by
  intro i
  obtain ⟨D, fG, hN, hC, hspec, hW⟩ := h i
  exact ⟨D, fG, ⟨hN.1, hN.2.1⟩, sourceCountPremises_of_direct i.graph D _ _ _ hC, hspec,
    sourceOnlyWitnessesAt_of_directWitnessesAt i D fG _ _ _ hC.2.2 hspec.1
      (bubbleInclusive_of_consumedCompactification _ _ _ hN.2.2) hW⟩

/-- **The direct endpoint with consumed compactifications.** -/
theorem jainFirstConjecture_of_directConsumedWitnesses
    (h : DirectConsumedWitnessConstruction) : JainFirstConjecture :=
  jainFirstConjecture_of_sourceOnlyWitnesses
    (sourceOnlyWitnessConstruction_of_directConsumedWitnessConstruction h)

end JainFirst.Unconditional
