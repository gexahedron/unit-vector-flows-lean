module

public import JainFirst.Unconditional.Final.DirectConsumed
public import JainFirst.Unconditional.PSS.VertexProductLift
public import JainFirst.PaperFaithful.LocalModels
import all JainFirst.Unconditional.Final.DirectConsumed
import all JainFirst.Unconditional.Final.DirectEndpoint
import all JainFirst.Unconditional.Final.DirectAnalytic

/-!
# The consumed endpoint restricted to factorizing vertex lifts

The main acceptance test `DirectConsumedWitnessConstruction` quantifies over every
`i : ClassesInput`, including an arbitrary prescribed vertex lift `i.vertexLift`. The
evaluation of the literal source character on vertex disc classes through the trine lifts
(`PSS.sourceCharacter_disc_vertex`) needs the factorization identity
`PSS.VertexLiftFactorizes` of that lift; uniqueness of the lift evaluation on
`G.vertexBranePair` (vanishing of `H¹` of the vertex constraint with `Kˣ` coefficients) is
not formalized. This module adds the variant premise
`DirectConsumedLiftsWitnessConstruction`: the same body as the main acceptance test, required
only for inputs whose vertex lift factorizes in the enumeration
`PaperFaithful.incidentEnumeration`. Its endpoint
`jainFirstConjecture_of_directConsumedLiftsWitnesses` ends in the unchanged
`JainFirstConjecture`: the endpoint constructs such an input for every graph and weight
system (`PSS.exists_vertexLiftFactorizes`, the product of the trine lifts), and the main test
implies the variant (`directConsumedLiftsWitnessConstruction_of_directConsumed`).

The variant is a conditional theorem: its premise is open work.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3 JainFirst.PaperFaithful
open scoped BigOperators

namespace JainFirst.Unconditional

set_option autoImplicit false

/-- The vertex lift of the input factorizes through the trine lifts, in the enumeration
`incidentEnumeration i.graph i.cubic` of the darts at each vertex. -/
def ProductVertexLiftAt (i : ClassesInput) : Prop :=
  PSS.VertexLiftFactorizes i.graph (incidentEnumeration i.graph i.cubic) i.weight i.vertexLift

/-- **The restricted acceptance test.** The body of `DirectConsumedWitnessConstruction`,
required only for inputs with a factorizing vertex lift. -/
def DirectConsumedLiftsWitnessConstruction : Prop :=
  ∀ i : ClassesInput, ProductVertexLiftAt i →
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
      (fG : ∀ X Y, Fintype (D.Generators X Y))
      (hN : ConsumedGraphCompactifications i.graph i.cubic D),
      let fR := positiveRigidFiniteness_of_consumedCompactification D _ _ hN.1
      let fS := positiveRigidFiniteness_of_consumedCompactification _ _ _ hN.2.1
      let fT := positiveRigidFiniteness_of_consumedCompactification _ _ _ hN.2.2
      DirectCountPremises i.graph D fR fS fT ∧ DirectSpecPremises i.graph D ∧
        DirectWitnessesAt i D fG fR fS fT

/-- The main acceptance test implies the restricted one. -/
theorem directConsumedLiftsWitnessConstruction_of_directConsumed
    (h : DirectConsumedWitnessConstruction) : DirectConsumedLiftsWitnessConstruction :=
  fun i _ ↦ h i

/-- **The restricted endpoint.** The unchanged Jain target from the witnesses on inputs with
factorizing vertex lifts. -/
theorem jainFirstConjecture_of_directConsumedLiftsWitnesses
    (h : DirectConsumedLiftsWitnessConstruction) : JainFirstConjecture := by
  apply jainFirst_of_weightedSphereIntersection
  apply weightedSphereIntersection_of_small
  intro V E fV fE neE G hlo hc q he hq
  obtain ⟨-, ⟨βE⟩, _⟩ := exists_graph_lifts G hc q he hq
  obtain ⟨βV, hβV⟩ := PSS.exists_vertexLiftFactorizes G (incidentEnumeration G hc) q
    (PSS.vertexWeights_enum G (incidentEnumeration G hc) q hq)
  let i : ClassesInput :=
    { Vertex := V
      Edge := E
      vertexFintype := fV
      edgeFintype := fE
      edgeNonempty := neE
      graph := G
      loopless := hlo
      cubic := hc
      weight := q
      edgeWeights := he
      vertexWeights := hq
      vertexLift := βV
      edgeLift := βE }
  obtain ⟨D, fG, hN, hC, hspec, hW⟩ := h i hβV
  exact intersection_of_sourceOnlyWitnessesAt i D fG _ _
    (bubbleInclusive_of_consumedCompactification D _ _ hN.1)
    (bubbleInclusive_of_consumedCompactification _ _ _ hN.2.1)
    (sourceCountPremises_of_direct i.graph D _ _ _ hC) hspec
    (sourceOnlyWitnessesAt_of_directWitnessesAt i D fG _ _ _ hC.2.2 hspec.1
      (bubbleInclusive_of_consumedCompactification _ _ _ hN.2.2) hW)

end JainFirst.Unconditional
