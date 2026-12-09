module

public import JainFirst.Unconditional.PSS.SelfSurvivingClass
public import JainFirst.Unconditional.PSS.SelfNonzeroReduction
public import JainFirst.Unconditional.Final.DirectEndpoint
public import JainFirst.Unconditional.Polygon.Spec.EdgeSelfChords
import all JainFirst.Floer.V4.GraphCountConstruction

/-!
# Assembly of the endpoint obligation M5 (`DirectSelfNonzeroAt`)

For every input `i` and every geometry `D` on its graph, the obligation M5 of the main
acceptance test, `DirectSelfNonzeroAt i D fG fR fS fT`, follows from

* the edge self grading `∀ g, D.degree (some .edge) (some .edge) g = 0` (Gate 6 R1),
* one edge self chord (R1b), and
* the vertex half in one-class form `VertexSurvivingClassAt i D fG fS`: for every parity and
  weighted-boundary proof of the literal source pullback, a surviving even class
  (`SelfSurvivingClass`) of the literal vertex self complex of
  `V3.monotoneCategory S fS χ hdegree hboundary`, with the endpoint's own character
  `χ = CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift` (arbitrary lifts).

For the selected geometry `Polygon.selectedGeometry i.graph φ a`, R1b is proved
(`selectedGeometry_edgeSelfNonempty`); the remaining hypotheses are R1 and the vertex half.
This is an intermediate result: both remaining hypotheses are open.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.PaperFaithful

namespace JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

section Graph

variable (i : ClassesInput)
  (D : FloerGeometry (form := sphereProductForm (Dart i.Edge)) (V2.decoratedLabels i.graph))
  (fG : ∀ X Y, Fintype (D.Generators X Y))
  (fR : V3.PositiveRigidFiniteness D)
  (fS : V3.PositiveRigidFiniteness (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)))
  (fT : V3.PositiveRigidFiniteness (CO.universalGeometry i.graph D))

local notation "S" => V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
local notation "χ" => CO.sourceCharacter i.graph i.weight i.vertexLift i.edgeLift

/-- **The vertex half in one-class form.** For every parity and weighted-boundary proof of the
literal source pullback, the literal vertex self complex of the source category has a
surviving even class. -/
def VertexSurvivingClassAt : Prop :=
  letI : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  ∀ (hdegree : V3.CountParity (S) fS) (hboundary : V3.WeightedBoundary (S) fS χ),
    SelfSurvivingClass (S).degree (V3.monotoneCategory (S) fS χ hdegree hboundary) .vertex

/-- **M5 from the edge grading, one edge chord and the vertex surviving class.** -/
theorem directSelfNonzeroAt_of_survivingClass
    (hR1 : ∀ g : D.Generators (some .edge) (some .edge),
      D.degree (some .edge) (some .edge) g = 0)
    (hne : Nonempty (D.Generators (some .edge) (some .edge)))
    (hV : VertexSurvivingClassAt i D fG fS) :
    DirectSelfNonzeroAt i D fG fR fS fT := by
  unfold DirectSelfNonzeroAt
  intro hdegree hboundary _ _ _
  let : ∀ X Y, Fintype ((S).Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  exact ⟨homCohomology_nontrivial_of_even _ V2.Label.vertex
      (homComplex_homology_zero_nontrivial_of_survivingClass (S).degree _ V2.Label.vertex
        (hV hdegree hboundary)),
    homCohomology_nontrivial_of_even_generators (S).degree _ V2.Label.edge hR1 hne⟩

end Graph

/-- **M5 for the selected geometry.** For `D⋆ = Polygon.selectedGeometry i.graph φ a`, M5 holds
given the edge self grading R1 (spec field `edgeSelfDegree`, open) and the vertex half in
one-class form (open); one edge self chord is `selectedGeometry_edgeSelfNonempty`. -/
theorem selected_directSelfNonzeroAt (i : ClassesInput)
    (φ : ∀ v, Fin 3 ≃ i.graph.Incident v) (a : V5.Native.HamiltonianSeedParameters)
    (fG : ∀ X Y, Fintype ((Polygon.selectedGeometry i.graph φ a).Generators X Y))
    (fR : V3.PositiveRigidFiniteness (Polygon.selectedGeometry i.graph φ a))
    (fS : V3.PositiveRigidFiniteness
      (V2.pullbackGeometry (Polygon.selectedGeometry i.graph φ a)
        (some : V2.Label → Option V2.Label)))
    (fT : V3.PositiveRigidFiniteness
      (CO.universalGeometry i.graph (Polygon.selectedGeometry i.graph φ a)))
    (hR1 : ∀ g : (Polygon.selectedGeometry i.graph φ a).Generators (some .edge) (some .edge),
      (Polygon.selectedGeometry i.graph φ a).degree (some .edge) (some .edge) g = 0)
    (hV : VertexSurvivingClassAt i (Polygon.selectedGeometry i.graph φ a) fG fS) :
    DirectSelfNonzeroAt i (Polygon.selectedGeometry i.graph φ a) fG fR fS fT :=
  directSelfNonzeroAt_of_survivingClass i _ fG fR fS fT hR1
    (Polygon.selectedGeometry_edgeSelfNonempty i.graph φ a) hV

end JainFirst.Unconditional.PSS
