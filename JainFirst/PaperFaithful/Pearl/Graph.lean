module

public import JainFirst.PaperFaithful.Pearl.LocalConstruction
public import JainFirst.PaperFaithful.Coefficients
public import JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Counted local PSS acceptance on the actual residual source category

This specialization fixes the literal source pullback and its prescribed character,
`sourceWeight` transported to those supports. The comparison weight is fixed by these data.
`SourceCountedLocalModels` remains an OPEN
construction/adaptation proposition. Fixing the actual source category does not
construct native pearl or PSS solutions realizing the supplied count presentations.

CE04 is the finite count-presentation existence. AD04 comprises the exact lower local
acceptances in `TriangleAccepted` and `AntidiagonalAccepted`. AD05/AD06 comprise the
six equations for each of the two counted comparison presentations, including the
split-product/continuation transport to this particular global source category.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (hc : G.Cubic) (q : Dart E → Kˣ)
  (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
  [fG : ∀ X Y, Fintype (D.Generators X Y)]

/-- CE01, construction-existence. The literal source pullback of the actual datum. -/
abbrev graphSourceGeometry :=
  V2.pullbackGeometry D (some : V2.Label → Option V2.Label)

/-- DS01/AD05, adaptation. The fixed source character transported to the literal
pullback's support expression. This is the existing V4 pinned character, with no new
choice of lifts, reference caps, or open-end evaluations. -/
abbrev graphSourceCharacter := V4.pinnedSourceWeight G q βV βE (criticalLift G q)

omit [Fintype V] in
/-- DS01/AD05, adaptation. The transported character is exactly `sourceWeight` on the
same class transported along the proved equality of support families. -/
theorem graphSourceCharacter_apply
    (B : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ some)) :
    graphSourceCharacter G q βV βE B = sourceWeight G q βV βE
      (cast (congrArg (fun L ↦ ↥(PolygonClass (TopCat.of (Dart E → UnitSphere)) L))
        (V4.decoratedLabels_some G)) B) :=
  V4.pinnedSourceWeight_apply G q βV βE (criticalLift G q) B

local instance sourceGenerators (X Y : V2.Label) :
    Fintype ((graphSourceGeometry G D).Generators X Y) :=
  fG (some X) (some Y)

variable
  (fSource : PositiveRigidFiniteness
    (graphSourceGeometry G D))
  (hdegree : CountParity
    (graphSourceGeometry G D) fSource)
  (hboundary : WeightedBoundary
    (graphSourceGeometry G D) fSource
      (graphSourceCharacter G q βV βE))
  {GPV GFV GPE GFE : ZMod 2 → Type}
  [∀ i, Fintype (GPV i)] [∀ i, Fintype (GFV i)]
  [∀ i, Fintype (GPE i)] [∀ i, Fintype (GFE i)]

/-- CE04/AD04/AD05/AD06, construction-existence and adaptation. Exact acceptance for the
actual residual source category, with its common cocycle/brane character fixed. Native
realization and all displayed analytic acceptances remain open. -/
def SourceCountedLocalModels : Prop :=
  CountedLocalModels (GPV := GPV) (GFV := GFV) (GPE := GPE) (GFE := GFE)
    (monotoneCategory
      (graphSourceGeometry G D) fSource
      (graphSourceCharacter G q βV βE) hdegree hboundary)
    (graphSourceCharacter G q βV βE)
    (vertexWeights G hc q) (vertexWeights_inverse_sum G hc q hq)
    (fun e : Fin (Fintype.card E) ↦ q ((Fintype.equivFin E).symm e, false))

/-- DS07/AD04/AD05/AD06, adaptation. This supplies exactly `hlocal` on the actual source
category in the residual root. It assumes the lower count acceptances, never the desired
`GraphLocalPearlModels` field or the source-nonvanishing conclusion. -/
theorem graphLocalPearlModels_of_sourceCountedLocalModels
    (h : SourceCountedLocalModels (GPV := GPV) (GFV := GFV) (GPE := GPE) (GFE := GFE)
      G hc q hq βV βE D fSource hdegree hboundary) :
    GraphLocalPearlModels G hc q hq
      (monotoneCategory
        (graphSourceGeometry G D) fSource
        (graphSourceCharacter G q βV βE) hdegree hboundary) :=
  graphLocalPearlModels_of_countedLocalModels _ (graphSourceCharacter G q βV βE) G hc q hq h

end JainFirst.PaperFaithful.Pearl
