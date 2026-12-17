module

public import JainFirst.PaperFaithful.Coefficients
public import JainFirst.Floer.V4.Cards.PotentialTorus
import all JainFirst.Floer.V4.Cards.PotentialTorus
import all JainFirst.Floer.V4.Cards.PotentialTorusModuli
import all JainFirst.Floer.V4.Cards.PotentialTransport
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V3.Cards.NormalizationCoordinates
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Actual critical and universal torus potentials at the fixed product structure

The integrated hemisphere equivalence supplies finite actual evaluation fibres. Together
with the constructed coefficient normalization it proves both disc-potential clauses of
the V4 root. No closed--open identification or torus self-Floer computation is asserted.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

variable {V E : Type} [Fintype E] (G : Graph V E) (q : Dart E → Kˣ)

/-- The actual product-complex Maslov-two torus evaluation fibres are finite. -/
theorem torus_product_fibres_finite (p : cliffordTorus (Dart E)) :
    Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
      (torusMaslov (torusCoordinates (E := E)) TorusCoordinates_holds) p) :=
  V4.finite_torusProductEvaluationFiber (Fintype.equivFin (Dart E)).symm
    (torusCoordinates (E := E)) TorusCoordinates_holds p

/-- Both torus disc-potential clauses follow from the actual product boundary data.
The two sums use the same constructed relative evaluations and finite evaluation fibres. -/
theorem torus_potentials_product
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hT : V4.BoundaryStructureAt D (some .torus) (V4.potentialProductStructure (Dart E)))
    (hU : V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E))) :
    V4.CriticalTorusPotentialZero G q (criticalLift G q) D (torusCoordinates (E := E))
      TorusCoordinates_holds (V4.potentialProductStructure (Dart E))
      (torus_product_fibres_finite (E := E)) ∧
    (letI := torus_product_fibres_finite (E := E)
      ∀ p : cliffordTorus (Dart E),
        @ringDiscPotential _ _ (Dart E → UnitSphere) (Option V2.Label) _ _ _
          (sphereProductModel (Dart E)) _ _ _ (V2.decoratedLabels G)
          (EquatorJacobian.Completion (criticalRoots q)) _ (completedWeight G q βV βE)
          none (V4.potentialProductStructure (Dart E))
          (V4.transportDiscMaslov (V4.potential_torus_support G)
            (torusMaslov (torusCoordinates (E := E)) TorusCoordinates_holds))
          (V4.transportDiscPoint (V4.potential_torus_support G) p)
          (V4.finite_maslovTwoEvaluationFiber_transport (V4.potential_torus_support G)
            (V4.potentialProductStructure (Dart E))
            (torusMaslov (torusCoordinates (E := E)) TorusCoordinates_holds) p) =
          completedPotential q) := by
  obtain ⟨_, _, hperiod, hlift, hcritical, hbase, hpinned⟩ :=
    coefficient_normalization G q βV βE
  refine ⟨V4.criticalTorusPotentialZero_product G q (criticalRoots q)
    (torusCoordinates (E := E)) TorusCoordinates_holds (criticalLift G q)
    (universalLift q) (boundaryWinding G) hperiod hlift D hT (criticalRoots_sq q)
    hcritical (torus_product_fibres_finite (E := E)), ?_⟩
  let := torus_product_fibres_finite (E := E)
  intro p
  exact V4.ringDiscPotential_product_eq_potential G q (criticalRoots q)
    (torusCoordinates (E := E)) TorusCoordinates_holds (criticalLift G q)
    (universalLift q) (boundaryWinding G) hperiod hlift βV βE (baseWeight G q βV βE)
    (completedWeight G q βV βE) hbase hpinned D hU p

end JainFirst.PaperFaithful
