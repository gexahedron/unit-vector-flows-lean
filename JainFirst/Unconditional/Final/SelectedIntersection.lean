module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.Floer.V3.PositiveCounts
public import JainFirst.Floer.V4.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V4.GraphCountConstruction

/-!
# Weighted Lagrangian intersection on the selected Floer data

Manuscript v2, §3 (the last step of the intersection theorem) and §5: a nonzero mixed Floer
cohomology group of the vertex and edge branes forces the two constraint Lagrangians to meet.

* `intersection_of_mixed_nontrivial`: for any graph geometry `D` with the disjoint-pair
  Hamiltonian convention, any finiteness witness, parity and weighted boundary identity on the
  literal source pullback `S`, and any weight, nontrivial mixed cohomology of the counted category
  gives a common point of the vertex and edge constraints. If the constraints were disjoint, the
  mixed pair Hamiltonian would vanish, its chords would be intersection points, and the mixed
  complex would have no generator (`V3.intersection_of_nontrivial`).
* `selectedGeometry_intersection_of_mixed_nontrivial`: the same for the selected geometry
  `Polygon.selectedGeometry G φ a` of the campaign, for every seed parameter, where the
  disjoint-pair comparison is the proved `Polygon.selectedGeometry_disjointZero`. No hypothesis on
  the geometry remains.
-/

public noncomputable section

open TauCeti
open JainFirst.Floer JainFirst.Floer.V3

namespace JainFirst.Unconditional.Final

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

local notation "Src" D => V2.pullbackGeometry D (some : V2.Label → Option V2.Label)

omit [Fintype V] in
/-- **Nonzero mixed cohomology forces intersection**, for any graph geometry with the
disjoint-pair Hamiltonian convention. -/
theorem intersection_of_mixed_nontrivial
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    [∀ X Y, Fintype ((Src D).Generators X Y)]
    (fS : PositiveRigidFiniteness (Src D))
    {k : Type} [Field k] [CharP k 2]
    (w : PolygonClass (TopCat.of _) _ →+ Additive kˣ)
    (hd : CountParity (Src D) fS) (hb : WeightedBoundary (Src D) fS w)
    (hzero : V4.DisjointPairHamiltonian G D)
    (h : Nontrivial ((monotoneCategory (Src D) fS w hd hb).HomCohomology .vertex .edge)) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  by_contra hn
  exact hn (intersection_of_nontrivial (Src D) fS w hd hb .vertex .edge (hzero hn) h)

variable (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Weighted Lagrangian intersection on the selected data.** For the selected geometry and
every seed parameter, nontrivial mixed cohomology of the counted source category gives a common
point of the vertex and edge constraints. -/
theorem selectedGeometry_intersection_of_mixed_nontrivial
    (a : V5.Native.HamiltonianSeedParameters)
    [∀ X Y, Fintype ((Src (Polygon.selectedGeometry G φ a)).Generators X Y)]
    (fS : PositiveRigidFiniteness (Src (Polygon.selectedGeometry G φ a)))
    {k : Type} [Field k] [CharP k 2]
    (w : PolygonClass (TopCat.of _) _ →+ Additive kˣ)
    (hd : CountParity (Src (Polygon.selectedGeometry G φ a)) fS)
    (hb : WeightedBoundary (Src (Polygon.selectedGeometry G φ a)) fS w)
    (h : Nontrivial ((monotoneCategory (Src (Polygon.selectedGeometry G φ a)) fS w hd hb).HomCohomology
      .vertex .edge)) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty :=
  intersection_of_mixed_nontrivial G _ fS w hd hb (Polygon.selectedGeometry_disjointZero G φ a) h

end JainFirst.Unconditional.Final
