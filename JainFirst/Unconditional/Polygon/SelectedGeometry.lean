module

public import JainFirst.Unconditional.Final.DirectAnalytic

/-!
# The specification of the selected graph geometry (Gate 2), version 1.2

Other gates state their theorems for an arbitrary `D` satisfying `SelectedGeometrySpec G D`.
Gate 2 owes a proof of `SelectedGeometrySpec G D⋆` for its selected datum `D⋆`, described in
`research/agents/gate2/SELECTED_GEOMETRY.md` (block perturbations with a generic Hamiltonian
seed parameter over the selected pair data, product structure `J₀` on every boundary, zero
Hamiltonian for a disjoint vertex/edge pair).

The specification is stated with existing predicates only. The selected datum itself is
`JainFirst.Unconditional.Polygon.selectedGeometry G φ a`
(`JainFirst/Unconditional/Polygon/Spec/SelectedPair.lean`); the fields proved so far for it are
collected in `JainFirst/Unconditional/Polygon/Spec/Summary.lean`.

Version 1.2 (29 Nov 2026): the legacy analytic field `interiorAnalytic` (V4 operator charts at
interior representatives, believed unsatisfiable as stated) is replaced by the three count
parities that the direct endpoint consumes (acceptance row M2), and the field
`edgeSelfNonempty` (Gate 6 R1b) is added. `directSpecPremises_of_spec` and
`directCountPremises_of_spec` give the endpoint's rows M3, M4 and M2. The chart-level analytic
contract (gate2-chain, `Polygon/Chart/Slice.lean`: `RegularSliceRepresentatives`,
`UnaryCountParity`, `countParity_of_regularSliceRepresentatives`) feeds the parity fields; it
is not itself a field.
-/

public noncomputable section

open TauCeti
open JainFirst.Floer

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon

variable {V E : Type} [Fintype V] [Fintype E]

/-- What every other gate may assume about the selected geometry `D` of a graph `G`. -/
structure SelectedGeometrySpec (G : Graph V E)
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)) : Prop where
  /-- P4, P5, P7: `PerturbationCore` (end matching, zero boundary one-form, positive Möbius
  equivariance), smooth domain dependence, boundary-node consistency, Seidel consistency. -/
  coherence : V4.PerturbationCoherence D
  /-- P3, N06: the product structure `J₀` at every boundary point of every positive-arity
  polygon, for all four labels. -/
  productBoundary : ∀ a : Option V2.Label,
    V4.BoundaryStructureAt D a (V4.potentialProductStructure (Dart E))
  /-- Every pair structure equals `J₀` at both boundary times. -/
  pairEnds : ∀ (a b : Option V2.Label) (x : Dart E → UnitSphere),
    (D.pairData a b).complexStructure.tangentEndomorphism (0, x) =
        (V4.potentialProductStructure (Dart E)).toEndomorphism x ∧
      (D.pairData a b).complexStructure.tangentEndomorphism (1, x) =
        (V4.potentialProductStructure (Dart E)).toEndomorphism x
  /-- N07: zero pair Hamiltonian for a disjoint vertex/edge pair. -/
  disjointZero : V4.DisjointPairHamiltonian G D
  /-- P1 (finiteness part): finitely many chords for every ordered label pair. -/
  finiteGenerators : ∀ X Y, Finite (D.Generators X Y)
  /-- M2 (`D`): the positive counts respect the degree, for the (unique up to proof
  irrelevance) finiteness proof. -/
  countParity : ∀ fR : V3.PositiveRigidFiniteness D, V3.CountParity D fR
  /-- M2 (source pullback `S`). -/
  countParitySource :
    ∀ fS : V3.PositiveRigidFiniteness (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)),
      V3.CountParity (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)) fS
  /-- M2 (universal torus pullback `T`). -/
  countParityTorus :
    ∀ fT : V3.PositiveRigidFiniteness
        (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))),
      V3.CountParity (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))) fT
  /-- Gate 6 R1: the edge self chords have even degree. -/
  edgeSelfDegree : ∀ g : D.Generators (some .edge) (some .edge),
    D.degree (some .edge) (some .edge) g = 0
  /-- Gate 6 R1b: the edge self pair has a chord (positive control for `edgeSelfDegree`). -/
  edgeSelfNonempty : Nonempty (D.Generators (some .edge) (some .edge))

omit [Fintype V] in
/-- The specification supplies the endpoint's rows M3 and M4 (`DirectSpecPremises`). -/
theorem directSpecPremises_of_spec {G : Graph V E}
    {D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)}
    (h : SelectedGeometrySpec G D) : DirectSpecPremises G D :=
  ⟨h.productBoundary none, h.disjointZero⟩

omit [Fintype V] in
/-- The specification supplies the endpoint's row M2 (`DirectCountPremises`), for any
finiteness proofs. -/
theorem directCountPremises_of_spec {G : Graph V E}
    {D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)}
    (h : SelectedGeometrySpec G D) (fR : V3.PositiveRigidFiniteness D)
    (fS : V3.PositiveRigidFiniteness (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)))
    (fT : V3.PositiveRigidFiniteness
      (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label)))) :
    DirectCountPremises G D fR fS fT :=
  ⟨h.countParity fR, h.countParitySource fS, h.countParityTorus fT⟩

end JainFirst.Unconditional.Polygon
