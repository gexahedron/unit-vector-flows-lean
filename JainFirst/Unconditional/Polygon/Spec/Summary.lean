module

public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
public import JainFirst.Unconditional.Polygon.Spec.EdgeSelfChords
public import JainFirst.Unconditional.Polygon.Spec.GateFacts
public import JainFirst.Unconditional.Polygon.Spec.PairRegularity
public import JainFirst.Unconditional.Polygon.Spec.Decoration

/-!
# Which fields of `SelectedGeometrySpec` are proved for `D⋆`

For the selected geometry `D⋆ a = selectedGeometry G φ a` (`Spec/SelectedPair.lean`) and
EVERY seed parameter `a`, the following fields of `SelectedGeometrySpec G (D⋆ a)` are proved:

| field | theorem |
| --- | --- |
| `coherence` | `selectedGeometry_perturbationCoherence` |
| `productBoundary` | `selectedGeometry_boundaryStructureAt` |
| `pairEnds` | `selectedGeometry_pairEnds` |
| `disjointZero` | `selectedGeometry_disjointZero` |
| `finiteGenerators` | `selectedGeometry_finiteGenerators` |
| `edgeSelfNonempty` | `selectedGeometry_edgeSelfNonempty` |

Also proved for every `a`: the endpoint's rows M3 and M4, `DirectSpecPremises G (D⋆ a)`
(`selectedGeometry_directSpecPremises`).

Version 1.3 (pair data, not spec fields): pair regularity acceptance of every pair at `δ⋆` from the
torus surjectivity input (`selectedGeometry_pairRegularityAcceptance`, Spec/PairRegularity.lean;
twelve pairs and the disjoint pair unconditionally), index parity of every pair
(`selectedPair_indexParityAcceptance`), the frozen round ends (`selectedPair_freezeSmooth_ends`),
and Gate 7 R0 at polygon level on torus label paths (`selectedGeometry_decorationInvariance_torus`).

Still open: `edgeSelfDegree` (package G2-A3; the determinant computation is recorded in the
state file) and the three count parities `countParity`, `countParitySource`,
`countParityTorus` (row M2, gate2-chain; for the generic parameter `a⋆` only).
`selectedGeometrySpec_of_open_fields` is the exact reduction of the whole specification to
these four fields. It is an intermediate result.
-/

public noncomputable section

open TauCeti

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Endpoint rows M3 and M4 for `D⋆ a`**, every seed parameter. -/
theorem selectedGeometry_directSpecPremises (a : V5.Native.HamiltonianSeedParameters) :
    DirectSpecPremises G (selectedGeometry G φ a) :=
  ⟨selectedGeometry_boundaryStructureAt G φ a none, selectedGeometry_disjointZero G φ a⟩

/-- **The specification of `D⋆ a` up to its four open fields** (edge self degree and the three
count parities). Every other field is proved for every seed parameter. -/
theorem selectedGeometrySpec_of_open_fields (a : V5.Native.HamiltonianSeedParameters)
    (hdeg : ∀ g : (selectedGeometry G φ a).Generators (some .edge) (some .edge),
      (selectedGeometry G φ a).degree (some .edge) (some .edge) g = 0)
    (hR : ∀ fR : V3.PositiveRigidFiniteness (selectedGeometry G φ a),
      V3.CountParity (selectedGeometry G φ a) fR)
    (hS : ∀ fS : V3.PositiveRigidFiniteness
        (V2.pullbackGeometry (selectedGeometry G φ a) (some : V2.Label → Option V2.Label)),
      V3.CountParity
        (V2.pullbackGeometry (selectedGeometry G φ a) (some : V2.Label → Option V2.Label)) fS)
    (hT : ∀ fT : V3.PositiveRigidFiniteness
        (V2.pullbackGeometry (selectedGeometry G φ a) (fun _ : Unit ↦ (none : Option V2.Label))),
      V3.CountParity
        (V2.pullbackGeometry (selectedGeometry G φ a) (fun _ : Unit ↦ (none : Option V2.Label)))
        fT) :
    SelectedGeometrySpec G (selectedGeometry G φ a) where
  coherence := selectedGeometry_perturbationCoherence G φ a
  productBoundary := selectedGeometry_boundaryStructureAt G φ a
  pairEnds := selectedGeometry_pairEnds G φ a
  disjointZero := selectedGeometry_disjointZero G φ a
  finiteGenerators := selectedGeometry_finiteGenerators G φ a
  countParity := hR
  countParitySource := hS
  countParityTorus := hT
  edgeSelfDegree := hdeg
  edgeSelfNonempty := selectedGeometry_edgeSelfNonempty G φ a

end JainFirst.Unconditional.Polygon
