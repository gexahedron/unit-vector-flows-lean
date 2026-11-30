module

public import JainFirst.Unconditional.Polygon.SelectedGeometry
public import JainFirst.Unconditional.PSS.SelfNonzeroReduction
public import JainFirst.Unconditional.PSS.VertexProductClass
import all JainFirst.Floer.V4.GraphCountConstruction

/-!
# Self-nonvanishing on the literal source category of a selected geometry

For any `D` with `Polygon.SelectedGeometrySpec G D`, its source pullback
`S = V2.pullbackGeometry D some` and the literal category
`C = V3.monotoneCategory S fS w hdegree hboundary`:

* `selectedEdgeSelf_nontrivial`: the edge conjunct of `V4.SourceSelfNonzero C`, from the spec
  field `edgeSelfDegree` (Gate 6 R1) and the named fact that the edge self pair has a chord
  (`Nonempty (D.Generators (some .edge) (some .edge))`, not yet a spec field).
* `selectedSourceSelfNonzero`: `V4.SourceSelfNonzero C`, from the above and the two vertex
  inputs: the split transport (an isomorphism of the literal vertex Hom complex with a tensor
  product of factor complexes) and the one-factor statement. Both vertex inputs are open.

The character `w` and the parity/boundary proofs are arbitrary, as in the endpoint, which
quantifies over them.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer

namespace JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype E] {G : Graph V E}
  {D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)}

local notation "S" => V2.pullbackGeometry D (some : V2.Label → Option V2.Label)

/-- **Edge half on the literal source category of a selected geometry.** Conditional on the
spec field `edgeSelfDegree` (inside `hspec`) and on the existence of one edge self chord. -/
theorem selectedEdgeSelf_nontrivial (hspec : Polygon.SelectedGeometrySpec G D)
    (hne : Nonempty (D.Generators (some .edge) (some .edge)))
    [∀ X Y, Fintype ((S).Generators X Y)] (fS : V3.PositiveRigidFiniteness (S))
    (w : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ some) →+
      Additive Kˣ)
    (hdegree : V3.CountParity (S) fS) (hboundary : V3.WeightedBoundary (S) fS w) :
    Nontrivial ((V3.monotoneCategory (S) fS w hdegree hboundary).HomCohomology .edge .edge) :=
  monotoneCategory_selfNontrivial_of_even (S) fS w hdegree hboundary .edge
    hspec.edgeSelfDegree hne

/-- **Assembly of `SourceSelfNonzero` on the literal source category**, conditional on
`hspec` (field `edgeSelfDegree`), one edge self chord, the vertex split transport `hV` and the
one-factor statements `hF`. -/
theorem selectedSourceSelfNonzero (hspec : Polygon.SelectedGeometrySpec G D)
    (hne : Nonempty (D.Generators (some .edge) (some .edge)))
    [∀ X Y, Fintype ((S).Generators X Y)] (fS : V3.PositiveRigidFiniteness (S))
    (w : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ some) →+
      Additive Kˣ)
    (hdegree : V3.CountParity (S) fS) (hboundary : V3.WeightedBoundary (S) fS w)
    {n : ℕ} (Fv : Fin n → FloerTensor.PeriodicComplex K)
    (hV : Nonempty ((V3.monotoneCategory (S) fS w hdegree hboundary).homComplex .vertex .vertex ≅
      tensorSelfComplex n Fv))
    (hF : ∀ v, Nontrivial ((Fv v).homology 0)) :
    V4.SourceSelfNonzero (V3.monotoneCategory (S) fS w hdegree hboundary) :=
  sourceSelfNonzero_of_evenEdge_of_vertexTensor (S).degree _ hspec.edgeSelfDegree hne Fv hV hF

/-- General form of the surviving-class assembly for a count category on `V2.Label`. -/
theorem sourceSelfNonzero_of_evenEdge_of_split {G : V2.Label → V2.Label → Type}
    [∀ X Y, Fintype (G X Y)] (deg : ∀ X Y, G X Y → ZMod 2)
    (C : AInfinityCategory (FloerCountData.cochainQuiver (R := K) deg))
    (hR1 : ∀ g, deg .edge .edge g = 0) (hne : Nonempty (G .edge .edge))
    {ι : Type} [Fintype ι] [DecidableEq ι] {Cf : ι → Type} [∀ v, Fintype (Cf v)]
    [∀ v, DecidableEq (Cf v)] (e : G .vertex .vertex ≃ ∀ v, Cf v)
    (u : G .vertex .vertex → Kˣ) (d : ∀ v, Cf v → Cf v → K)
    (hd : ∀ x y, selfDifferential deg C .vertex (Finsupp.single x 1) y =
      (u x : K) * (u y : K)⁻¹ * splitCoeff d (e x) (e y))
    (c l : ∀ v, Cf v → K) (hc : ∀ v b, ∑ a', c v a' * d v a' b = 0)
    (hl : ∀ v a', ∑ b, d v a' b * l v b = 0) (hcl : ∀ v, ∑ a', c v a' * l v a' = 1)
    (hdeg : ∀ x, (∀ v, c v (e x v) ≠ 0) → deg .vertex .vertex x = 0) :
    V4.SourceSelfNonzero C :=
  ⟨homCohomology_nontrivial_of_even C .vertex
      (homComplex_homology_zero_nontrivial_of_split deg C .vertex e u d hd c l hc hl hcl hdeg),
    homCohomology_nontrivial_of_even_generators deg C .edge hR1 hne⟩

/-- **Assembly with the surviving-class vertex input.** `V4.SourceSelfNonzero` on the literal
source category from `hspec` (field `edgeSelfDegree`), one edge self chord, the literal
vertex split coefficient formula `hd` (an identification `e` of the vertex self chords with
tuples of factor chords and a unit gauge `u`), and one surviving class per factor
(`c v`, `l v`, `hc`, `hl`, `hcl`) whose product lies in degree `0` (`hdeg`). -/
theorem selectedSourceSelfNonzero_of_split (hspec : Polygon.SelectedGeometrySpec G D)
    (hne : Nonempty (D.Generators (some .edge) (some .edge)))
    [∀ X Y, Fintype ((S).Generators X Y)] (fS : V3.PositiveRigidFiniteness (S))
    (w : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G ∘ some) →+
      Additive Kˣ)
    (hdegree : V3.CountParity (S) fS) (hboundary : V3.WeightedBoundary (S) fS w)
    {ι : Type} [Fintype ι] [DecidableEq ι] {Cf : ι → Type} [∀ v, Fintype (Cf v)]
    [∀ v, DecidableEq (Cf v)] (e : (S).Generators .vertex .vertex ≃ ∀ v, Cf v)
    (u : (S).Generators .vertex .vertex → Kˣ) (d : ∀ v, Cf v → Cf v → K)
    (hd : ∀ x y, selfDifferential (S).degree (V3.monotoneCategory (S) fS w hdegree hboundary)
      .vertex (Finsupp.single x 1) y = (u x : K) * (u y : K)⁻¹ * splitCoeff d (e x) (e y))
    (c l : ∀ v, Cf v → K) (hc : ∀ v b, ∑ a', c v a' * d v a' b = 0)
    (hl : ∀ v a', ∑ b, d v a' b * l v b = 0) (hcl : ∀ v, ∑ a', c v a' * l v a' = 1)
    (hdeg : ∀ x, (∀ v, c v (e x v) ≠ 0) → (S).degree .vertex .vertex x = 0) :
    V4.SourceSelfNonzero (V3.monotoneCategory (S) fS w hdegree hboundary) :=
  sourceSelfNonzero_of_evenEdge_of_split (S).degree _ hspec.edgeSelfDegree hne e u d hd c l
    hc hl hcl hdeg

end JainFirst.Unconditional.PSS
