module

public import JainFirst.Floer.GraphWeights
public import JainFirst.LiftUniqueness
public import JainFirst.RelativeEvaluation
public import JainFirst.Unconditional.PSS.NarySplitVertex
public import JainFirst.PaperFaithful.CO.GraphMaps
public import JainFirst.Floer.SplitProductCounts
public import JainFirst.PaperFaithful.Pearl.GraphSourceSelfChordCaps
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.TrineRelativeBackground
import all JainFirst.BackgroundRestriction

/-!
# The product vertex lift and the character on vertex disc classes (Gate 6, G6-T (d))

For a graph `G`, an enumeration `φ v : Fin 3 ≃ G.Incident v` and weights `q`:

* `vertexBlockRestrict G φ v : G.vertexBranePair ⟶ trinePair`, the literal map of pairs
  `x ↦ (x (φ v 0), x (φ v 1), x (φ v 2))` (the vertex constraint is the product of the block
  trines).
* `productVertexLift G φ q γ`: the sum over the vertices of the pullbacks of trine lifts
  `γ v` along the block restrictions. It is a lift of the literal twisting class
  (`sum_pullback_trineSphereBackground`), and it evaluates as the sum of the factor
  evaluations (`productVertexLift_evaluate`).
* `VertexLiftFactorizes G φ q βV`: the evaluation identity
  `βV.evaluate z = ∑ v, (γ v).evaluate (ρ_v z)` for every family of trine lifts `γ` and
  every relative class `z`. It holds for every product lift
  (`vertexLiftFactorizes_productVertexLift`, using uniqueness of the trine lift in
  characteristic two), so a vertex lift with this identity exists for every compatible
  weight system (`exists_vertexLiftFactorizes`).
* `sourceCharacter_disc_vertex`: for such a lift, the literal source character of the
  endpoint, `CO.sourceCharacter G q βV βE`, on the disc class of `z` at the vertex label is
  the sum (product in `Kˣ`) of the trine-lift evaluations of the block restrictions of `z`.

Uniqueness of the lift evaluation on `G.vertexBranePair` itself (vanishing of
`H¹(vertexConstraint; Kˣ)`) is NOT proved here; on the images of the factor insertions it
is `Graph.evaluate_vertexBraneFactor`.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer JainFirst.PaperFaithful

set_option autoImplicit false

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The three dart coordinates of a vertex, as a map to the trine product. -/
def vertexBlockMap (v : V) : C(Dart E → UnitSphere, TrineProduct) :=
  (ContinuousMap.eval (φ v 0).val).prodMk
    ((ContinuousMap.eval (φ v 1).val).prodMk (ContinuousMap.eval (φ v 2).val))

omit [Fintype E] in
theorem trineSphereProjection_comp_vertexBlockMap (v : V) (i : Fin 3) :
    (trineSphereProjection i).comp (vertexBlockMap G φ v) =
      ContinuousMap.eval (φ v i).val := by
  apply ContinuousMap.ext
  intro x
  change trineSphereProjection i (vertexBlockMap G φ v x) = x (φ v i).val
  rw [trineSphereProjection_apply]
  fin_cases i <;> rfl

theorem vertexBlockMap_mem (v : V) (x : G.vertexConstraint) :
    vertexBlockMap G φ v x.val ∈ {p : TrineProduct | trineMomentCoordinates p = 0} := by
  apply (trineMomentCoordinates_eq_zero_iff_mem_trine _).2
  have h := ((G.mem_vertexConstraint_iff_trine φ x.val).1 x.property) v
  convert h using 1
  funext i
  fin_cases i <;> rfl

/-- **The block restriction at a vertex**, a literal map of pairs
`(Dart E → S², vertexConstraint) ⟶ (S² × S² × S², trine)`. -/
def vertexBlockRestrict (v : V) : G.vertexBranePair ⟶ trinePair :=
  TopPair.ofHom (TopCat.ofHom (vertexBlockMap G φ v))
    (TopCat.ofHom ⟨fun x ↦ ⟨vertexBlockMap G φ v x.val, vertexBlockMap_mem G φ v x⟩,
      ((vertexBlockMap G φ v).continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext; rfl)

theorem vertexBlockRestrict_fst (v : V) :
    TopPair.Hom.fst (vertexBlockRestrict G φ v) = TopCat.ofHom (vertexBlockMap G φ v) :=
  rfl

private theorem pullbackTwo_comp' (M : ModuleCat.{0} ℤ) {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (a : CohomologyTwo M Z) :
    pullbackTwo M (g.comp f) a = pullbackTwo M f (pullbackTwo M g a) := by
  have h := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := M)
    (TopCat.ofHom f) (TopCat.ofHom g) 2
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a

/-- The block pullbacks of the trine backgrounds sum to the literal twisting class. -/
theorem sum_pullback_trineSphereBackground [Fintype V] (q : Dart E → Kˣ) :
    ∑ v, TopCat.singularCohomologyMap (TopPair.Hom.fst (vertexBlockRestrict G φ v)) 2
        (trineSphereBackground (fun i ↦ q (φ v i).val)) = twistingClass q := by
  have h1 : ∀ v, TopCat.singularCohomologyMap (TopPair.Hom.fst (vertexBlockRestrict G φ v)) 2
      (trineSphereBackground (fun i ↦ q (φ v i).val)) =
      ∑ i : Fin 3, pullbackTwo (ModuleCat.of ℤ (Additive Kˣ))
        (ContinuousMap.eval (X := fun _ : Dart E ↦ UnitSphere) (φ v i).val)
        (sphereClassOfUnit K (q (φ v i).val)) := by
    intro v
    rw [vertexBlockRestrict_fst]
    change pullbackTwo (ModuleCat.of ℤ (Additive Kˣ)) (vertexBlockMap G φ v)
      (trineSphereBackground (fun i ↦ q (φ v i).val)) = _
    rw [trineSphereBackground, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pullbackTwo_comp', trineSphereProjection_comp_vertexBlockMap]
  refine (Finset.sum_congr rfl fun v _ ↦ h1 v).trans ?_
  rw [twistingClass, sphereBackground, summedSphereClass, ← (vertexDartEquiv G φ).sum_comp,
    Fintype.sum_sigma]
  rfl

/-- **The product vertex lift**: the sum of the block pullbacks of trine lifts. -/
def productVertexLift [Fintype V] (q : Dart E → Kˣ)
    (γ : ∀ v, Lift trinePair (trineSphereBackground (fun i ↦ q (φ v i).val))) :
    Lift G.vertexBranePair (twistingClass q) :=
  ⟨∑ v, ((γ v).pullback (vertexBlockRestrict G φ v)).val, by
    rw [map_sum]
    rw [Finset.sum_congr rfl fun v _ ↦ ((γ v).pullback (vertexBlockRestrict G φ v)).property]
    exact sum_pullback_trineSphereBackground G φ q⟩

/-- The product lift evaluates as the sum of the factor evaluations of the block
restrictions. -/
theorem productVertexLift_evaluate [Fintype V] (q : Dart E → Kˣ)
    (γ : ∀ v, Lift trinePair (trineSphereBackground (fun i ↦ q (φ v i).val)))
    (z : ↥(G.vertexBranePair.singularHomology Zₘ 2)) :
    (productVertexLift G φ q γ).evaluate z =
      ∑ v, (γ v).evaluate (TopPair.singularHomologyMap (vertexBlockRestrict G φ v) Zₘ 2 z) := by
  change (G.vertexBranePair.singularKronecker ℤ 2
    (∑ v, ((γ v).pullback (vertexBlockRestrict G φ v)).val)).hom z = _
  rw [map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  exact BackgroundBrane.evaluate_pullback (γ v) (vertexBlockRestrict G φ v) z

/-- **The factorization identity of a vertex lift**: for every family of trine lifts, the
lift evaluates every relative class as the sum of the trine evaluations of its block
restrictions. -/
def VertexLiftFactorizes [Fintype V] (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q)) : Prop :=
  ∀ (γ : ∀ v, Lift trinePair (trineSphereBackground (fun i ↦ q (φ v i).val)))
    (z : ↥(G.vertexBranePair.singularHomology Zₘ 2)),
    βV.evaluate z =
      ∑ v, (γ v).evaluate (TopPair.singularHomologyMap (vertexBlockRestrict G φ v) Zₘ 2 z)

/-- Every product lift has the factorization identity (the trine lifts are unique in
characteristic two, `trineBackgroundBrane_subsingleton`). -/
theorem vertexLiftFactorizes_productVertexLift [Fintype V] (q : Dart E → Kˣ)
    (γ : ∀ v, Lift trinePair (trineSphereBackground (fun i ↦ q (φ v i).val))) :
    VertexLiftFactorizes G φ q (productVertexLift G φ q γ) := by
  intro γ' z
  have h : γ' = γ := funext fun v ↦ (trineBackgroundBrane_subsingleton _).elim _ _
  subst h
  exact productVertexLift_evaluate G φ q γ' z

/-- **Existence of a factorizing vertex lift** for every weight system with zero reciprocal
sums at the vertices. -/
theorem exists_vertexLiftFactorizes [Fintype V] (q : Dart E → Kˣ)
    (hv : ∀ v, ∑ i, ((q (φ v i).val : K)⁻¹) = 0) :
    ∃ βV : Lift G.vertexBranePair (twistingClass q), VertexLiftFactorizes G φ q βV := by
  have γ : ∀ v, Lift trinePair (trineSphereBackground (fun i ↦ q (φ v i).val)) := fun v ↦
    (exists_trineBackgroundBrane (fun i ↦ q (φ v i).val) (hv v)).choose_spec.2.choose
  exact ⟨productVertexLift G φ q γ, vertexLiftFactorizes_productVertexLift G φ q γ⟩

/-- The vertex reciprocal sums in the enumeration `φ`, from the incidence form of the
compatible-weight equation. -/
theorem vertexWeights_enum (q : Dart E → Kˣ)
    (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
      ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0) (v : V) :
    ∑ i, ((q (φ v i).val : K)⁻¹) = 0 := by
  let := Fintype.ofFinite (G.Incident v)
  exact ((φ v).sum_comp fun d ↦ (↑(q d.val) : K)⁻¹).trans (hq v)

/-- The literal vertex disc class of the source label family, read as a class of the vertex
brane pair (the transport of `PaperFaithful.Pearl.graphSourceSelfDisc_character`). -/
def vertexDiscClass (B : DiscClass ((V2.decoratedLabels G ∘ (some : V2.Label → Option V2.Label))
    .vertex)) : ↥(G.vertexBranePair.singularHomology Zₘ 2) :=
  Pearl.transportDiscClass (congrFun (V4.decoratedLabels_some G) .vertex) B

/-- **Character identity (G6-T (d)).** For a factorizing vertex lift, the literal source
character of the endpoint on the disc class `B` at the vertex label is the sum of the
trine-lift evaluations of the block restrictions of `B`. -/
theorem sourceCharacter_disc_vertex [Fintype V] (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (hfac : VertexLiftFactorizes G φ q βV)
    (γ : ∀ v, Lift trinePair (trineSphereBackground (fun i ↦ q (φ v i).val)))
    (B : DiscClass ((V2.decoratedLabels G ∘ (some : V2.Label → Option V2.Label)) .vertex)) :
    CO.sourceCharacter G q βV βE
        (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
          (V2.decoratedLabels G ∘ some) .vertex B) =
      ∑ v, (γ v).evaluate (TopPair.singularHomologyMap (vertexBlockRestrict G φ v) Zₘ 2
        (vertexDiscClass G B)) :=
  (Pearl.graphSourceSelfDisc_character G .vertex q βV βE B).trans (hfac γ (vertexDiscClass G B))

/-- The same identity after specialization to `K`: a product of the factor weights. -/
theorem characterValue_sourceCharacter_disc_vertex [Fintype V] (q : Dart E → Kˣ)
    (βV : Lift G.vertexBranePair (twistingClass q))
    (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
    (hfac : VertexLiftFactorizes G φ q βV)
    (γ : ∀ v, Lift trinePair (trineSphereBackground (fun i ↦ q (φ v i).val)))
    (B : DiscClass ((V2.decoratedLabels G ∘ (some : V2.Label → Option V2.Label)) .vertex)) :
    SplitProduct.characterValue (CO.sourceCharacter G q βV βE)
        (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
          (V2.decoratedLabels G ∘ some) .vertex B) =
      ∏ v, ((Additive.toMul ((γ v).evaluate (TopPair.singularHomologyMap
        (vertexBlockRestrict G φ v) Zₘ 2 (vertexDiscClass G B))) : Kˣ) : K) := by
  rw [SplitProduct.characterValue, sourceCharacter_disc_vertex G φ q βV βE hfac γ B,
    toMul_sum, Units.coe_prod]

end JainFirst.Unconditional.PSS
