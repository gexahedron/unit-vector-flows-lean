module

public import JainFirst.PaperFaithful.ClassesCounts
public import JainFirst.PaperFaithful.Domains
import all JainFirst.PaperFaithful.ClassesCounts
import all JainFirst.PaperFaithful.Coefficients
import all JainFirst.PaperFaithful.TorusPotentials
import all JainFirst.Floer.V4.Cards.PotentialVertex
import all JainFirst.Floer.V4.Cards.PotentialArea
import all JainFirst.Floer.V4.Cards.PotentialTorus
import all JainFirst.Floer.V4.Cards.Algebra3RootWiring
import all JainFirst.Floer.V3.Cards.NormalizationBase
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.BubblePotentials
import all JainFirst.Floer.DiscPotential

/-!
# The same graph, weights, Maslov functions, and endpoint sums

DS01/DS02/DS09 (adaptation, discharged) fix the functions on every actual disc before
the count boundary argument is invoked. There are no independent local weights or free
potential values. The source and decorated Maslov functions use the graph projections
and the already fixed torus coordinates.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048
set_option allowUnsafeReducibility true

attribute [local reducible] V2.decoration V2.graphLabels MaslovTwoEvaluationFiber

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- DS02/DS09, adaptation, discharged: the actual graph-product Maslov functions. -/
def sourceMaslov (hc : G.Cubic) : ∀ X : V2.Label, DiscClass (V2.graphLabels G X) → ℤ
  | .vertex => V4.vertexMaslov G (incidentEnumeration G hc)
  | .edge => V4.edgeMaslov (E := E)
  | .torus => torusMaslov (torusCoordinates (E := E)) TorusCoordinates_holds

omit [Fintype V] in
/-- DS01, adaptation, discharged: the exact source support equality. -/
theorem sourceSupport (X : V2.Label) :
    V2.decoratedLabels G (some X) = V2.graphLabels G X :=
  congrFun (V4.decoratedLabels_some G) X

/-- DS02/DS09, adaptation, discharged: explicit transport of the actual integer Maslov
functions to all four decorated supports. -/
def decoratedMaslov (hc : G.Cubic) :
    ∀ X : Option V2.Label, DiscClass (V2.decoratedLabels G X) → ℤ
  | none => V4.transportDiscMaslov (V4.potential_torus_support G)
      (torusMaslov (torusCoordinates (E := E)) TorusCoordinates_holds)
  | some X => V4.transportDiscMaslov (sourceSupport G X) (sourceMaslov G hc X)

private theorem transportPoint_inverse {M : Type} {S T : Set M} (h : S = T) (p : S) :
    V4.transportDiscPoint h (V4.transportDiscPoint h.symm p) = p := by
  cases h
  rfl

attribute [local reducible] sourceMaslov decoratedMaslov

/-- CE04/DS09, construction-existence/adaptation, discharged for disc fibres: the finite
actual product-complex evaluation fibres on every source support. -/
theorem sourceDiscFinite (hc : G.Cubic) (X : V2.Label) (p : V2.graphLabels G X) :
    Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
      (sourceMaslov G hc X) p) := by
  cases X with
  | vertex => exact V4.j0R5_finite_vertexProductEvaluationFiber G (incidentEnumeration G hc) p
  | edge => exact V4.finite_edgeEvaluationFiber (V4.potentialProductStructure (Dart E)) p
  | torus => exact torus_product_fibres_finite p

/-- CE04/DS09, construction-existence/adaptation, discharged: universal decoration has
the same finite geometric evaluation fibres as the critical torus. -/
theorem decoratedDiscFinite (hc : G.Cubic) (X : Option V2.Label)
    (p : V2.decoratedLabels G X) :
    Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc X) p) := by
  cases X with
  | none =>
    let h := V4.potential_torus_support G
    let p' := V4.transportDiscPoint h.symm p
    let := torus_product_fibres_finite p'
    have hf := V4.finite_maslovTwoEvaluationFiber_transport h
      (V4.potentialProductStructure (Dart E))
      (torusMaslov (torusCoordinates (E := E)) TorusCoordinates_holds) p'
    rw [transportPoint_inverse] at hf
    exact hf
  | some X =>
    let h := sourceSupport G X
    let p' := V4.transportDiscPoint h.symm p
    let := sourceDiscFinite G hc X p'
    have hf := V4.finite_maslovTwoEvaluationFiber_transport h
      (V4.potentialProductStructure (Dart E)) (sourceMaslov G hc X) p'
    rw [transportPoint_inverse] at hf
    exact hf

variable (hc : G.Cubic) (q : Dart E → Kˣ)
  (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

include hq in
private theorem vertexPotential_zero (p : G.vertexConstraint) :
    letI := sourceDiscFinite G hc .vertex p
    discPotential (V4.potentialProductStructure (Dart E)) βV
      (V4.vertexMaslov G (incidentEnumeration G hc)) p = 0 := by
  let φ := incidentEnumeration G hc
  let (v : V) : Finite (MaslovTwoEvaluationFiber triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (V4.vertexEvaluationPoint G φ p v)) :=
    j0R5_finite_triangleProduct_evaluationFiber _
  let := sourceDiscFinite G hc .vertex p
  have hlocal (v : V) : ∑ i : Fin 3, ((q (φ v i).val : K)⁻¹) = 0 := by
    let := Fintype.ofFinite (G.Incident v)
    exact (Fintype.sum_equiv (φ v) _ _ (fun _ ↦ rfl)).trans (hq v)
  have hex (v : V) : Nonempty (BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ))
      (trineSphereBackground (fun i ↦ q (φ v i).val))) := by
    obtain ⟨_, _, β, _⟩ := exists_trineBackgroundBrane _ (hlocal v)
    exact ⟨β⟩
  let βv v := Classical.choice (hex v)
  exact V4.vertex_discPotential_eq_zero_of_local_symmetry G βV φ
    (V4.potentialProductStructure (Dart E)) p (fun _ ↦ triangleProductStructure)
    (V4.vertexEvaluationPoint G φ p) (fun v i ↦ q (φ v i).val) βv hlocal
    (fun _ ↦ triangle_product_maslovTwo_support)
    (fun _ J _ ↦ J = triangleProductStructure)
    (fun _ ↦ V4.triangleProduct_admissible_invariance)
    (fun _ ↦ V4.triangleProduct_admissible_rotationStable) (fun _ ↦ rfl)
    (V4.vertex_discPotential_productFormula G φ βV βv p
      (V4.vertexProductEvaluationEquiv G φ p) (V4.vertexProductEvaluationEquiv_class G φ p))

include βV βE in
omit [Fintype V] in
private theorem criticalPotential_zero (p : cliffordTorus (Dart E)) :
    letI := torus_product_fibres_finite p
    discPotential (V4.potentialProductStructure (Dart E)) (criticalLift G q)
      (torusMaslov (torusCoordinates (E := E)) TorusCoordinates_holds) p = 0 := by
  let := torus_product_fibres_finite p
  obtain ⟨_, _, hperiod, hU, hcritical, _, _⟩ := coefficient_normalization G q βV βE
  let f := (Fintype.equivFin (Dart E)).symm
  exact (V4.discPotential_product_eq_evaluation_laurentPotential G q (criticalRoots q)
    (torusCoordinates (E := E)) TorusCoordinates_holds (criticalLift G q)
    (universalLift q) (boundaryWinding G) hperiod hU f hcritical p).trans
      (EquatorJacobian.evaluation_potential _ (fun i ↦ criticalRoots_sq q (f i)))

include hq in
/-- DS02/DS09, adaptation, discharged: all source disc potentials are zero on the
prescribed lifts and actual product-complex evaluation fibres. -/
theorem sourceDiscPotential_zero (X : V2.Label) (p : V2.graphLabels G X) :
    letI := sourceDiscFinite G hc X p
    discPotential (V4.potentialProductStructure (Dart E))
      (V2.sourceLifts G q βV βE (criticalLift G q) X) (sourceMaslov G hc X) p = 0 := by
  cases X with
  | vertex => exact vertexPotential_zero G hc q hq βV p
  | edge =>
    let := sourceDiscFinite G hc .edge p
    exact V4.edge_discPotential_eq_zero βE (V4.potentialProductStructure (Dart E)) p
  | torus => exact criticalPotential_zero G q βV βE p

include hq in
/-- DS01/DS02/DS09, adaptation, discharged: the endpoint sum used in gluing is exactly
the zero source disc potential, with the same all-class source character. -/
theorem sourceEndpointPotential_zero (X : V2.Label) (p : V2.graphLabels G X) :
    letI := sourceDiscFinite G hc
    ringEndpointPotential (fun _ ↦ V4.potentialProductStructure (Dart E))
      (sourceMaslov G hc) (sourceWeight G q βV βE) X p = 0 := by
  let := sourceDiscFinite G hc
  change V2.endpointPotential (fun _ ↦ V4.potentialProductStructure (Dart E))
    (sourceMaslov G hc) (sourceWeight G q βV βE) X p = 0
  rw [V2.endpointPotential_eq_discPotential]
  exact sourceDiscPotential_zero G hc q hq βV βE X p

/-- DS01, adaptation, discharged: repeat a source disc at its decorated support.
The relative class is transported along the proved source-support equality. -/
def sourceDiscDecorated (X : V2.Label) (B : DiscClass (V2.graphLabels G X)) :
    DiscClass (V2.decoratedLabels G (some X)) :=
  V4.transportDiscClass (sourceSupport G X) B

/-- DS01, adaptation, discharged: the same ambient point with the decorated source label. -/
def sourcePointDecorated (X : V2.Label) (p : V2.graphLabels G X) :
    V2.decoratedLabels G (some X) := V4.transportDiscPoint (sourceSupport G X) p

/-- DS09, adaptation, discharged: the same torus point with its universal label. -/
def universalPointDecorated (p : cliffordTorus (Dart E)) : V2.decoratedLabels G none :=
  V4.transportDiscPoint (V4.potential_torus_support G) p

private theorem relabelDiscTransport {M O P : Type} [MetricSpace M]
    (A : O → Set M) (j : P → O) (B : P → Set M) (h : A ∘ j = B)
    (hm : ∀ i, Set.MapsTo (𝟙 (TopCat.of M)) (B i) (A (j i)))
    (i : P) (u : DiscClass (B i)) :
    (PolygonClass.map B A (𝟙 (TopCat.of M)) j hm).hom
        ((PolygonClass.disc (X := TopCat.of M) B i).hom u) =
      (PolygonClass.disc (X := TopCat.of M) A (j i)).hom
        (V4.transportDiscClass (congrFun h i) u) := by
  subst B
  have hhm : hm = (fun _ _ h ↦ h) := Subsingleton.elim _ _
  rw [hhm]
  have hdisc := normalizationRelabel_disc (X := TopCat.of M) A j i
  have he := congrArg (fun f ↦ ModuleCat.Hom.hom f u) hdisc
  simp only [normalizationRelabel, ModuleCat.hom_comp, LinearMap.comp_apply] at he
  convert he using 1; rfl

omit [Fintype V] in
private theorem sourceClassMap_disc_transport (X : V2.Label)
    (B : DiscClass (V2.graphLabels G X)) :
    sourceClassMap G ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.graphLabels G) X).hom B) =
      (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (V2.decoratedLabels G) (some X)).hom (sourceDiscDecorated G X B) :=
  relabelDiscTransport (V2.decoratedLabels G) some (V2.graphLabels G)
    (V4.decoratedLabels_some G) (fun _ _ h ↦ h) X B

omit [Fintype V] in
/-- DS01, adaptation, discharged: the completed character on every source disc class
is the scalar extension of the original prescribed lift, with the same disc inclusion. -/
theorem completedWeight_sourceDisc (X : V2.Label) (B : DiscClass (V2.graphLabels G X)) :
    Additive.toMul (completedWeight G q βV βE
      ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (V2.decoratedLabels G) (some X)).hom (sourceDiscDecorated G X B))) =
      Units.map (algebraMap K (EquatorJacobian.Completion (criticalRoots q))).toMonoidHom
        (Additive.toMul ((V2.sourceLifts G q βV βE (criticalLift G q) X).evaluate B)) := by
  obtain ⟨_, _, _, _, _, _, hpinned⟩ := coefficient_normalization G q βV βE
  have hd : sourceClassMap G
      ((PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (V2.graphLabels G) X).hom B) =
      (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (V2.decoratedLabels G) (some X)).hom (sourceDiscDecorated G X B) := by
    exact sourceClassMap_disc_transport G X B
  rw [← hd, hpinned.1]
  congr 2
  exact congrArg Additive.toMul
    (PolygonClass.evaluate_disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.graphLabels G) (V2.sourceLifts G q βV βE (criticalLift G q)) X B)

include hq in
/-- DS01/DS02/DS09, adaptation, discharged: the completed endpoint sum on every source
decoration vanishes by scalar extension of the actual zero disc-potential sum. -/
theorem completedEndpoint_source_zero (X : V2.Label) (p : V2.graphLabels G X) :
    letI := decoratedDiscFinite G hc
    ringEndpointPotential (fun _ ↦ V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc) (completedWeight G q βV βE) (some X)
      (sourcePointDecorated G X p) = 0 := by
  let := decoratedDiscFinite G hc
  let := sourceDiscFinite G hc
  have hs := congrArg (algebraMap K (EquatorJacobian.Completion (criticalRoots q)))
    (sourceDiscPotential_zero G hc q hq βV βE X p)
  rw [map_zero] at hs
  let : Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
      (V4.transportDiscMaslov (sourceSupport G X) (sourceMaslov G hc X))
      (V4.transportDiscPoint (sourceSupport G X) p)) :=
    V4.finite_maslovTwoEvaluationFiber_transport (sourceSupport G X)
      (V4.potentialProductStructure (Dart E)) (sourceMaslov G hc X) p
  change ringDiscPotential (completedWeight G q βV βE) (some X)
    (V4.potentialProductStructure (Dart E))
    (V4.transportDiscMaslov (sourceSupport G X) (sourceMaslov G hc X))
    (V4.transportDiscPoint (sourceSupport G X) p) = 0
  rw [V4.ringDiscPotential_eq_sum_transport]
  refine Eq.trans ?_ hs
  unfold discPotential
  let F := MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
    (sourceMaslov G hc X) p
  let : Finite F := sourceDiscFinite G hc X p
  let : Fintype F := Fintype.ofFinite F
  let φ : K →+* EquatorJacobian.Completion (criticalRoots q) := algebraMap K _
  let f (u : F) : K :=
    (Additive.toMul ((V2.sourceLifts G q βV βE (criticalLift G q) X).evaluate u.1.val) : Kˣ).val
  calc
    _ = ∑ u : F, φ (f u) := by
      apply Finset.sum_congr rfl
      intro u _
      exact congrArg (fun a : (EquatorJacobian.Completion (criticalRoots q))ˣ ↦ a.val)
        (completedWeight_sourceDisc G q βV βE X u.1.val)
    _ = _ := (map_sum φ.toAddMonoidHom f Finset.univ).symm

variable (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))

/-- DS09, adaptation, discharged: the universal decorated endpoint sum is the original
completed Laurent potential. The only extra input fixes the actual boundary structure. -/
theorem completedEndpoint_universal
    (hJU : V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E)))
    (p : cliffordTorus (Dart E)) :
    letI := decoratedDiscFinite G hc
    ringEndpointPotential (fun _ ↦ V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc) (completedWeight G q βV βE) none
      (universalPointDecorated G p) = completedPotential q := by
  let := decoratedDiscFinite G hc
  let := torus_product_fibres_finite (E := E)
  obtain ⟨_, _, hperiod, hU, hcritical, hbase, hpinned⟩ :=
    coefficient_normalization G q βV βE
  exact V4.ringDiscPotential_product_eq_potential G q (criticalRoots q)
    (torusCoordinates (E := E)) TorusCoordinates_holds (criticalLift G q)
    (universalLift q) (boundaryWinding G) hperiod hU βV βE (baseWeight G q βV βE)
    (completedWeight G q βV βE) hbase hpinned D hJU p

/-- DS02/DS09, adaptation, discharged: the potential function on the four actual
decorations. Its universal value is `W`, and every source value is zero. -/
def decoratedPotential : Option V2.Label → EquatorJacobian.Completion (criticalRoots q)
  | none => completedPotential q
  | some _ => 0

include hq in
/-- DS01/DS02/DS09, adaptation, discharged: normalization of all endpoint sums used by
the mixed gluing theorem, on the same datum and fixed integral evaluations. -/
theorem completedEndpoint_formula
    (hJU : V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E)))
    (X : Option V2.Label) (p : V2.decoratedLabels G X) :
    letI := decoratedDiscFinite G hc
    ringEndpointPotential (fun _ ↦ V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc) (completedWeight G q βV βE) X p = decoratedPotential q X := by
  cases X with
  | none =>
    let h := V4.potential_torus_support G
    have he := completedEndpoint_universal G hc q βV βE D hJU
      (V4.transportDiscPoint h.symm p)
    simpa only [universalPointDecorated, transportPoint_inverse, decoratedPotential] using he
  | some X =>
    let h := sourceSupport G X
    have he := completedEndpoint_source_zero G hc q hq βV βE X
      (V4.transportDiscPoint h.symm p)
    simpa only [sourcePointDecorated, transportPoint_inverse, decoratedPotential] using he

end JainFirst.PaperFaithful
