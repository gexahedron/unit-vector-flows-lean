module

public import JainFirst.Floer.V4.Cards.PotentialCounts
public import JainFirst.Floer.V4.Cards.PotentialGeometry
public import JainFirst.Floer.V4.Cards.PotentialWeights
public import JainFirst.Floer.V4.Cards.PotentialTorusModuli
public import JainFirst.Floer.V4.Cards.PotentialTransport
import all JainFirst.EquatorCompletion
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V4.Cards.PotentialWeights
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The critical and universal torus disc potentials

Both potentials use the same actual Maslov-two evaluation fibres at `J₀`. The geometric
identification with the two hemispheres per factor is proved in `PotentialTorusModuli`.
All weights are derived from the frozen V3 normalization cards.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048

namespace JainFirst.Floer.V4

private theorem decoration_none_private : V2.decoration none = .torus := rfl

/-- The universal decoration has the actual torus support. -/
theorem potential_decoration_none : V2.decoration none = .torus := decoration_none_private

variable {V E : Type} [Fintype E] (G : Graph V E) (q roots : Dart E → Kˣ)
  (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
  (βT βU : Lift
    (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E)))
    (twistingClass q))
  (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    (Dart E → ℤ))
  (hperiod : V3.TorusPeriodNormalization G e he ν)
  (hU : V3.TorusLiftNormalization q e he βU)

/-- The universal decorated support is precisely the actual Clifford torus. -/
theorem potential_torus_support : V2.decoratedLabels G none = cliffordTorus (Dart E) := by
  simp only [V2.decoratedLabels, Function.comp_apply, potential_decoration_none, V2.graphLabels]

private theorem torusHemispherePolygon_transport_private (v : Dart E × Bool) :
    (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) none).hom
      (transportDiscClass (potential_torus_support G) (torusHemisphereClass e he v)) =
        torusHemispherePolygon G e he v := rfl

/-- The explicit support transport retains the very same prescribed hemisphere polygon class. -/
theorem torusHemispherePolygon_transport (v : Dart E × Bool) :
    (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) none).hom
      (transportDiscClass (potential_torus_support G) (torusHemisphereClass e he v)) =
        torusHemispherePolygon G e he v :=
  torusHemispherePolygon_transport_private G e he v

/-- The finite hemisphere parametrization supplies finiteness for the actual fibre. -/
theorem finite_torusEvaluationFiber_of_hemisphereEquiv (p : cliffordTorus (Dart E))
    (hemisphereEquiv : (Dart E × Bool) ≃
      MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (V3.torusMaslov e he) p) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (V3.torusMaslov e he) p) :=
  Finite.of_equiv _ hemisphereEquiv

include hperiod hU in
/-- The exact critical-torus card at `J₀`, for the same finite fibres used universally.
The only geometric input is the displayed class-preserving hemisphere equivalence. -/
theorem criticalTorusPotentialZero_product_of_classEquiv
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hboundary : BoundaryStructureAt D (some .torus) (potentialProductStructure (Dart E)))
    (hroot : ∀ i, (roots i : K) ^ 2 = (q i : K))
    (hcritical : V3.CriticalLiftNormalization G q roots ν βT βU)
    (fDisc : ∀ p : cliffordTorus (Dart E),
      Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
        (V3.torusMaslov e he) p))
    (hemisphereEquiv : ∀ p : cliffordTorus (Dart E), (Dart E × Bool) ≃
      MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (V3.torusMaslov e he) p)
    (hemisphere_class : ∀ p v, (hemisphereEquiv p v).1.val = torusHemisphereClass e he v) :
    CriticalTorusPotentialZero G q βT D e he (potentialProductStructure (Dart E)) fDisc := by
  unfold CriticalTorusPotentialZero
  refine ⟨hboundary, ?_⟩
  let := fDisc
  intro p
  refine (discPotential_eq_sum_of_classEquiv (potentialProductStructure (Dart E))
    (V3.torusMaslov e he) p (hemisphereEquiv p) (torusHemisphereClass e he)
      (hemisphere_class p) βT).trans ?_
  calc
    _ = ∑ v : Dart E × Bool, (roots v.1 : K) := by
      exact Finset.sum_congr rfl fun v _ ↦
        criticalLift_torusHemisphere_value G q roots e he ν hperiod βT βU hU hcritical hroot v
    _ = 0 := by
      have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← two_mul, htwo, zero_mul, Finset.sum_const_zero]

variable (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    Additive Kˣ)
  (wR : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    Additive (EquatorJacobian.Completion roots)ˣ)
  (hbase : V3.CompatibleBaseEvaluation G q βV βE βT βU wBase)
  (hpinned : V3.PinnedWeights G q roots βV βE βT wBase ν wR)

include hperiod hU hbase hpinned in
/-- The ring-valued potential of D's universal torus boundary is completed Laurent `W`.
The class equation uses the same actual hemisphere classes as the critical-torus theorem. -/
theorem ringDiscPotential_product_eq_potential_of_classEquiv
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (_hboundary : BoundaryStructureAt D none (potentialProductStructure (Dart E)))
    (p : cliffordTorus (Dart E))
    [fDisc : Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (V3.torusMaslov e he) p)]
    (hemisphereEquiv : (Dart E × Bool) ≃
      MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (V3.torusMaslov e he) p)
    (hemisphere_class : ∀ v, (hemisphereEquiv v).1.val = torusHemisphereClass e he v) :
    @V3.ringDiscPotential _ _ (Dart E → UnitSphere) (Option V2.Label) _ _ _
      (sphereProductModel (Dart E)) _ _ _ (V2.decoratedLabels G)
      (EquatorJacobian.Completion roots) _ wR none (potentialProductStructure (Dart E))
      (transportDiscMaslov (potential_torus_support G) (V3.torusMaslov e he))
      (transportDiscPoint (potential_torus_support G) p)
      (finite_maslovTwoEvaluationFiber_transport (potential_torus_support G)
        (potentialProductStructure (Dart E)) (V3.torusMaslov e he) p) =
      algebraMap (EquatorJacobian.Laurent (Dart E) K) (EquatorJacobian.Completion roots)
        (EquatorJacobian.laurentPotential (fun i ↦ (q i : K))) := by
  classical
  refine (ringDiscPotential_eq_sum_transport (V2.decoratedLabels G) wR none
    (potential_torus_support G) (potentialProductStructure (Dart E))
    (V3.torusMaslov e he) p).trans ?_
  refine (sum_maslovTwoEvaluationFiber_eq_sum (potentialProductStructure (Dart E))
    (V3.torusMaslov e he) p hemisphereEquiv (torusHemisphereClass e he) hemisphere_class
    (fun B ↦ (Additive.toMul (wR ((PolygonClass.disc
      (X := TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) none).hom
        (transportDiscClass (potential_torus_support G) B))) :
          (EquatorJacobian.Completion roots)ˣ).val)).trans ?_
  simp_rw [torusHemispherePolygon_transport G e he,
    ringWeight_torusHemisphere G q roots e he ν hperiod βT βU hU βV βE wBase wR hbase hpinned]
  rw [Fintype.sum_prod_type, EquatorJacobian.laurentPotential, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    EquatorJacobian.potentialSummand, map_add, map_mul, ← IsScalarTower.algebraMap_apply]
  exact add_comm _ _

/-- Finiteness of the actual torus fibres, in the form needed by the V4 root witness. -/
theorem finite_product_torusEvaluationFiber (p : cliffordTorus (Dart E)) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (V3.torusMaslov e he) p) :=
  finite_torusProductEvaluationFiber (Fintype.equivFin (Dart E)).symm e he p

include hperiod hU in
/-- The actual scalar potential agrees with the integrated weighted equator count,
for every local system, after an arbitrary finite reindexing of the sphere factors. -/
theorem discPotential_product_eq_equatorWeightedDiscCount {n : ℕ} (f : Fin n ≃ Dart E)
    (hcritical : V3.CriticalLiftNormalization G q roots ν βT βU)
    (p : cliffordTorus (Dart E))
    [Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (V3.torusMaslov e he) p)] :
    discPotential (potentialProductStructure (Dart E)) βT (V3.torusMaslov e he) p =
      equatorWeightedDiscCount (fun i ↦ q (f i)) (fun i ↦ roots (f i))
        (fun i ↦ e p (f i)) := by
  classical
  refine (discPotential_eq_sum_of_classEquiv (potentialProductStructure (Dart E))
    (V3.torusMaslov e he) p (torusProductEvaluationEquiv f e he p)
    (torusHemisphereClass e he) (torusProductEvaluationEquiv_class f e he p) βT).trans ?_
  calc
    _ = ∑ v : Dart E × Bool,
        (((if v.2 then q v.1 else 1) *
          roots v.1 ^ (if v.2 then (-1 : ℤ) else 1)) : Kˣ).val := by
      exact Finset.sum_congr rfl fun v _ ↦ congrArg (fun a : Kˣ ↦ a.val)
        (criticalLift_torusHemisphere G q roots e he ν hperiod βT βU hU hcritical v)
    _ = ∑ i : Dart E, ((roots i : K) + (q i : K) * (roots i : K)⁻¹) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      simp [add_comm]
    _ = _ := by
      rw [equatorWeightedDiscCount_eq_sum]
      exact (f.sum_comp (fun i ↦ ((roots i : K) + (q i : K) * (roots i : K)⁻¹))).symm

include hperiod hU in
/-- The actual scalar disc sum is evaluation of the proved Laurent potential. -/
theorem discPotential_product_eq_evaluation_laurentPotential {n : ℕ}
    (f : Fin n ≃ Dart E)
    (hcritical : V3.CriticalLiftNormalization G q roots ν βT βU)
    (p : cliffordTorus (Dart E))
    [Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (V3.torusMaslov e he) p)] :
    discPotential (potentialProductStructure (Dart E)) βT (V3.torusMaslov e he) p =
      EquatorJacobian.evaluation (fun i ↦ roots (f i))
        (EquatorJacobian.laurentPotential (fun i ↦ (q (f i) : K))) :=
  (discPotential_product_eq_equatorWeightedDiscCount G q roots e he βT βU ν hperiod hU
    f hcritical p).trans
      (EquatorJacobian.equatorWeightedDiscCount_eq_evaluation_laurentPotential
        (fun i ↦ q (f i)) (fun i ↦ roots (f i)) (fun i ↦ e p (f i)))

include hperiod hU in
/-- The critical-torus potential card at the fixed product structure, with no unproved
disc classification, regularity, finiteness, or evaluation-degree hypothesis. -/
theorem criticalTorusPotentialZero_product
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hboundary : BoundaryStructureAt D (some .torus) (potentialProductStructure (Dart E)))
    (hroot : ∀ i, (roots i : K) ^ 2 = (q i : K))
    (hcritical : V3.CriticalLiftNormalization G q roots ν βT βU)
    (fDisc : ∀ p : cliffordTorus (Dart E),
      Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
        (V3.torusMaslov e he) p)) :
    CriticalTorusPotentialZero G q βT D e he (potentialProductStructure (Dart E)) fDisc := by
  let f := (Fintype.equivFin (Dart E)).symm
  unfold CriticalTorusPotentialZero
  refine ⟨hboundary, ?_⟩
  let := fDisc
  intro p
  exact (discPotential_product_eq_evaluation_laurentPotential
    G q roots e he βT βU ν hperiod hU f hcritical p).trans
      (EquatorJacobian.evaluation_potential (fun i ↦ roots (f i)) (fun i ↦ hroot (f i)))

include hperiod hU hbase hpinned in
/-- The actual ring-valued potential of the universal `J₀` torus boundary is completed `W`.
The only remaining inputs are D's boundary equation and the prescribed coefficient cards. -/
theorem ringDiscPotential_product_eq_potential
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hboundary : BoundaryStructureAt D none (potentialProductStructure (Dart E)))
    (p : cliffordTorus (Dart E))
    [fDisc : Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (V3.torusMaslov e he) p)] :
    @V3.ringDiscPotential _ _ (Dart E → UnitSphere) (Option V2.Label) _ _ _
      (sphereProductModel (Dart E)) _ _ _ (V2.decoratedLabels G)
      (EquatorJacobian.Completion roots) _ wR none (potentialProductStructure (Dart E))
      (transportDiscMaslov (potential_torus_support G) (V3.torusMaslov e he))
      (transportDiscPoint (potential_torus_support G) p)
      (finite_maslovTwoEvaluationFiber_transport (potential_torus_support G)
        (potentialProductStructure (Dart E)) (V3.torusMaslov e he) p) =
      algebraMap (EquatorJacobian.Laurent (Dart E) K) (EquatorJacobian.Completion roots)
        (EquatorJacobian.laurentPotential (fun i ↦ (q i : K))) := by
  let f := (Fintype.equivFin (Dart E)).symm
  exact ringDiscPotential_product_eq_potential_of_classEquiv
    (G := G) (q := q) (roots := roots) (e := e) (he := he) (βT := βT) (βU := βU)
    (ν := ν) (hperiod := hperiod) (hU := hU) (βV := βV) (βE := βE)
    (wBase := wBase) (wR := wR) (hbase := hbase) (hpinned := hpinned)
    D hboundary p (torusProductEvaluationEquiv f e he p)
    (torusProductEvaluationEquiv_class f e he p)

end JainFirst.Floer.V4
