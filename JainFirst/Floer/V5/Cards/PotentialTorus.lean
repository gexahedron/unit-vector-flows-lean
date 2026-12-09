module

public import JainFirst.Floer.V5.Cards.PotentialTransport
public import JainFirst.Floer.V5.J0SourcePotentials
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.EquatorCompletion

/-!
# Critical and universal potentials on the hybrid torus

The class-preserving hemisphere parametrization transports the V4 disc calculation.
Both potentials use the same actual evaluation fibres. Their weights follow from the
exact V5 normalization and all-class character cards, with no countwise choices.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.Floer.V5

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V E : Type} [Fintype E] (G : Graph V E) (g : TorusPlacement E)
  (q roots : Dart E → Kˣ)
  (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
    (placedLabels G g .torus)) (twistingClass q))
  (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
  (ν : HybridClass (G := G) (g := g) →+ (Dart E → ℤ))
  (hnorm : NormalizedTorusCharacters G g q roots βT βU e he ν)

/-- The universal decoration has exactly the placed torus support. -/
theorem potential_torus_support : decoratedLabels G g none = placedLabels G g .torus := by
  rfl

private def hemispherePolygon (v : Dart E × Bool) : HybridClass (G := G) (g := g) :=
  (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
    (decoratedLabels G g) none).hom (torusHemisphereClass G g e he v.1 v.2)

include hnorm in
private theorem criticalHemisphereValue
    (hroot : ∀ i, (roots i : K) ^ 2 = (q i : K)) (v : Dart E × Bool) :
    (Additive.toMul (βT.evaluate (torusHemisphereClass G g e he v.1 v.2)) : Kˣ).val =
      (roots v.1 : K) := by
  classical
  have hw : (∑ j, ν (hemispherePolygon G g e he v) j • Additive.ofMul (roots j)) =
      (if v.2 then (-1 : ℤ) else 1) • Additive.ofMul (roots v.1) := by
    rw [Finset.sum_eq_single v.1]
    · rw [show ν (hemispherePolygon G g e he v) v.1 = _ from
        (hnorm.2.1 v.1 v.1 v.2).2]
      simp
    · intro j _ hj
      rw [show ν (hemispherePolygon G g e he v) j = _ from
        (hnorm.2.1 v.1 j v.2).2, ite_eq_right hj, zero_smul]
    · simp
  have hv : Additive.toMul (βT.evaluate (torusHemisphereClass G g e he v.1 v.2)) =
      (if v.2 then q v.1 else 1) * roots v.1 ^ (if v.2 then (-1 : ℤ) else 1) := by
    rw [hnorm.2.2]
    change Additive.toMul (βU.evaluate (torusHemisphereClass G g e he v.1 v.2) +
      ∑ j, ν (hemispherePolygon G g e he v) j • Additive.ofMul (roots j)) = _
    rw [hw, (hnorm.2.1 v.1 v.1 v.2).1]
    rfl
  refine (congrArg (fun a : Kˣ ↦ a.val) hv).trans ?_
  cases v.2
  · simp
  · simp only [ite_true, Units.val_mul, zpow_neg_one, Units.val_inv_eq_inv_val]
    rw [← hroot, pow_two, mul_inv_cancel_right₀ (Units.ne_zero (roots v.1))]

include hnorm in
/-- The actual critical torus potential vanishes for every shared finite fibre witness. -/
theorem criticalTorusPotentialZero_product
    (hJ : SmoothAlmostComplexStructure.pullback g (V4.potentialProductStructure (Dart E)) =
      V4.potentialProductStructure (Dart E))
    (hroot : ∀ i, (roots i : K) ^ 2 = (q i : K)) (p : placedLabels G g .torus)
    [Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
      (torusMaslov G g e he) p)] :
    discPotential (V4.potentialProductStructure (Dart E)) βT (torusMaslov G g e he) p = 0 := by
  refine (V4.discPotential_eq_sum_of_classEquiv (V4.potentialProductStructure (Dart E))
    (torusMaslov G g e he) p (torusEvaluationEquiv G g hJ e he p)
    (fun v ↦ torusHemisphereClass G g e he v.1 v.2)
    (torusEvaluationEquiv_class G g hJ e he p) βT).trans ?_
  calc
    _ = ∑ v : Dart E × Bool, (roots v.1 : K) :=
      Finset.sum_congr rfl fun v _ ↦ criticalHemisphereValue G g q roots βT βU e he ν
        hnorm hroot v
    _ = 0 := by
      have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ← two_mul, htwo, zero_mul, Finset.sum_const_zero]

variable (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (w : HybridClass (G := G) (g := g) →+ Additive Kˣ)
  (wR : HybridClass (G := G) (g := g) →+ Additive (EquatorJacobian.Completion roots)ˣ)
  (hbase : CompatibleBaseEvaluation G g q βV βE βT βU w)
  (hpinned : PinnedWeights G g roots w ν wR)

include hnorm hbase hpinned in
private theorem ringHemisphereWeight (v : Dart E × Bool) :
    (Additive.toMul (wR (hemispherePolygon G g e he v)) :
      (EquatorJacobian.Completion roots)ˣ).val =
    if v.2 then
      algebraMap K (EquatorJacobian.Completion roots) (q v.1 : K) *
        algebraMap (EquatorJacobian.Laurent (Dart E) K) (EquatorJacobian.Completion roots)
          ((EquatorJacobian.laurentCoordinate (K := K) v.1)⁻¹).val
    else algebraMap (EquatorJacobian.Laurent (Dart E) K) (EquatorJacobian.Completion roots)
      (EquatorJacobian.laurentCoordinate v.1).val := by
  classical
  have hw : V3.tautologicalHolonomy roots (ν (hemispherePolygon G g e he v)) =
      (Units.map (algebraMap (EquatorJacobian.Laurent (Dart E) K)
        (EquatorJacobian.Completion roots)).toMonoidHom
          (EquatorJacobian.laurentCoordinate (K := K) v.1)) ^
            (if v.2 then (-1 : ℤ) else 1) := by
    unfold V3.tautologicalHolonomy
    rw [Finset.prod_eq_single v.1]
    · congr 1
      simpa only [hemispherePolygon, ite_true] using (hnorm.2.1 v.1 v.1 v.2).2
    · intro j _ hj
      rw [show ν (hemispherePolygon G g e he v) j = _ from
        (hnorm.2.1 v.1 j v.2).2, ite_eq_right hj, zpow_zero]
    · simp
  have hb := hbase.2.1 none (torusHemisphereClass G g e he v.1 v.2)
  change w (hemispherePolygon G g e he v) =
    βU.evaluate (torusHemisphereClass G g e he v.1 v.2) at hb
  rw [hpinned.2.2, hb, (hnorm.2.1 v.1 v.1 v.2).1, hw]
  cases v.2 <;> simp [Units.val_mul, Units.coe_map]

include hnorm hbase hpinned in
/-- The actual universal disc sum equals the fixed completed Laurent potential. -/
theorem ringDiscPotential_product_eq_potential
    (hJ : SmoothAlmostComplexStructure.pullback g (V4.potentialProductStructure (Dart E)) =
      V4.potentialProductStructure (Dart E)) (p : placedLabels G g .torus)
    [fDisc : Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
      (torusMaslov G g e he) p)] :
    @V3.ringDiscPotential _ _ (Dart E → UnitSphere) (Option V2.Label) _ _ _
      (sphereProductModel (Dart E)) _ _ _ (decoratedLabels G g)
      (EquatorJacobian.Completion roots) _ wR none (V4.potentialProductStructure (Dart E))
      (V4.transportDiscMaslov (potential_torus_support G g) (torusMaslov G g e he))
      (V4.transportDiscPoint (potential_torus_support G g) p)
      (V4.finite_maslovTwoEvaluationFiber_transport (potential_torus_support G g)
        (V4.potentialProductStructure (Dart E)) (torusMaslov G g e he) p) =
      completedPotential q roots := by
  classical
  refine (V4.ringDiscPotential_eq_sum_transport (decoratedLabels G g) wR none
    (potential_torus_support G g) (V4.potentialProductStructure (Dart E))
    (torusMaslov G g e he) p).trans ?_
  refine (V4.sum_maslovTwoEvaluationFiber_eq_sum (V4.potentialProductStructure (Dart E))
    (torusMaslov G g e he) p (torusEvaluationEquiv G g hJ e he p)
    (fun v ↦ torusHemisphereClass G g e he v.1 v.2)
    (torusEvaluationEquiv_class G g hJ e he p)
    (fun B ↦ (Additive.toMul (wR ((PolygonClass.disc
      (X := TopCat.of (Dart E → UnitSphere)) (decoratedLabels G g) none).hom
        (V4.transportDiscClass (potential_torus_support G g) B))) :
        (EquatorJacobian.Completion roots)ˣ).val)).trans ?_
  change (∑ v : Dart E × Bool,
    (Additive.toMul (wR (hemispherePolygon G g e he v)) :
      (EquatorJacobian.Completion roots)ˣ).val) = _
  simp_rw [ringHemisphereWeight G g q roots βT βU e he ν hnorm βV βE w wR hbase hpinned]
  rw [Fintype.sum_prod_type, completedPotential, EquatorJacobian.laurentPotential, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    EquatorJacobian.potentialSummand, map_add, map_mul, ← IsScalarTower.algebraMap_apply]
  exact add_comm _ _

end JainFirst.Floer.V5
