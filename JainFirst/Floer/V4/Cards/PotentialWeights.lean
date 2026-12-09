module

public import JainFirst.Floer.V4.DiscPotentials
public import JainFirst.Floer.V3.CurvedInsertions
public import JainFirst.EquatorTorusWeights
import all JainFirst.Floer.V3.Weights

/-!
# The weights of the actual round hemispheres

The universal and critical characters use the same hemisphere classes and the same
physical winding. These computations retain the prescribed lifts and the all-class
normalization equations of V3.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype E]

local notation "Zₘ" => ModuleCat.of ℤ ℤ
/-- The actual round hemisphere class, with the complementary factors fixed at one. -/
def torusHemisphereClass (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle))
    (he : V3.TorusCoordinates e) (v : Dart E × Bool) : DiscClass (cliffordTorus (Dart E)) :=
  TopPair.singularHomologyMap (V3.torusFactor e he v.1) Zₘ 2
    ((EquatorDisc.standard v.2 1).relClass)

/-- Include an actual round hemisphere into the universal torus label. -/
def torusHemispherePolygon (G : Graph V E)
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
    (v : Dart E × Bool) :
    PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) :=
  (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
    (V2.decoratedLabels G) none).hom (torusHemisphereClass e he v)

variable (G : Graph V E) (q roots : Dart E → Kˣ)
  (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)
  (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    (Dart E → ℤ))
  (hperiod : V3.TorusPeriodNormalization G e he ν)

include hperiod in
/-- The roots-valued winding of a hemisphere has precisely its one nonzero exponent. -/
theorem sum_torusHemisphere_winding (v : Dart E × Bool) :
    (∑ j, ν (torusHemispherePolygon G e he v) j • Additive.ofMul (roots j)) =
      (if v.2 then (-1 : ℤ) else 1) • Additive.ofMul (roots v.1) := by
  classical
  rw [Finset.sum_eq_single v.1]
  · rw [show ν (torusHemispherePolygon G e he v) v.1 =
        (if v.2 then (-1 : ℤ) else 1) from by
      simpa only [torusHemispherePolygon, torusHemisphereClass, ite_true] using
        hperiod v.1 v.1 v.2]
  · intro j _ hj
    have h := hperiod v.1 j v.2
    change ν (torusHemispherePolygon G e he v) j = _ at h
    rw [h, ite_eq_right hj, zero_smul]
  · simp

include hperiod in
/-- The tautological winding of a hemisphere is the corresponding Laurent unit or inverse. -/
theorem tautologicalHolonomy_torusHemisphere (v : Dart E × Bool) :
    V3.tautologicalHolonomy roots (ν (torusHemispherePolygon G e he v)) =
      (Units.map (algebraMap (EquatorJacobian.Laurent (Dart E) K)
        (EquatorJacobian.Completion roots)).toMonoidHom
          (EquatorJacobian.laurentCoordinate (K := K) v.1)) ^
            (if v.2 then (-1 : ℤ) else 1) := by
  classical
  unfold V3.tautologicalHolonomy
  rw [Finset.prod_eq_single v.1]
  · congr 1
    simpa only [torusHemispherePolygon, torusHemisphereClass, ite_true] using
      hperiod v.1 v.1 v.2
  · intro j _ hj
    have h := hperiod v.1 j v.2
    change ν (torusHemispherePolygon G e he v) j = _ at h
    rw [h, ite_eq_right hj, zpow_zero]
  · simp

variable (βT βU : Lift
    (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E)))
    (twistingClass q))
  (hU : V3.TorusLiftNormalization q e he βU)
  (hcritical : V3.CriticalLiftNormalization G q roots ν βT βU)

include hperiod hU hcritical in
/-- The critical lift has the usual hemisphere weight, with its physical boundary sign. -/
theorem criticalLift_torusHemisphere (v : Dart E × Bool) :
    Additive.toMul (βT.evaluate (torusHemisphereClass e he v)) =
      (if v.2 then q v.1 else 1) * roots v.1 ^ (if v.2 then (-1 : ℤ) else 1) := by
  rw [hcritical]
  change Additive.toMul (βU.evaluate (torusHemisphereClass e he v) +
    ∑ j, ν (torusHemispherePolygon G e he v) j • Additive.ofMul (roots j)) = _
  rw [sum_torusHemisphere_winding G roots e he ν hperiod,
    show βU.evaluate (torusHemisphereClass e he v) =
      Additive.ofMul (if v.2 then q v.1 else 1) from hU v.1 v.2]
  rfl

include hperiod hU hcritical in
/-- At a critical local system both hemispheres of a sphere have the same scalar weight. -/
theorem criticalLift_torusHemisphere_value
    (hroot : ∀ i, (roots i : K) ^ 2 = (q i : K)) (v : Dart E × Bool) :
    (Additive.toMul (βT.evaluate (torusHemisphereClass e he v)) : Kˣ).val =
      (roots v.1 : K) := by
  have hw := congrArg (fun a : Kˣ ↦ a.val)
    (criticalLift_torusHemisphere G q roots e he ν hperiod βT βU hU hcritical v)
  refine hw.trans ?_
  cases v.2
  · simp
  · simp only [ite_true, Units.val_mul, zpow_neg_one, Units.val_inv_eq_inv_val]
    rw [← hroot, pow_two, mul_inv_cancel_right₀ (Units.ne_zero (roots v.1))]

variable (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))
  (wBase : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    Additive Kˣ)
  (wR : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    Additive (EquatorJacobian.Completion roots)ˣ)
  (hbase : V3.CompatibleBaseEvaluation G q βV βE βT βU wBase)
  (hpinned : V3.PinnedWeights G q roots βV βE βT wBase ν wR)

include hperiod hU hbase hpinned in
/-- The all-class normalized character gives the completed universal hemisphere monomial. -/
theorem ringWeight_torusHemisphere (v : Dart E × Bool) :
    (Additive.toMul (wR (torusHemispherePolygon G e he v)) :
      (EquatorJacobian.Completion roots)ˣ).val =
    if v.2 then
      algebraMap K (EquatorJacobian.Completion roots) (q v.1 : K) *
        (algebraMap (EquatorJacobian.Laurent (Dart E) K)
          (EquatorJacobian.Completion roots)
            ((EquatorJacobian.laurentCoordinate (K := K) v.1)⁻¹).val)
    else algebraMap (EquatorJacobian.Laurent (Dart E) K)
      (EquatorJacobian.Completion roots) (EquatorJacobian.laurentCoordinate v.1).val := by
  have hb := hbase.2.1 none (torusHemisphereClass e he v)
  change wBase (torusHemispherePolygon G e he v) =
    βU.evaluate (torusHemisphereClass e he v) at hb
  rw [hpinned.2, hb, show βU.evaluate (torusHemisphereClass e he v) =
      Additive.ofMul (if v.2 then q v.1 else 1) from hU v.1 v.2,
    tautologicalHolonomy_torusHemisphere G roots e he ν hperiod]
  cases v.2 <;> simp [Units.val_mul, Units.coe_map]

end JainFirst.Floer.V4
