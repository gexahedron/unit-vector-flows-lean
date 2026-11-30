module

public import JainFirst.TiltedTorusNaturality
public import JainFirst.Floer.V4.Cards.PotentialTorus
import all JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The actual tilted torus disc counts and Laurent potential

The existing hemisphere classification identifies the actual fixed-`J₀` torus evaluation
fibres. Rotation transports that identification to the moved support. Thus finiteness and
the hemisphere counts are proved here, rather than assumed in the potential transport.
The Laurent formula retains the project's existing coefficient normalization premises.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TiltedTorus

set_option backward.isDefEq.respectTransparency false

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {E : Type} [Fintype E] (g : Dart E → SO₃)
  (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)

/-- The actual tilted Maslov-two fibre is indexed by the two hemispheres on every dart. -/
def tiltedTorusEvaluationEquiv (p : cliffordTorus (Dart E)) :
    (Dart E × Bool) ≃ MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (rotatedMaslov g (cliffordTorus (Dart E)) (V3.torusMaslov e he))
      (⟨productRotation g p.val, mapsTo_rotation g _ p.property⟩ :
        movedSupport g (cliffordTorus (Dart E))) :=
  (torusProductEvaluationEquiv (Fintype.equivFin (Dart E)).symm e he p).trans
    (rotatedMaslovTwoFiberEquiv g _ (V3.torusMaslov e he) p)

/-- The explicit fibre correspondence preserves the transported hemisphere class. -/
theorem tiltedTorusEvaluationEquiv_class (p : cliffordTorus (Dart E)) (v : Dart E × Bool) :
    (tiltedTorusEvaluationEquiv g e he p v).1.val =
      Floer.TiltedTorus.classMap (productRotation g) (mapsTo_rotation g _)
        (torusHemisphereClass e he v) := rfl

/-- The complete tilted Maslov-two evaluation fibre is finite at `J₀`. -/
theorem finite_tiltedTorusEvaluationFiber (p : cliffordTorus (Dart E)) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (rotatedMaslov g (cliffordTorus (Dart E)) (V3.torusMaslov e he))
      (⟨productRotation g p.val, mapsTo_rotation g _ p.property⟩ :
        movedSupport g (cliffordTorus (Dart E)))) :=
  Finite.of_equiv _ (tiltedTorusEvaluationEquiv g e he p)

/-- There are exactly two Maslov-two discs per dart through every tilted torus point. -/
theorem card_tiltedTorusEvaluationFiber (p : cliffordTorus (Dart E)) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (rotatedMaslov g (cliffordTorus (Dart E)) (V3.torusMaslov e he))
      (⟨productRotation g p.val, mapsTo_rotation g _ p.property⟩ :
        movedSupport g (cliffordTorus (Dart E)))) = 4 * Fintype.card E := by
  rw [← Nat.card_congr (tiltedTorusEvaluationEquiv g e he p)]
  simp [Nat.card_eq_fintype_card, Dart, Fintype.card_prod, mul_comm, mul_left_comm]

/-- Each transported hemisphere class contains exactly one disc through the moved point. -/
theorem card_tiltedHemisphereFiber (p : cliffordTorus (Dart E)) (v : Dart E × Bool) :
    Nat.card (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (Floer.TiltedTorus.classMap (productRotation g) (mapsTo_rotation g _)
        (torusHemisphereClass e he v))
      (⟨productRotation g p.val, mapsTo_rotation g _ p.property⟩ :
        movedSupport g (cliffordTorus (Dart E)))) = 1 := by
  let := subsingleton_torusHemisphereEvaluationFiber_all
    (Fintype.equivFin (Dart E)).symm e he v p
  let := nonempty_torusHemisphereEvaluationFiber_all
    (Fintype.equivFin (Dart E)).symm e he v p
  rw [← card_rotatedEvaluationFiber g _ (torusHemisphereClass e he v) p]
  exact Nat.card_unique

/-- The actual tilted potential is the sum of the transported hemisphere weights.
No geometric classification or finiteness premise remains. -/
theorem tilted_discPotential_eq_sum {k : Type} [Field k]
    {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of (Dart E → UnitSphere))}
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
      (cliffordTorus (Dart E))) (ModuleCat.of ℤ (Additive kˣ)) χ)
    (p : cliffordTorus (Dart E))
    [Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (rotatedMaslov g (cliffordTorus (Dart E)) (V3.torusMaslov e he))
      (⟨productRotation g p.val, mapsTo_rotation g _ p.property⟩ :
        movedSupport g (cliffordTorus (Dart E))))] :
    discPotential (potentialProductStructure (Dart E)) (rotatedLift g _ β)
      (rotatedMaslov g (cliffordTorus (Dart E)) (V3.torusMaslov e he))
      (⟨productRotation g p.val, mapsTo_rotation g _ p.property⟩ :
        movedSupport g (cliffordTorus (Dart E))) =
      ∑ v : Dart E × Bool,
        (Additive.toMul (β.evaluate (torusHemisphereClass e he v)) : kˣ).val := by
  let := finite_product_torusEvaluationFiber e he p
  rw [← rotated_discPotential g _ β (V3.torusMaslov e he) p]
  exact discPotential_eq_sum_of_classEquiv (potentialProductStructure (Dart E))
    (V3.torusMaslov e he) p (torusProductEvaluationEquiv
      (Fintype.equivFin (Dart E)).symm e he p) (torusHemisphereClass e he)
    (torusProductEvaluationEquiv_class (Fintype.equivFin (Dart E)).symm e he p) β

variable {V : Type} (G : Graph V E) (q roots : Dart E → Kˣ)
  (βT βU : Lift (TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
    (cliffordTorus (Dart E))) (twistingClass q))
  (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    (Dart E → ℤ))
  (hperiod : V3.TorusPeriodNormalization G e he ν)
  (hU : V3.TorusLiftNormalization q e he βU)

include hperiod hU in
/-- With the existing coefficient normalizations, the tilted potential is the same Laurent `W`.
The three normalization premises are exactly those of the untilted theorem. -/
theorem tilted_discPotential_eq_evaluation_laurentPotential
    (hcritical : V3.CriticalLiftNormalization G q roots ν βT βU)
    (p : cliffordTorus (Dart E))
    [Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (rotatedMaslov g (cliffordTorus (Dart E)) (V3.torusMaslov e he))
      (⟨productRotation g p.val, mapsTo_rotation g _ p.property⟩ :
        movedSupport g (cliffordTorus (Dart E))))] :
    discPotential (potentialProductStructure (Dart E)) (rotatedLift g _ βT)
      (rotatedMaslov g (cliffordTorus (Dart E)) (V3.torusMaslov e he))
      (⟨productRotation g p.val, mapsTo_rotation g _ p.property⟩ :
        movedSupport g (cliffordTorus (Dart E))) =
      EquatorJacobian.evaluation (fun i ↦ roots ((Fintype.equivFin (Dart E)).symm i))
        (EquatorJacobian.laurentPotential
          (fun i ↦ (q ((Fintype.equivFin (Dart E)).symm i) : K))) := by
  let := finite_product_torusEvaluationFiber e he p
  rw [← rotated_discPotential g _ βT (V3.torusMaslov e he) p]
  exact discPotential_product_eq_evaluation_laurentPotential G q roots e he βT βU ν
    hperiod hU (Fintype.equivFin (Dart E)).symm hcritical p

end JainFirst.TiltedTorus
