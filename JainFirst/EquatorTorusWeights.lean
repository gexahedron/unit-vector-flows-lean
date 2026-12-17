module

public import JainFirst.EquatorTorusModuli
public import JainFirst.EquatorCompletion
public import JainFirst.RelativeEvaluation
import all JainFirst.BackgroundRestriction
import all JainFirst.EquatorCompletion
import all JainFirst.EquatorTorusHomology
import TauCeti.Algebra.Homology.Kronecker
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# Background and local-system weights for the equator discs

The relative background is the Kronecker dual of the outer hemisphere
coordinates with their assigned unit weights. A local system reads the
difference of the inner and outer boundary windings. The evaluation fibre in
each hemisphere class has one element, so the count specializes the universal
Laurent potential.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti
open scoped unitInterval

namespace JainFirst

open EquatorTorusDisc

set_option backward.isDefEq.respectTransparency false

local notation "ℤₘ" => ModuleCat.of ℤ ℤ
local notation "Uₘ" K => ModuleCat.of ℤ (Additive Kˣ)

variable {n : ℕ} {K : Type} [Field K]

/-- The character that assigns background weight one to each inner hemisphere
and the specified unit to each outer hemisphere, written additively. -/
def equatorBackgroundCharacter (q : Fin n → Kˣ) : EquatorTorusH₂ n →ₗ[ℤ] Additive Kˣ :=
  ∑ i, (LinearMap.toSpanSingleton ℤ (Additive Kˣ) (Additive.ofMul (q i))).comp
    (torusHemisphereDegree (i, true)).hom

/-- The relative background character on the indicated hemisphere class. -/
theorem equatorBackgroundCharacter_hemisphereClass (q : Fin n → Kˣ) (v : Fin n × Bool) :
    equatorBackgroundCharacter q (hemisphereClass v) =
      Additive.ofMul (if v.2 then q v.1 else 1) := by
  rw [equatorBackgroundCharacter, LinearMap.sum_apply]
  rcases v with ⟨j, b⟩
  cases b
  · apply Finset.sum_eq_zero
    intro i _
    change torusHemisphereDegree (i, true) (hemisphereClass (j, false)) •
      Additive.ofMul (q i) = 0
    erw [torusHemisphereDegree_hemisphereClass]
    simp
  · rw [Finset.sum_eq_single j]
    · change torusHemisphereDegree (j, true) (hemisphereClass (j, true)) • Additive.ofMul (q j) = _
      erw [torusHemisphereDegree_hemisphereClass]
      simp
    · intro i _ hi
      change torusHemisphereDegree (i, true) (hemisphereClass (j, true)) • Additive.ofMul (q i) = 0
      erw [torusHemisphereDegree_hemisphereClass]
      simp [hi]
    · simp

variable [IsAlgClosed K]

private def relativeKronecker :
    RelativeCohomologyTwo (Uₘ K) (equatorTorus n) ≃ₗ[ℤ]
      ((equatorTorusPair n).singularHomology ℤₘ 2 ⟶ Uₘ K) := by
  let : Injective (Uₘ K) := injective_units_module K
  exact TauCeti.ChainComplex.kroneckerEquiv ℤ
    ((equatorTorusPair n).singularChainComplex ℤₘ) (Uₘ K) 2

/-- The relative cohomology lift with the prescribed hemisphere weights. -/
def equatorRelativeBackground (q : Fin n → Kˣ) :
    RelativeCohomologyTwo (Uₘ K) (equatorTorus n) :=
  relativeKronecker.symm (ModuleCat.ofHom (equatorBackgroundCharacter q))

/-- The ambient background obtained from the equator's relative class. -/
def equatorAmbientBackground (q : Fin n → Kˣ) :
    CohomologyTwo (Uₘ K) (Fin n → OnePoint ℂ) :=
  relativeToAbsoluteTwo (Uₘ K) (equatorTorus n) (equatorRelativeBackground q)

/-- The product equator equipped with the chosen relative background lift. -/
def equatorBackgroundBrane (q : Fin n → Kˣ) :
    BackgroundBrane (equatorTorusPair n) (Uₘ K) (equatorAmbientBackground q) :=
  ⟨equatorRelativeBackground q, rfl⟩

/-- Evaluation on any relative class is the hemisphere-coordinate character. -/
theorem evaluate_equatorBackgroundBrane (q : Fin n → Kˣ) (a : EquatorTorusH₂ n) :
    (equatorBackgroundBrane q).evaluate a = equatorBackgroundCharacter q a := by
  let : Injective (Uₘ K) := injective_units_module K
  change ((equatorTorusPair n).singularKronecker ℤ 2 (equatorRelativeBackground q)).hom a = _
  rw [TopPair.singularKronecker_def, ← ChainComplex.kroneckerEquiv_apply]
  have he := relativeKronecker.apply_symm_apply (ModuleCat.ofHom (equatorBackgroundCharacter q))
  exact ConcreteCategory.congr_hom he a

/-- Read each factor in the round sphere coordinates used by the ambient background. -/
def equatorRoundProduct (n : ℕ) : C(Fin n → OnePoint ℂ, Fin n → UnitSphere) :=
  ⟨fun x i ↦ OnePoint.homeomorphSphere (x i),
    continuous_pi fun i ↦ OnePoint.homeomorphSphere.continuous.comp (continuous_apply i)⟩

private theorem torusDegree_absolute (i : Fin n) (b : Bool)
    (a : IntegralSecondHomology (Fin n → OnePoint ℂ)) :
    torusHemisphereDegree (i, b) ((equatorTorusPair n).singularHomologyπ ℤₘ 2 a) =
      sphereTwoHomologyIso.hom (ContinuousMap.singularHomologyMap ℤ 2
        ((ContinuousMap.eval i).comp (equatorRoundProduct n)) a) := by
  let P := equatorTorusProjection i
  have h := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality P ℤₘ 2) a
  change equatorSpherePair.singularHomologyπ ℤₘ 2
      (ContinuousMap.singularHomologyMap ℤ 2 (TopPair.Hom.fst P).hom a) =
    TopPair.singularHomologyMap P ℤₘ 2 ((equatorTorusPair n).singularHomologyπ ℤₘ 2 a) at h
  unfold torusHemisphereDegree
  rw [ConcreteCategory.comp_apply]
  change hemisphereDegree b ((TopPair.singularHomologyMap P ℤₘ 2)
    (((equatorTorusPair n).singularHomologyπ ℤₘ 2) a)) = _
  rw [← h, hemisphereDegree_absolute]
  let proj : C(Fin n → OnePoint ℂ, OnePoint ℂ) := (TopPair.Hom.fst P).hom
  change sphereTwoHomologyIso.hom (ContinuousMap.singularHomologyMap ℤ 2
    (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere))
    (ContinuousMap.singularHomologyMap ℤ 2 proj a)) = _
  have hf : (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)).comp proj =
      (ContinuousMap.eval i).comp (equatorRoundProduct n) :=
    ContinuousMap.ext fun x ↦ congrArg OnePoint.homeomorphSphere (equatorTorusProjection_apply i x)
  rw [← ContinuousMap.singularHomologyMap_comp, hf]

private def roundFactorDegree (i : Fin n)
    (a : IntegralSecondHomology (Fin n → UnitSphere)) : ℤ :=
  sphereTwoHomologyIso.hom
    (ContinuousMap.singularHomologyMap ℤ 2
      (ContinuousMap.eval i : C(Fin n → UnitSphere, UnitSphere)) a)

set_option maxHeartbeats 450000 in
private theorem sphereBackground_evaluation (q : Fin n → Kˣ)
    (a : IntegralSecondHomology (Fin n → UnitSphere)) :
    ((TopCat.of (Fin n → UnitSphere)).singularKronecker (R := ℤₘ) ℤ 2
      (sphereBackground K q)).hom a =
      ∑ i, roundFactorDegree i a • Additive.ofMul (q i) := by
  unfold sphereBackground summedSphereClass
  simp only [map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let f : C(Fin n → UnitSphere, UnitSphere) := ContinuousMap.eval i
  have h := TopCat.singularKronecker_naturality (R := ℤₘ) (M := Uₘ K)
    (TopCat.ofHom f) ℤ 2 (sphereClassOfUnit K (q i))
  rw [singularKronecker_sphereClassOfUnit] at h
  unfold roundFactorDegree
  exact ConcreteCategory.congr_hom h a

omit [IsAlgClosed K] in
private theorem equatorBackgroundCharacter_absolute (q : Fin n → Kˣ)
    (a : IntegralSecondHomology (Fin n → OnePoint ℂ)) :
    equatorBackgroundCharacter q ((equatorTorusPair n).singularHomologyπ ℤₘ 2 a) =
      ∑ i, roundFactorDegree i (ContinuousMap.singularHomologyMap ℤ 2 (equatorRoundProduct n) a) •
        Additive.ofMul (q i) := by
  rw [equatorBackgroundCharacter, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := ContinuousMap.singularHomologyMap_comp (k := ℤ) (n := 2)
    (ContinuousMap.eval i : C(Fin n → UnitSphere, UnitSphere)) (equatorRoundProduct n) a
  have hi := (torusDegree_absolute i true a).trans (congrArg sphereTwoHomologyIso.hom h)
  exact congrArg (fun d : ℤ ↦ d • Additive.ofMul (q i)) hi

set_option maxHeartbeats 350000 in
/-- The ambient class of the equator lift is the project's factor-sphere background,
transported to Riemann sphere coordinates. -/
theorem equatorAmbientBackground_eq_sphereBackground (q : Fin n → Kˣ) :
    equatorAmbientBackground q =
      pullbackTwo (Uₘ K) (equatorRoundProduct n) (sphereBackground K q) := by
  let X := TopCat.of (Fin n → OnePoint ℂ)
  let Y := TopCat.of (Fin n → UnitSphere)
  let f : X ⟶ Y := TopCat.ofHom (equatorRoundProduct n)
  let : Injective (Uₘ K) := injective_units_module K
  apply (X.singularKroneckerEquiv (R := ℤₘ) (M := Uₘ K) ℤ 2).injective
  simp only [TopCat.singularKroneckerEquiv_apply]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (a : IntegralSecondHomology (Fin n → OnePoint ℂ)) ↦ ?_
  have hl := (equatorBackgroundBrane q).evaluate_absolute a
  rw [evaluate_equatorBackgroundBrane] at hl
  have hn := ConcreteCategory.congr_hom
    (TopCat.singularKronecker_naturality (R := ℤₘ) (M := Uₘ K) f ℤ 2 (sphereBackground K q)) a
  have hr := sphereBackground_evaluation q
    (ContinuousMap.singularHomologyMap ℤ 2 (equatorRoundProduct n) a)
  exact hl.symm.trans ((equatorBackgroundCharacter_absolute q a).trans (hr.symm.trans hn.symm))

set_option maxHeartbeats 500000 in
/-- The relative hemisphere class as a polygon class with a single boundary label. -/
def equatorHemispherePolygon (v : Fin n × Bool) :
    PolygonClass (TopCat.of (Fin n → OnePoint ℂ)) (fun _ : Unit ↦ equatorTorus n) :=
  (PolygonClass.disc (X := TopCat.of (Fin n → OnePoint ℂ))
    (fun _ : Unit ↦ equatorTorus n) ()).hom (hemisphereClass v)

set_option maxHeartbeats 500000 in
/-- The background weight of the hemisphere computed by relative polygon evaluation. -/
def equatorHemispherePolygonValue (q : Fin n → Kˣ) (v : Fin n × Bool) : Additive Kˣ :=
  PolygonClass.evaluate (X := TopCat.of (Fin n → OnePoint ℂ)) (fun _ : Unit ↦ equatorTorus n)
    (fun _ ↦ equatorBackgroundBrane q) (equatorHemispherePolygon v)

/-- The one-label polygon evaluation gives the prescribed hemisphere weight. -/
theorem polygonEvaluation_hemisphereClass (q : Fin n → Kˣ) (v : Fin n × Bool) :
    equatorHemispherePolygonValue q v =
      Additive.ofMul (if v.2 then q v.1 else 1) := by
  unfold equatorHemispherePolygonValue equatorHemispherePolygon
  erw [PolygonClass.evaluate_disc, evaluate_equatorBackgroundBrane]
  exact equatorBackgroundCharacter_hemisphereClass q v

omit [IsAlgClosed K] in
/-- Holonomy on the positively traversed boundary of a hemisphere. Its winding in
the chosen factor is one for the inner hemisphere and minus one for the outer. -/
def equatorHemisphereHolonomy (z : Fin n → Kˣ) (v : Fin n × Bool) : Kˣ :=
  z v.1 ^ (if v.2 then (-1 : ℤ) else 1)

/-- The boundary loop in a specified circle factor of the standard hemisphere disc. -/
def hemisphereBoundaryCircleMap (v : Fin n × Bool) (p : Fin n → Circle) (j : Fin n) :
    C(Circle, Circle) :=
  ⟨fun w ↦ (standardThrough v p).boundaryValue w j, by
    simp only [boundaryValue_standardThrough_apply]
    split_ifs
    · exact continuous_const.mul continuous_inv
    · exact continuous_const.mul continuous_id
    · exact continuous_const⟩

/-- The boundary winding is positive in the affine hemisphere, negative in the
inverted hemisphere and zero in a constant factor. -/
theorem degree_hemisphereBoundaryCircleMap (v : Fin n × Bool) (p : Fin n → Circle)
    (j : Fin n) :
    Circle.degree (hemisphereBoundaryCircleMap v p j).toBasedLoop =
      if j = v.1 then (if v.2 then -1 else 1) else 0 := by
  by_cases h : j = v.1
  · rw [ite_eq_left h]
    rcases v with ⟨i, b⟩
    cases b
    · have he := Circle.degree_congr (hemisphereBoundaryCircleMap (i, false) p j).toBasedLoop
        ((Path.refl (p j)).mul Circle.expLoop) (fun t ↦ by
          rw [ContinuousMap.toBasedLoop_apply, unitToCircle_apply, ← Circle.expLoop_apply]
          change (standardThrough (i, false) p).boundaryValue (Circle.expLoop t) j = _
          rw [boundaryValue_standardThrough_apply]
          simp [h])
      simpa [Circle.degree_expLoop] using he
    · have he := Circle.degree_congr (hemisphereBoundaryCircleMap (i, true) p j).toBasedLoop
        ((Path.refl (p j)).mul Circle.expLoop.inv) (fun t ↦ by
          rw [ContinuousMap.toBasedLoop_apply, unitToCircle_apply, ← Circle.expLoop_apply]
          change (standardThrough (i, true) p).boundaryValue (Circle.expLoop t) j = _
          rw [boundaryValue_standardThrough_apply]
          simp [h])
      simpa [Circle.degree_expLoop] using he
  · rw [ite_eq_right h]
    refine (Circle.degree_congr _ (Path.refl (p j)) ?_).trans (Circle.degree_refl _)
    intro t
    rw [ContinuousMap.toBasedLoop_apply, unitToCircle_apply, ← Circle.expLoop_apply]
    change (standardThrough v p).boundaryValue (Circle.expLoop t) j = _
    rw [boundaryValue_standardThrough_apply, ite_eq_right h]
    rfl

omit [IsAlgClosed K] in
/-- The local-system holonomy is the product of the units raised to the geometric
boundary windings of the explicit hemisphere. -/
theorem equatorHemisphereHolonomy_eq_prod (z : Fin n → Kˣ) (v : Fin n × Bool)
    (p : Fin n → Circle) :
    equatorHemisphereHolonomy z v =
      ∏ j, z j ^ Circle.degree (hemisphereBoundaryCircleMap v p j).toBasedLoop := by
  classical
  rw [Finset.prod_eq_single v.1]
  · rw [degree_hemisphereBoundaryCircleMap, ite_eq_left rfl, equatorHemisphereHolonomy]
  · intro j _ hj
    rw [degree_hemisphereBoundaryCircleMap, ite_eq_right hj, zpow_zero]
  · simp

omit [IsAlgClosed K] in
/-- The class weight after local-system specialization. -/
def equatorHemisphereWeight (q z : Fin n → Kˣ) (v : Fin n × Bool) : K :=
  ↑((if v.2 then q v.1 else 1) * equatorHemisphereHolonomy z v)

/-- The hemisphere contribution combines relative polygon evaluation and boundary holonomy. -/
theorem equatorHemisphereWeight_eq_polygonEvaluation (q z : Fin n → Kˣ)
    (v : Fin n × Bool) (p : Fin n → Circle) :
    equatorHemisphereWeight q z v =
      ↑(Additive.toMul (equatorHemispherePolygonValue q v) *
        ∏ j, z j ^ Circle.degree (hemisphereBoundaryCircleMap v p j).toBasedLoop) := by
  rw [polygonEvaluation_hemisphereClass, equatorHemisphereWeight,
    equatorHemisphereHolonomy_eq_prod z v p]
  rfl

private instance evaluationFibreFintype (v : Fin n × Bool) (p : Fin n → Circle) :
    Fintype {m : MarkedHemisphereModuli v // hemisphereEvaluationEquiv v m = p} :=
  Fintype.ofEquiv PUnit.{1} (hemisphereEvaluationFibreEquiv v p).symm

omit [IsAlgClosed K] in
/-- Sum of specialized weights over all boundary-evaluation fibres in the hemisphere classes. -/
def equatorWeightedDiscCount (q z : Fin n → Kˣ) (p : Fin n → Circle) : K :=
  ∑ v : Fin n × Bool,
    Fintype.card {m : MarkedHemisphereModuli v // hemisphereEvaluationEquiv v m = p} •
      equatorHemisphereWeight q z v

omit [IsAlgClosed K] in
/-- Each evaluation fibre contributes the weight of its hemisphere once. -/
theorem equatorWeightedDiscCount_eq_sum (q z : Fin n → Kˣ) (p : Fin n → Circle) :
    equatorWeightedDiscCount q z p =
      ∑ i, ((z i : K) + (q i : K) * ((z i : K)⁻¹)) := by
  have he (v : Fin n × Bool) :
      Fintype.card {m : MarkedHemisphereModuli v // hemisphereEvaluationEquiv v m = p} = 1 := by
    have hcard : Fintype.card (PUnit.{1}) = 1 := Fintype.card_punit
    exact (Fintype.card_congr (hemisphereEvaluationFibreEquiv v p)).trans hcard
  simp only [equatorWeightedDiscCount, he, one_nsmul, Fintype.sum_prod_type,
    Fintype.sum_bool, equatorHemisphereWeight, equatorHemisphereHolonomy]
  simp [add_comm]

namespace EquatorJacobian

omit [IsAlgClosed K] in
/-- The universal contribution in a hemisphere class, with values in the Laurent algebra. -/
def equatorUniversalHemisphereWeight (q : Fin n → K) (v : Fin n × Bool) : Laurent (Fin n) K :=
  if v.2 then
    algebraMap K (Laurent (Fin n) K) (q v.1) * ((laurentCoordinate (K := K) v.1)⁻¹).val
  else (laurentCoordinate (K := K) v.1).val

omit [IsAlgClosed K] in
/-- Summing the universal hemisphere weights gives the Laurent potential. -/
theorem sum_equatorUniversalHemisphereWeight (q : Fin n → K) :
    (∑ v : Fin n × Bool, equatorUniversalHemisphereWeight q v) = laurentPotential q := by
  rw [Fintype.sum_prod_type, laurentPotential]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [equatorUniversalHemisphereWeight, potentialSummand, add_comm]

omit [IsAlgClosed K] in
private theorem evaluation_inv_coordinate (z : Fin n → Kˣ) (i : Fin n) :
    evaluation z ↑((laurentCoordinate (K := K) i)⁻¹) = ↑((z i)⁻¹) := by
  let x := laurentCoordinate (K := K) i
  have hx : (↑(x⁻¹) : Laurent (Fin n) K) * (↑x : Laurent (Fin n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h := congrArg (evaluation z) hx
  change evaluation z (((laurentCoordinate (K := K) i)⁻¹).val *
    (laurentCoordinate (K := K) i).val) =
    evaluation z 1 at h
  rw [map_mul, map_one, evaluation_coordinate] at h
  apply mul_right_cancel₀ (Units.ne_zero (z i))
  rwa [← Units.val_mul, inv_mul_cancel, Units.val_one]

omit [IsAlgClosed K] in
/-- Evaluating the universal Laurent potential at the local system gives the weighted
count through any point of the product torus. -/
theorem equatorWeightedDiscCount_eq_evaluation_laurentPotential (q z : Fin n → Kˣ)
    (p : Fin n → Circle) :
    equatorWeightedDiscCount q z p = evaluation z (laurentPotential (fun i ↦ (q i : K))) := by
  rw [equatorWeightedDiscCount_eq_sum, laurentPotential, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [potentialSummand, map_add, map_mul, evaluation_coordinate, evaluation_inv_coordinate,
    AlgHom.commutes, Algebra.algebraMap_self_apply, Units.val_inv_eq_inv_val]

omit [IsAlgClosed K] in
/-- The weighted hemisphere count vanishes at the critical local system in characteristic two. -/
theorem equatorWeightedDiscCount_eq_zero_of_sq [CharP K 2] (q z : Fin n → Kˣ)
    (h : ∀ i, (z i : K) ^ 2 = (q i : K)) (p : Fin n → Circle) :
    equatorWeightedDiscCount q z p = 0 := by
  rw [equatorWeightedDiscCount_eq_evaluation_laurentPotential, evaluation_potential z h]

end EquatorJacobian

end JainFirst
