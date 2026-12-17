module

public import JainFirst.Floer.V4.Cards.PotentialTorusSupport
public import JainFirst.Floer.V4.Cards.PotentialCounts
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.Cards.PotentialTorusSupport
import all JainFirst.Floer.V4.Cards.PotentialCounts
import all JainFirst.CliffordSmithBridge
import all JainFirst.EquatorTorusDisc
import all JainFirst.EquatorTorusHomology
import all JainFirst.EquatorTorusModuli

/-!
# Actual marked torus evaluation fibres at the product structure

The classified complex equator discs and the actual smooth round discs have the same
marked quotient. In each hemisphere class boundary evaluation is a bijection.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace JainFirst.Floer.V4

variable {E : Type} [Fintype E] {n : ℕ} (f : Fin n ≃ Dart E)
  (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)

private theorem hemisphereChart_symm_smooth (b : Bool) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (hemisphereChart b).symm := by
  cases b
  · have h : ((hemisphereChart false).symm : ℂ → OnePoint ℂ) =
        fun z : ℂ ↦ (z : OnePoint ℂ) := funext OnePoint.affineChart_symm_apply
    rw [h]
    exact (OnePoint.contMDiff_coe (𝕜 := ℂ)).of_le (by simp)
  · exact OnePoint.contMDiff_invChart_symm.of_le (by simp)

/-- The reindexed standard equator disc is smooth in the complex product charts. -/
theorem potentialReindexedStandard_smooth (v : Fin n × Bool) (p : Fin n → Circle) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, Dart E → ℂ) ∞
      (fun z i ↦ EquatorTorusDisc.standardThrough v p (f.symm i) z) := by
  rw [← pi_self_model ℂ ℂ (Dart E)]
  apply contMDiff_pi_iff.2
  intro i
  by_cases h : f.symm i = v.1
  · simp only [EquatorTorusDisc.standardThrough, ite_eq_left h,
      EquatorDisc.standard_apply]
    exact (hemisphereChart_symm_smooth v.2).comp
      (contMDiff_const.mul contMDiff_id)
  · simp only [EquatorTorusDisc.standardThrough, ite_eq_right h, EquatorDisc.const]
    exact contMDiff_const

include f in
/-- A standard complex hemisphere is an actual smooth round disc with the `J₀` equation. -/
@[expose] def potentialRoundStandardDisc (v : Fin n × Bool) (p : Fin n → Circle) :
    HolomorphicDisc (sphereProductModel (Dart E)) (cliffordTorus (Dart E))
      (potentialProductStructure (Dart E)) := by
  let U : ℂ → Dart E → OnePoint ℂ :=
    fun z i ↦ EquatorTorusDisc.standardThrough v p (f.symm i) z
  have hs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Dart E → ℂ) ∞ U := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (potentialReindexedStandard_smooth f v p).restrictScalars ℝ
  let u : Disc (sphereProductModel (Dart E)) (cliffordTorus (Dart E)) :=
    { toFun := (potentialSphereCoordinates (Dart E)).symm ∘ U
      smooth := ((potentialSphereCoordinates (Dart E)).symm.contMDiff.comp hs).contMDiffOn
      boundary := fun z hz i ↦ by
        exact (congrArg (fun x : UnitSphere ↦ (x : Vec3) 2)
          (potentialSphereCoordinates_symm_apply (U z) i)).trans
            ((CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mp
              ((EquatorTorusDisc.standardThrough v p (f.symm i)).boundary z hz)) }
  refine ⟨u, potentialDisc_isHolomorphic_of_coordinates u ?_⟩
  have hc : potentialSphereCoordinates (Dart E) ∘ u = U := by
    funext z
    exact (potentialSphereCoordinates (Dart E)).apply_symm_apply (U z)
  rw [hc]
  exact (potentialReindexedStandard_smooth f v p).mdifferentiable (by simp) |>.mdifferentiableOn

/-- The actual round standard disc represents the prescribed hemisphere class. -/
theorem potentialRoundStandardDisc_relClass (v : Fin n × Bool) (p : Fin n → Circle) :
    (potentialRoundStandardDisc f v p).val.relClass =
      torusHemisphereClass e he (f v.1, v.2) := by
  have hp : (potentialRoundStandardDisc f v p).val.pairMap =
      (EquatorTorusDisc.standardThrough v p).pairMap ≫ potentialTorusRoundPair f := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    rw [TopPair.Hom.fst_comp, TopCat.comp_app]
    change (fun i ↦ (potentialSphereCoordinates (Dart E)).symm
      (fun j ↦ EquatorTorusDisc.standardThrough v p (f.symm j) (diskComplexParameter z)) i) = _
    funext i
    exact potentialSphereCoordinates_symm_apply
      (fun j ↦ EquatorTorusDisc.standardThrough v p (f.symm j) (diskComplexParameter z)) i
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  change TopPair.singularHomologyMap (potentialTorusRoundPair f) (ModuleCat.of ℤ ℤ) 2
    (EquatorTorusDisc.standardThrough v p).relClass = _
  rw [EquatorTorusDisc.relClass_standardThrough, potentialTorusRoundPair_hemisphere f e he]

include he in
/-- At the boundary mark one the round standard disc has exactly the chosen value. -/
theorem potentialRoundStandardDisc_eval (v : Fin n × Bool) (p : cliffordTorus (Dart E)) :
    (potentialRoundStandardDisc f v (fun i ↦ e p (f i))).val 1 = p.val := by
  funext i
  change (potentialSphereCoordinates (Dart E)).symm
    (fun j ↦ EquatorTorusDisc.standardThrough v (fun k ↦ e p (f k)) (f.symm j) 1) i = _
  rw [potentialSphereCoordinates_symm_apply]
  have h := congrFun
    ((EquatorTorusDisc.standardThrough v (fun k ↦ e p (f k))).inclusion_boundaryValue 1)
      (f.symm i)
  rw [EquatorTorusDisc.boundaryValue_standardThrough] at h
  change (((e p (f (f.symm i)) : Circle) : ℂ) : OnePoint ℂ) = _ at h
  have hh : OnePoint.homeomorphSphere
      (EquatorTorusDisc.standardThrough v (fun k ↦ e p (f k)) (f.symm i) 1) =
        OnePoint.homeomorphSphere (((e p i : Circle) : ℂ) : OnePoint ℂ) := by
    simpa only [EquatorTorusDisc.map, Circle.coe_one, f.apply_symm_apply] using
      congrArg OnePoint.homeomorphSphere h.symm
  exact hh.trans (he p i).symm

private def equatorAutomorphism (a : ℂ → ℂ) (ha : IsEquatorDiskAutomorphism a) :
    DiscAutomorphism := by
  let b := ha.choose
  have h := ha.choose_spec
  exact
    { toFun := a
      invFun := b
      inverse := ⟨h.2.2.1, h.2.2.2⟩
      interior := h.1.mapsTo_ball
      interior_inv := h.2.1.mapsTo_ball
      boundary := h.1.mapsTo_sphere
      boundary_inv := h.2.1.mapsTo_sphere
      continuous := h.1.continuousOn
      continuous_inv := h.2.1.continuousOn
      holomorphic := h.1.differentiableOn
      holomorphic_inv := h.2.1.differentiableOn }

private theorem complexDisc_map_apply
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (cliffordTorus (Dart E))
      (potentialProductStructure (Dart E))) (z : ℂ) (i : Fin n) :
    (potentialTorusComplexDisc f u).map z i =
      OnePoint.homeomorphSphere.symm (u.val z (f i)) := by
  simp only [EquatorTorusDisc.map, potentialTorusComplexDisc, potentialEquatorDisc]
  exact potentialSphereCoordinates_apply (u.val z) (f i)

include he in
private theorem potentialTorusComplexDisc_boundaryValue
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (cliffordTorus (Dart E))
      (potentialProductStructure (Dart E))) (w : Circle) :
    (potentialTorusComplexDisc f u).boundaryValue w = fun i ↦ e (u.val.eval w) (f i) := by
  funext i
  apply Circle.ext
  apply OnePoint.coe_injective
  have h := congrFun ((potentialTorusComplexDisc f u).inclusion_boundaryValue w) i
  have h' := h.trans (complexDisc_map_apply f u (w : ℂ) i)
  have hp := congrArg OnePoint.homeomorphSphere.symm (he (u.val.eval w) (f i))
  simp only [Homeomorph.symm_apply_apply] at hp
  simpa only [equatorTorusInclusion, ContinuousMap.coe_mk] using h'.trans hp

private theorem marked_reparametrized_of_eval_eq (v : Fin n × Bool)
    (x y : MarkedDisc (L := cliffordTorus (Dart E)) (potentialProductStructure (Dart E)) 1
      (torusHemisphereClass e he (f v.1, v.2)))
    (hxy : x.map.val.eval (x.mark 0) = y.map.val.eval (y.mark 0)) :
    MarkedDisc.Reparametrized x y := by
  let xc : EquatorTorusDisc.MarkedHemisphereDiscs v :=
    ⟨(potentialTorusComplexDisc f x.map, x.mark 0), by
      rw [potentialTorusComplexDisc_relClass, x.class_eq,
        potentialTorusComplexPair_hemisphere f e he, f.symm_apply_apply]⟩
  let yc : EquatorTorusDisc.MarkedHemisphereDiscs v :=
    ⟨(potentialTorusComplexDisc f y.map, y.mark 0), by
      rw [potentialTorusComplexDisc_relClass, y.class_eq,
        potentialTorusComplexPair_hemisphere f e he, f.symm_apply_apply]⟩
  have hc : xc.val.1.boundaryValue xc.val.2 = yc.val.1.boundaryValue yc.val.2 := by
    change (potentialTorusComplexDisc f x.map).boundaryValue (x.mark 0) =
      (potentialTorusComplexDisc f y.map).boundaryValue (y.mark 0)
    rw [potentialTorusComplexDisc_boundaryValue f e he,
      potentialTorusComplexDisc_boundaryValue f e he, hxy]
  obtain ⟨a, ha, hm, hmapping⟩ :=
    (EquatorTorusDisc.markedReparametrization_iff_boundaryValue_eq xc yc).2 hc
  refine ⟨equatorAutomorphism a ha, ?_, ?_⟩
  · intro z hz
    change x.map.val z = y.map.val (a z)
    funext i
    apply OnePoint.homeomorphSphere.symm.injective
    have h := congrFun (hmapping hz) (f.symm i)
    change (potentialTorusComplexDisc f x.map).map z (f.symm i) =
      (potentialTorusComplexDisc f y.map).map (a z) (f.symm i) at h
    have hc := (complexDisc_map_apply f x.map z (f.symm i)).symm.trans
      (h.trans (complexDisc_map_apply f y.map (a z) (f.symm i)))
    simpa only [f.apply_symm_apply] using hc
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hm

/-- Each actual marked evaluation fibre in a prescribed round hemisphere class is a singleton. -/
theorem subsingleton_torusHemisphereEvaluationFiber (v : Fin n × Bool)
    (p : cliffordTorus (Dart E)) :
    Subsingleton (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (torusHemisphereClass e he (f v.1, v.2)) p) := by
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  apply Subtype.ext
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  exact Quotient.sound (marked_reparametrized_of_eval_eq f e he v x y (hx.trans hy.symm))

/-- Every point is attained by an actual standard disc in each round hemisphere class. -/
theorem nonempty_torusHemisphereEvaluationFiber (v : Fin n × Bool)
    (p : cliffordTorus (Dart E)) :
    Nonempty (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (torusHemisphereClass e he (f v.1, v.2)) p) := by
  let x : MarkedDisc (L := cliffordTorus (Dart E)) (potentialProductStructure (Dart E)) 1
      (torusHemisphereClass e he (f v.1, v.2)) :=
    { map := potentialRoundStandardDisc f v (fun i ↦ e p (f i))
      class_eq := potentialRoundStandardDisc_relClass f e he v _
      mark := ⟨fun _ ↦ ⟨1, by simp⟩, fun _ _ _ ↦ Subsingleton.elim _ _⟩ }
  refine ⟨⟨Quotient.mk _ x, Subtype.ext ?_⟩⟩
  exact potentialRoundStandardDisc_eval f e he v p

include f in
/-- Each hemisphere fibre indexed by an actual dart is subsingleton. -/
theorem subsingleton_torusHemisphereEvaluationFiber_all (v : Dart E × Bool)
    (p : cliffordTorus (Dart E)) :
    Subsingleton (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (torusHemisphereClass e he v) p) := by
  simpa only [f.apply_symm_apply] using
    subsingleton_torusHemisphereEvaluationFiber f e he (f.symm v.1, v.2) p

include f in
/-- Each actual dart and hemisphere has a marked disc through every torus point. -/
theorem nonempty_torusHemisphereEvaluationFiber_all (v : Dart E × Bool)
    (p : cliffordTorus (Dart E)) :
    Nonempty (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (torusHemisphereClass e he v) p) := by
  simpa only [f.apply_symm_apply] using
    nonempty_torusHemisphereEvaluationFiber f e he (f.symm v.1, v.2) p

include f in
/-- The actual round Maslov-two evaluation fibre consists of the two hemispheres per factor. -/
@[expose] def torusProductEvaluationEquiv (p : cliffordTorus (Dart E)) :
    (Dart E × Bool) ≃ MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (V3.torusMaslov e he) p := by
  let (v : Dart E × Bool) := subsingleton_torusHemisphereEvaluationFiber_all f e he v p
  let pick (v : Dart E × Bool) := (nonempty_torusHemisphereEvaluationFiber_all f e he v p).some
  let first : (Dart E × Bool) ≃
      Σ v, DiscEvaluationFiber (potentialProductStructure (Dart E))
        (torusHemisphereClass e he v) p :=
    Equiv.ofBijective (fun v ↦ ⟨v, pick v⟩) ⟨fun _ _ h ↦ congrArg Sigma.fst h, by
      rintro ⟨v, u⟩
      exact ⟨v, congrArg (Sigma.mk v) (Subsingleton.elim _ _)⟩⟩
  exact first.trans (classEvaluationPartition (potentialProductStructure (Dart E))
    (V3.torusMaslov e he) p (torusHemisphereClass e he)
      (torusHemisphereClass_injective f e he) (torusMaslov_torusHemisphereClass e he)
        (potentialTorus_maslovTwo_support f e he))

/-- The actual evaluation equivalence retains the prescribed round hemisphere class. -/
theorem torusProductEvaluationEquiv_class (p : cliffordTorus (Dart E)) (v : Dart E × Bool) :
    (torusProductEvaluationEquiv f e he p v).1.val = torusHemisphereClass e he v := rfl

include f in
/-- All actual `J₀` torus evaluation fibres are finite, without an analytic regularity premise. -/
theorem finite_torusProductEvaluationFiber (p : cliffordTorus (Dart E)) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (V3.torusMaslov e he) p) :=
  Finite.of_equiv _ (torusProductEvaluationEquiv f e he p)

end JainFirst.Floer.V4
