module

public import JainFirst.Floer.V3.Cards.NormalizationCoordinates
public import JainFirst.Floer.V3.Cards.NormalizationWinding
import all JainFirst.EquatorTorusWeights
import all JainFirst.Floer.V3.Weights
import all JainFirst.RelativeEvaluation
import all JainFirst.EquatorDisc
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V2.Perturbations
import all Mathlib.Algebra.Homology.ComplexShape
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import all TauCeti.Topology.Category.TopPair

/-!
# Disc winding and the hemisphere sign

Relative chains can be lifted with a prescribed representative of their connecting class.
This identifies the actual side-cocycle evaluation of an included disc with its boundary
period. The integrated complex-disc orientation and exponential-loop calculation then
fix the sign of the standard circle generator.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open HomologicalComplex

namespace JainFirst.Floer.V3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

/-- Physical winding is the negative of the library's standard circle coordinate. -/
theorem circleHomologyWinding_eq_neg_standard :
    circleHomologyWinding = -(Circle.singularHomologyOneIso Zₘ).hom := by
  apply (cancel_epi (Circle.singularHomologyOneIso Zₘ).inv).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h := circleHomologyWinding_loopSingularHomologyClass Circle.expLoop
  rw [loopSingularHomologyClass_expLoop_eq_neg_standard, map_neg,
    Circle.degree_expLoop] at h
  change circleHomologyWinding ((Circle.singularHomologyOneIso Zₘ).inv 1) = _
  have hi := ConcreteCategory.congr_hom (Circle.singularHomologyOneIso Zₘ).inv_hom_id (1 : ℤ)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hi
  change _ = -((Circle.singularHomologyOneIso Zₘ).hom
    ((Circle.singularHomologyOneIso Zₘ).inv 1))
  rw [hi]
  linarith

variable {V E : Type} [Fintype E] (G : Graph V E)
  (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (positive : Bool)
  (ν : PolygonClass (TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) →+
    (Dart E → ℤ))
  (ω : ∀ _i : Dart E, (Cₛ (TopCat.of (cliffordTorus (Dart E)))).X 1 ⟶ Zₘ)
  (hω : WindingRepresentative e positive ω) (hν : UniversalBoundaryWinding G ν ω)

include hω hν in
set_option maxHeartbeats 800000 in
/-- The actual universal winding on an included disc is its coordinate boundary period. -/
private theorem universalBoundaryWinding_disc
    (B : DiscClass (cliffordTorus (Dart E))) (i : Dart E) :
    ν (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) none B) i =
      torusPeriod e positive i
        ((TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
          (cliffordTorus (Dart E))).singularHomologyδ Zₘ 2 1 (by simp) B) := by
  let P := TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
    (cliffordTorus (Dart E))
  let A := Cₛ P.snd
  let R := P.singularChainComplex Zₘ
  obtain ⟨z, hz⟩ := A.moduleCat_homologyπ_surjective 1 (P.singularHomologyδ Zₘ 2 1 (by simp) B)
  have hS := P.shortExact_singularChainComplexShortComplex Zₘ
  obtain ⟨c, r, hc, hq, hr⟩ :=
    hS.moduleCat_exists_d_eq_of_δ_eq 2 1 (by simp) B z hz.symm
  obtain ⟨r', hr', hd⟩ := PolygonClass.disc_ofChains
    (X := TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) none c
    (A.iCycles 1 z) hc
  have heq : r' = r := R.moduleCat_iCycles_injective 2 (hr'.trans hq)
  rw [heq] at hd
  have hrR : R.homologyπ 2 r = B := hr
  have hd' : PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) none B =
        PolygonClass.ofChains (X := TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) c
          (PolygonClass.side (X := TopCat.of (Dart E → UnitSphere))
            (V2.decoratedLabels G) none 1 (A.iCycles 1 z)) :=
    (congrArg (PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (V2.decoratedLabels G) none) hrR).symm.trans hd
  rw [hd', hν.1]
  have hs : PolygonClass.side (X := TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) none 1 ≫
      (universalSide G).f 1 = 𝟙 (A.X 1) := by
    rw [PolygonClass.side, ← comp_f, universalSide, Sigma.ι_comp_desc]
    rfl
  rw [← ModuleCat.comp_apply (PolygonClass.side
    (X := TopCat.of (Dart E → UnitSphere)) (V2.decoratedLabels G) none 1), hs]
  have hp := ConcreteCategory.congr_hom (hω i).2 z
  exact hp.trans (congrArg (torusPeriod e positive i) hz)

variable (he : TorusCoordinates e)

private def coordinateMap (j : Dart E) :
    TopCat.of (cliffordTorus (Dart E)) ⟶ TopCat.of Circle :=
  TopCat.ofHom ⟨fun p ↦ e p j, (continuous_apply j).comp e.continuous⟩

private def hemisphereBoundary (i j : Dart E) (b : Bool) : C(Circle, Circle) :=
  ((coordinateMap e j).hom.comp
    (TopPair.Hom.snd ((EquatorDisc.standard b 1).pairMap ≫ torusFactor e he i)).hom).comp
      sphereOneIsoCircleUnlifted.inv.hom

omit [Fintype E] in
private theorem hemisphereBoundary_apply (i j : Dart E) (b : Bool) (w : Circle) :
    hemisphereBoundary e he i j b w =
      (by classical exact if j = i then (if b then w⁻¹ else w) else 1) := by
  classical
  let u := (EquatorDisc.standard b 1).pairMap ≫ torusFactor e he i
  let z := sphereOneIsoCircleUnlifted.inv w
  let p := TopPair.Hom.snd u z
  apply Circle.ext
  apply OnePoint.coe_injective
  apply OnePoint.homeomorphSphere.injective
  change OnePoint.homeomorphSphere ((e p j : ℂ) : OnePoint ℂ) = _
  rw [← he p j]
  have hp := congrFun (TopPair.Hom.w_apply u z) j
  change p.val j = TopPair.Hom.fst u (TopCat.diskBoundaryInclusion 2 z) j at hp
  rw [hp]
  simp only [u, TopPair.Hom.fst_comp, TopCat.comp_app, torusFactor_fst_apply,
    EquatorDisc.pairMap_fst_apply, EquatorDisc.standard_apply,
    diskComplexParameter_boundary_eq_circle, z, Iso.inv_hom_id_apply,
    Circle.coe_one, one_mul]
  by_cases hji : j = i
  · simp only [ite_eq_left hji]
    cases b <;> simp [hemisphereChart, OnePoint.invChart_symm_of_ne_zero
      (Circle.coe_ne_zero w)]
  · simp [hji]

omit [Fintype E] in
private theorem degree_hemisphereBoundary (i j : Dart E) (b : Bool) :
    Circle.degree (hemisphereBoundary e he i j b).toBasedLoop =
      (by classical exact if j = i then (if b then -1 else 1) else 0) := by
  classical
  by_cases hji : j = i
  · have hmap : hemisphereBoundary e he i j b =
        hemisphereBoundaryCircleMap (n := 1) (0, b) (fun _ ↦ 1) 0 := by
      ext w
      rw [hemisphereBoundary_apply]
      simp [hemisphereBoundaryCircleMap, EquatorTorusDisc.boundaryValue_standardThrough_apply,
        hji]
    rw [hmap, degree_hemisphereBoundaryCircleMap]
    simp [hji]
  · have hloop : (hemisphereBoundary e he i j b).toBasedLoop =
        Path.refl (hemisphereBoundary e he i j b 1) := by
      ext t
      simp [ContinuousMap.toBasedLoop_apply, hemisphereBoundary_apply, hji]
    rw [hloop, Circle.degree_refl, ite_eq_right hji]

omit [Fintype E] in
private theorem torusHemisphere_boundaryPeriod (i j : Dart E) (b : Bool) :
    torusPeriod e false j
      ((TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
        (cliffordTorus (Dart E))).singularHomologyδ Zₘ 2 1 (by simp)
        (TopPair.singularHomologyMap (torusFactor e he i) Zₘ 2
          (EquatorDisc.standard b 1).relClass)) =
      (by classical exact if j = i then (if b then -1 else 1) else 0) := by
  let P := TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere))
    (cliffordTorus (Dart E))
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ
  let u := (EquatorDisc.standard b 1).pairMap ≫ torusFactor e he i
  have hB : TopPair.singularHomologyMap (torusFactor e he i) Zₘ 2
      (EquatorDisc.standard b 1).relClass =
        TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass := by
    rw [show u = _ ≫ _ from rfl, TopPair.singularHomologyMap_comp]
    rfl
  rw [hB]
  change (H.map (coordinateMap e j) ≫ (-(Circle.singularHomologyOneIso Zₘ).hom))
    (P.singularHomologyδ Zₘ 2 1 (by simp)
      (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass)) = _
  rw [← circleHomologyWinding_eq_neg_standard]
  change circleHomologyWinding (H.map (coordinateMap e j)
    (P.singularHomologyδ Zₘ 2 1 (by simp)
      (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass))) = _
  have hd := ConcreteCategory.congr_hom
    (TopPair.singularHomologyδ_naturality Zₘ u 2 1 (by simp)) complexOrientedDiskClass
  change H.map (TopPair.Hom.snd u)
      ((diskBoundaryPair 2).singularHomologyδ Zₘ 2 1 (by simp) complexOrientedDiskClass) =
    P.singularHomologyδ Zₘ 2 1 (by simp)
      (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) at hd
  rw [← hd, singularHomologyδ_complexOrientedDiskClass, diskBoundaryCircuit_def]
  have hm : H.map sphereOneIsoCircleUnlifted.inv ≫ H.map (TopPair.Hom.snd u) ≫
      H.map (coordinateMap e j) = H.map (TopCat.ofHom (hemisphereBoundary e he i j b)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hval : (H.map (coordinateMap e j) ≫ circleHomologyWinding)
      (H.map (TopPair.Hom.snd u) (H.map sphereOneIsoCircleUnlifted.inv
        (loopSingularHomologyClass Circle.expLoop))) =
      circleHomologyWinding (H.map (TopCat.ofHom (hemisphereBoundary e he i j b))
        (loopSingularHomologyClass Circle.expLoop)) :=
    ConcreteCategory.congr_hom (congrArg (fun f ↦ f ≫ circleHomologyWinding) hm)
      (loopSingularHomologyClass Circle.expLoop)
  simp only [ConcreteCategory.comp_apply] at hval
  erw [hval, map_loopSingularHomologyClass, circleHomologyWinding_loopSingularHomologyClass]
  refine (Circle.degree_congr _ (hemisphereBoundary e he i j b).toBasedLoop ?_).trans
    (degree_hemisphereBoundary e he i j b)
  intro t
  rw [Path.map_coe, Function.comp_apply, ContinuousMap.toBasedLoop_apply,
    unitToCircle_apply, ← Circle.expLoop_apply]
  rfl

include hν in
/-- The actual affine and outer hemisphere windings fix `positive = false`. -/
theorem TorusPeriodNormalization_holds
    (hω' : WindingRepresentative e false ω) : TorusPeriodNormalization G e he ν := by
  intro i j b
  erw [universalBoundaryWinding_disc G e false ν ω hω' hν]
  exact torusHemisphere_boundaryPeriod e he i j b

end JainFirst.Floer.V3
