module

public import JainFirst.Floer.V4.Cards.PotentialGeometry
public import JainFirst.Floer.V4.Cards.PotentialWeights
public import JainFirst.Floer.V3.Cards.NormalizationCoordinates
public import JainFirst.EquatorTorusModuli
import all JainFirst.CliffordSmithBridge
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all JainFirst.Floer.V4.Cards.PotentialWeights
import all JainFirst.Floer.V3.Weights
import all JainFirst.EquatorTorusHomology
import all TauCeti.Topology.Category.TopPair

/-!
# Actual torus discs and the equator classification

The coordinate changes are maps of the actual relative pairs. They identify the Maslov
pairing and carry the classified hemisphere classes back to V3's fixed round classes.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JainFirst.Floer.V4

variable {E : Type} [Fintype E] {n : ℕ} (f : Fin n ≃ Dart E)

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Reindex the actual round torus pair into the classified complex equator pair. -/
def potentialTorusComplexPair :
    TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E)) ⟶
      equatorTorusPair n :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun p i ↦ OnePoint.homeomorphSphere.symm (p (f i)), by fun_prop⟩) fun p hp ↦
      mem_equatorTorus_iff.2 fun i ↦
        (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mpr
          (by simpa using hp (f i))

/-- The inverse map of relative pairs in the prescribed round coordinates. -/
def potentialTorusRoundPair : equatorTorusPair n ⟶
    TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E)) :=
  TopPair.ofSubsetMap (TopCat.ofHom
    ⟨fun p i ↦ OnePoint.homeomorphSphere (p (f.symm i)), by fun_prop⟩) fun p hp i ↦
      (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mp
        (mem_equatorTorus_iff.1 hp (f.symm i))

omit [Fintype E] in
/-- The complex-to-round and round-to-complex pair maps are inverse. -/
theorem potentialTorusComplexRound :
    potentialTorusComplexPair f ≫ potentialTorusRoundPair f = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, TopCat.comp_app]
  change (fun i ↦ OnePoint.homeomorphSphere
    (OnePoint.homeomorphSphere.symm (p (f (f.symm i))))) = p
  funext i
  simp

omit [Fintype E] in
/-- The round-to-complex and complex-to-round pair maps are inverse. -/
theorem potentialTorusRoundComplex :
    potentialTorusRoundPair f ≫ potentialTorusComplexPair f = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, TopCat.comp_app]
  change (fun i ↦ OnePoint.homeomorphSphere.symm
    (OnePoint.homeomorphSphere (p (f.symm (f i))))) = p
  funext i
  simp

/-- An actual round `J₀` disc supplies the equator discs used by the classification. -/
def potentialTorusComplexDisc
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (cliffordTorus (Dart E))
      (potentialProductStructure (Dart E))) : EquatorTorusDisc n :=
  fun i ↦ potentialEquatorDisc u (f i)

/-- The complex disc carries exactly the pushed-forward actual relative class. -/
theorem potentialTorusComplexDisc_relClass
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (cliffordTorus (Dart E))
      (potentialProductStructure (Dart E))) :
    (potentialTorusComplexDisc f u).relClass =
      TopPair.singularHomologyMap (potentialTorusComplexPair f) Zₘ 2 u.val.relClass := by
  have hp : (potentialTorusComplexDisc f u).pairMap =
      u.val.pairMap ≫ potentialTorusComplexPair f := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro z
    simp only [TopPair.Hom.fst_comp, TopCat.comp_app]
    change (fun i ↦ potentialSphereCoordinates (Dart E)
      (u.val (diskComplexParameter z)) (f i)) = _
    funext i
    exact potentialSphereCoordinates_apply (u.val (diskComplexParameter z)) (f i)
  rw [EquatorTorusDisc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

variable (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)

/-- A factor of the classified complex disc has the actual projected relative class. -/
theorem potentialEquatorDisc_relClass
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (cliffordTorus (Dart E))
      (potentialProductStructure (Dart E))) (i : Dart E) :
    (potentialEquatorDisc u i).relClass =
      TopPair.singularHomologyMap (V3.torusProjection e he i) Zₘ 2 u.val.relClass := by
  have hp : (potentialEquatorDisc u i).pairMap = u.val.pairMap ≫ V3.torusProjection e he i := by
    apply TopPair.hom_ext_of_fst
    ext z
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, V3.torusProjection_fst_apply,
      EquatorDisc.pairMap_fst_apply]
    exact potentialSphereCoordinates_apply _ _
  rw [EquatorDisc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

/-- The classified complex disc has precisely V3's fixed actual Maslov index. -/
theorem potentialTorusComplexDisc_maslov
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (cliffordTorus (Dart E))
      (potentialProductStructure (Dart E))) :
    equatorTorusRelativeMaslov n (potentialTorusComplexDisc f u).relClass =
      V3.torusMaslov e he u.val.relClass := by
  change (∑ i : Fin n, equatorRelativeMaslov.hom.comp
    (TopPair.singularHomologyMap (equatorTorusProjection i) Zₘ 2).hom)
      (potentialTorusComplexDisc f u).relClass = _
  rw [LinearMap.sum_apply]
  change (∑ i, equatorRelativeMaslov
    (TopPair.singularHomologyMap (equatorTorusProjection i) Zₘ 2
      (potentialTorusComplexDisc f u).relClass)) = _
  simp_rw [EquatorTorusDisc.map_relClass]
  change (∑ i, equatorRelativeMaslov (potentialEquatorDisc u (f i)).relClass) = _
  simp_rw [potentialEquatorDisc_relClass e he]
  exact f.sum_comp (fun i : Dart E ↦ (equatorRelativeMaslov
    (TopPair.singularHomologyMap (V3.torusProjection e he i) Zₘ 2 u.val.relClass) : ℤ))

omit [Fintype E] in
/-- The standard complex hemisphere maps to the actual round class in the V3 cards. -/
theorem potentialTorusRoundPair_hemisphere (v : Fin n × Bool) :
    TopPair.singularHomologyMap (potentialTorusRoundPair f) Zₘ 2 (hemisphereClass v) =
      torusHemisphereClass e he (f v.1, v.2) := by
  have hp : equatorTorusFactor (n := n) 1 v.1 ≫ potentialTorusRoundPair f =
      V3.torusFactor e he (f v.1) := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro p
    change (fun i : Dart E ↦ OnePoint.homeomorphSphere
      ((TopPair.Hom.fst (equatorTorusFactor (n := n) 1 v.1)) p (f.symm i))) =
        (TopPair.Hom.fst (V3.torusFactor e he (f v.1))) p
    funext i
    rw [V3.torusFactor_fst_apply]
    change OnePoint.homeomorphSphere
      (if f.symm i = v.1 then p else ((1 : ℂ) : OnePoint ℂ)) = _
    have hi : f.symm i = v.1 ↔ i = f v.1 := f.symm_apply_eq
    by_cases h : i = f v.1 <;> simp [hi, h]
  change TopPair.singularHomologyMap (potentialTorusRoundPair f) Zₘ 2
    (TopPair.singularHomologyMap (equatorTorusFactor (n := n) 1 v.1) Zₘ 2
      (EquatorDisc.standard v.2 1).relClass) = _
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hp]
  rfl

omit [Fintype E] in
/-- Complex coordinates recover the corresponding basis class from every round hemisphere. -/
theorem potentialTorusComplexPair_hemisphere (v : Dart E × Bool) :
    TopPair.singularHomologyMap (potentialTorusComplexPair f) Zₘ 2
      (torusHemisphereClass e he v) = hemisphereClass (f.symm v.1, v.2) := by
  have hr := potentialTorusRoundPair_hemisphere f e he (f.symm v.1, v.2)
  simp only [f.apply_symm_apply] at hr
  rw [← hr, ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
    potentialTorusRoundComplex, TopPair.singularHomologyMap_id]
  rfl

include f in
omit [Fintype E] in
/-- Distinct sphere/hemisphere labels give distinct actual round relative classes. -/
theorem torusHemisphereClass_injective : Injective (torusHemisphereClass e he) := by
  intro v w hvw
  have h := congrArg (TopPair.singularHomologyMap (potentialTorusComplexPair f) Zₘ 2) hvw
  rw [potentialTorusComplexPair_hemisphere f e he,
    potentialTorusComplexPair_hemisphere f e he] at h
  have hb : equatorTorusHemisphereBasis n (f.symm v.1, v.2) =
      equatorTorusHemisphereBasis n (f.symm w.1, w.2) := by simpa using h
  have hv := (equatorTorusHemisphereBasis n).injective hb
  have h1 : v.1 = w.1 :=
    f.symm.injective (congrArg (fun t : Fin n × Bool ↦ t.1) hv)
  have h2 : v.2 = w.2 := congrArg (fun t : Fin n × Bool ↦ t.2) hv
  exact Prod.ext h1 h2

/-- The fixed V3 Maslov pairing is two on every actual round hemisphere class. -/
theorem torusMaslov_torusHemisphereClass (v : Dart E × Bool) :
    V3.torusMaslov e he (torusHemisphereClass e he v) = 2 := by
  classical
  unfold V3.torusMaslov torusHemisphereClass
  rw [Finset.sum_eq_single v.1]
  · have hp : TopPair.singularHomologyMap (V3.torusProjection e he v.1) Zₘ 2
        (TopPair.singularHomologyMap (V3.torusFactor e he v.1) Zₘ 2
          (EquatorDisc.standard v.2 1).relClass) = (EquatorDisc.standard v.2 1).relClass := by
      change (TopPair.singularHomologyMap (V3.torusFactor e he v.1) Zₘ 2 ≫
        TopPair.singularHomologyMap (V3.torusProjection e he v.1) Zₘ 2) _ = _
      rw [← TopPair.singularHomologyMap_comp, V3.torusFactor_comp_projection,
        TopPair.singularHomologyMap_id]
      rfl
    exact (congrArg (fun B ↦ (equatorRelativeMaslov B : ℤ)) hp).trans
      (equatorRelativeMaslov_standard v.2 1)
  · intro j _ hj
    have hp : TopPair.singularHomologyMap (V3.torusProjection e he j) Zₘ 2
        (TopPair.singularHomologyMap (V3.torusFactor e he v.1) Zₘ 2
          (EquatorDisc.standard v.2 1).relClass) = 0 := by
      change (TopPair.singularHomologyMap (V3.torusFactor e he v.1) Zₘ 2 ≫
        TopPair.singularHomologyMap (V3.torusProjection e he j) Zₘ 2) _ = _
      rw [← TopPair.singularHomologyMap_comp,
        V3.torusFactor_projection_homology_zero e he v.1 j hj]
      rfl
    exact (congrArg (fun B ↦ (equatorRelativeMaslov B : ℤ)) hp).trans (map_zero _)
  · simp

include f in
/-- Every actual `J₀` Maslov-two torus disc has one of the prescribed round hemisphere classes. -/
theorem potentialTorus_maslovTwo_support
    (u : HolomorphicDisc (sphereProductModel (Dart E)) (cliffordTorus (Dart E))
      (potentialProductStructure (Dart E)))
    (hμ : V3.torusMaslov e he u.val.relClass = 2) :
    ∃ v : Dart E × Bool, u.val.relClass = torusHemisphereClass e he v := by
  have hm : equatorTorusRelativeMaslov n (potentialTorusComplexDisc f u).relClass = 2 :=
    (potentialTorusComplexDisc_maslov f e he u).trans hμ
  obtain ⟨v, hv⟩ := (potentialTorusComplexDisc f u).maslov_eq_two_iff.mp hm
  refine ⟨(f v.1, v.2), ?_⟩
  have h := congrArg (TopPair.singularHomologyMap (potentialTorusRoundPair f) Zₘ 2) hv
  rw [potentialTorusRoundPair_hemisphere f e he] at h
  rw [potentialTorusComplexDisc_relClass, ← ConcreteCategory.comp_apply,
    ← TopPair.singularHomologyMap_comp, potentialTorusComplexRound,
    TopPair.singularHomologyMap_id] at h
  exact h

end JainFirst.Floer.V4
