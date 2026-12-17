module

public import JainFirst.Floer.V3.Weights
import all JainFirst.Floer.V3.Weights
import all JainFirst.CliffordSmithBridge
import all JainFirst.EquatorTorusHomology
import all JainFirst.EquatorDisc

/-!
# The oriented circle coordinates of the round Clifford torus

The homeomorphism is induced by the same sphere chart as the integrated hemisphere
calculation. Its coordinate equation determines it uniquely. The factor projection and
insertion therefore use these actual coordinates, including the complementary unit point.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open Topology

namespace JainFirst.Floer.V3

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type}

private def roundCircleProduct : C(Dart E → Circle, Dart E → UnitSphere) :=
  ⟨fun p i ↦ OnePoint.homeomorphSphere ((p i : ℂ) : OnePoint ℂ),
    continuous_pi fun i ↦ OnePoint.homeomorphSphere.continuous.comp
      (OnePoint.continuous_coe.comp
        (continuous_subtype_val.comp (continuous_apply i)))⟩

private theorem roundCircleProduct_injective :
    Function.Injective (roundCircleProduct (E := E)) := by
  intro p q h
  funext i
  apply Circle.ext
  exact OnePoint.coe_injective (OnePoint.homeomorphSphere.injective (congrFun h i))

private theorem range_roundCircleProduct :
    Set.range (roundCircleProduct (E := E)) = cliffordTorus (Dart E) := by
  ext p
  constructor
  · rintro ⟨a, rfl⟩ i
    exact (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mp ⟨a i, rfl⟩
  · intro hp
    have h (i : Dart E) :
        OnePoint.homeomorphSphere.symm (p i) ∈ sphereEquator := by
      apply (CliffordClosedOpen.sphereEquator_iff_round_coordinate_zero _).mpr
      simpa only [Homeomorph.apply_symm_apply] using hp i
    choose a ha using h
    refine ⟨a, funext fun i ↦ ?_⟩
    change OnePoint.homeomorphSphere ((a i : ℂ) : OnePoint ℂ) = p i
    exact (congrArg OnePoint.homeomorphSphere (ha i)).trans
      (OnePoint.homeomorphSphere.apply_symm_apply _)

/-- The actual round equator coordinates, with no lattice or orientation choices. -/
def normalizationTorusCoordinates :
    cliffordTorus (Dart E) ≃ₜ (Dart E → Circle) :=
  ((((roundCircleProduct (E := E)).continuous.isClosedEmbedding
    roundCircleProduct_injective).isEmbedding.toHomeomorph).trans
      (Homeomorph.setCongr range_roundCircleProduct)).symm

/-- The constructed coordinates satisfy the frozen V3 coordinate equation. -/
theorem TorusCoordinates_holds :
    TorusCoordinates (normalizationTorusCoordinates (E := E)) := by
  intro p i
  have h : (roundCircleProduct (normalizationTorusCoordinates p)) = p.val := by
    have he := congrArg Subtype.val (normalizationTorusCoordinates.symm_apply_apply p)
    exact (IsEmbedding.toHomeomorph_apply_coe
      ((roundCircleProduct (E := E)).continuous.isClosedEmbedding
        roundCircleProduct_injective).isEmbedding _).symm.trans he
  exact (congrFun h i).symm

/-- The coordinate equation leaves no choice of torus homeomorphism. -/
theorem torusCoordinates_unique
    {e f : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)}
    (he : TorusCoordinates e) (hf : TorusCoordinates f) : e = f := by
  apply Homeomorph.ext
  intro p
  funext i
  apply Circle.ext
  exact OnePoint.coe_injective
    (OnePoint.homeomorphSphere.injective ((he p i).symm.trans (hf p i)))

variable (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : TorusCoordinates e)

include he

/-- The complementary point in a factor insertion is the round unit point. -/
theorem torusCoordinates_unit (i : Dart E) :
    (e.symm (fun _ ↦ 1)).val i = OnePoint.homeomorphSphere ((1 : ℂ) : OnePoint ℂ) := by
  simpa only [Homeomorph.apply_symm_apply, Circle.coe_one] using
    he (e.symm (fun _ ↦ 1)) i

/-- A factor projection reads the sphere chart in that actual ambient coordinate. -/
@[simp] theorem torusProjection_fst_apply (i : Dart E) (p : Dart E → UnitSphere) :
    TopPair.Hom.fst (torusProjection e he i) p = OnePoint.homeomorphSphere.symm (p i) :=
  TopPair.ofSubsetMap_fst_apply _ _ _

/-- A factor insertion varies its specified coordinate and fixes the other coordinates. -/
@[simp] theorem torusFactor_fst_apply (i j : Dart E) (y : OnePoint ℂ) :
    TopPair.Hom.fst (torusFactor e he i) y j =
      if j = i then OnePoint.homeomorphSphere y
      else OnePoint.homeomorphSphere ((1 : ℂ) : OnePoint ℂ) := by
  classical
  unfold torusFactor
  rw [TopPair.ofSubsetMap_fst_apply]
  change (if j = i then OnePoint.homeomorphSphere y else (e.symm (fun _ ↦ 1)).val j) = _
  rw [torusCoordinates_unit e he]

/-- Projection onto the inserted coordinate is the identity of the equator pair. -/
theorem torusFactor_comp_projection (i : Dart E) :
    torusFactor e he i ≫ torusProjection e he i = 𝟙 equatorSpherePair := by
  apply TopPair.hom_ext_of_fst
  ext y
  simp

/-- A different factor projection kills the relative homology of an inserted sphere. -/
theorem torusFactor_projection_homology_zero (i j : Dart E) (hji : j ≠ i) :
    TopPair.singularHomologyMap (torusFactor e he i ≫ torusProjection e he j) Zₘ 2 = 0 := by
  let p : equatorSpherePair.snd := ⟨((1 : ℂ) : OnePoint ℂ), ⟨1, rfl⟩⟩
  apply TopPair.singularHomologyMap_eq_zero_of_fac
    (torusFactor e he i ≫ torusProjection e he j) Zₘ (TopCat.ofHom (.const _ p))
  ext y
  simp only [TopPair.Hom.fst_comp, TopCat.comp_app, torusProjection_fst_apply,
    torusFactor_fst_apply, ite_eq_right hji, Homeomorph.symm_apply_apply]
  rfl

end JainFirst.Floer.V3
