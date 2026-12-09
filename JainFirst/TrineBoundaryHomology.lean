module

public import JainFirst.ProjectiveTrine
public import JainFirst.TrineBoundary
public import JainFirst.TrineRelativeDisc
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.Geometry.Sphere.Circle
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Basic

/-!
# The boundary class of the trine disc

The fundamental group of the trine is the two-element group, so its
nontrivial boundary loop remains nonzero under the degree-one Hurewicz map.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open scoped unitInterval

namespace JainFirst

private theorem roundTrineBoundaryLoop_piOne_ne_one :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk roundTrineBoundaryLoop) ≠ 1 := by
  intro h
  apply roundTrineBoundaryLoop_not_homotopic_refl
  apply Path.Homotopic.Quotient.eq.mp
  rw [Path.Homotopic.Quotient.mk_refl]
  exact congrArg FundamentalGroup.toPath h

private theorem roundTrineBoundaryLoop_abelianization_ne_one :
    Group.Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk roundTrineBoundaryLoop)) ≠ 1 := by
  intro h
  let e := trineHomeomorphRealProjectiveThree.toHomotopyEquiv.fundamentalGroupMulEquiv
    (roundTrineBoundary 1)
  let hπ := e.trans (RealProjectiveSpace.fundamentalGroupMulEquivAt 3 (by decide) _)
  let f := Group.Abelianization.lift hπ.toMonoidHom
  apply roundTrineBoundaryLoop_piOne_ne_one
  apply hπ.injective
  simpa [f] using congrArg f h

/-- The class of the boundary loop is nonzero in integral first homology of the trine. -/
theorem roundTrineBoundaryLoop_homologyClass_ne_zero :
    HurewiczOne.H₁AddEquivHomology (TopCat.of TrineLevel)
      (HurewiczOne.loopClass roundTrineBoundaryLoop) ≠ 0 := by
  rw [← HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk]
  intro h
  let e := HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of TrineLevel) (roundTrineBoundary 1)
  have h' := e.injective (h.trans e.map_zero.symm)
  exact roundTrineBoundaryLoop_abelianization_ne_one (congrArg Additive.toMul h')

/-- The continuous boundary map into the trine manifold. -/
def roundTrineBoundaryMap : C(Circle, TrineLevel) :=
  ⟨roundTrineBoundary, continuous_roundTrineBoundary⟩

private def circleOnce : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by
    have h : Circle.exp (2 * Real.pi) = 1 := Circle.exp_eq_one.mpr ⟨1, by simp⟩
    simp [h]

private theorem circleOnce_map_boundary :
    circleOnce.map roundTrineBoundaryMap.continuous = roundTrineBoundaryLoop := by
  ext1
  funext t
  exact (roundTrineBoundaryLoop_apply t).symm

/-- The boundary map induces a nonzero map on integral first homology. -/
theorem roundTrineBoundary_homologyMap_ne_zero :
    ContinuousMap.singularHomologyMap ℤ 1 roundTrineBoundaryMap ≠ 0 := by
  intro h
  have hmap := ContinuousMap.singularHomologyMap_loopClass roundTrineBoundaryMap circleOnce
  rw [h, LinearMap.zero_apply, circleOnce_map_boundary] at hmap
  exact roundTrineBoundaryLoop_homologyClass_ne_zero hmap.symm

/-- The pair map on the boundary is the round boundary map in circle coordinates. -/
theorem trineDiscPairMap_snd :
    TopPair.Hom.snd trineDiscPairMap =
      sphereOneIsoCircleUnlifted.hom ≫ TopCat.ofHom roundTrineBoundaryMap := by
  apply TopCat.ext
  intro w
  change TopCat.diskBoundary.{0} 2 at w
  apply Subtype.ext
  change roundTrineDisc (Complex.orthonormalBasisOneI.repr.symm
    (TopCat.diskBoundaryInclusion 2 w).down.val) =
      (roundTrineBoundary (sphereOneIsoCircleUnlifted.hom w)).val
  rw [roundTrineBoundary_val]
  have h₁ := congrArg Complex.orthonormalBasisOneI.repr.symm
    (TopCat.coe_diskBoundaryInclusion_apply_down 2 w)
  have h₂ := EuclideanSpace.coe_sphereHomeomorphCircle_apply w.down
  have h₃ := congrArg (fun z : Circle => (z : ℂ)) (sphereOneIsoCircleUnlifted_hom_apply w)
  exact congrArg roundTrineDisc (h₁.trans (h₃.trans h₂).symm)

local notation "intCoeffs" => ModuleCat.of ℤ ℤ
private abbrev H₁ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj intCoeffs

private theorem homologyMap_trineDiscPairMap_snd_ne_zero :
    H₁.map (TopPair.Hom.snd trineDiscPairMap) ≠ 0 := by
  intro h
  rw [trineDiscPairMap_snd] at h
  change H₁.map (sphereOneIsoCircleUnlifted.hom ≫ TopCat.ofHom roundTrineBoundaryMap) = 0 at h
  rw [H₁.map_comp] at h
  have hz : H₁.map (TopCat.ofHom roundTrineBoundaryMap) = 0 := by
    apply (cancel_epi (H₁.map sphereOneIsoCircleUnlifted.hom)).mp
    simpa only [comp_zero] using h
  apply roundTrineBoundary_homologyMap_ne_zero
  change (H₁.map (TopCat.ofHom roundTrineBoundaryMap)).hom = 0
  rw [hz, ModuleCat.hom_zero]

/-- The relative class of the explicit disc has nonzero boundary in integral first homology. -/
theorem trineDiscClass_boundary_ne_zero :
    trineDiscClass ≫ trinePair.singularHomologyδ intCoeffs 2 1 ≠ 0 := by
  intro h
  rw [trineDiscClass_boundary] at h
  let a := (reducedSingularHomologyTopCatSphereIso intCoeffs 1).inv
  let b := (reducedSingularHomologySuccIso intCoeffs 0).app (TopCat.diskBoundary.{0} 2)
  let f : TopCat.diskBoundary.{0} 2 ⟶ TopCat.of TrineLevel := TopPair.Hom.snd trineDiscPairMap
  have hf : H₁.map f ≠ 0 := homologyMap_trineDiscPairMap_snd_ne_zero
  apply hf
  apply (cancel_epi b.hom).mp
  apply (cancel_epi a).mp
  rw [comp_zero]
  have hb : b.hom = (reducedSingularHomologyι intCoeffs 1).app (TopCat.diskBoundary.{0} 2) :=
    congrArg (fun φ => φ.app (TopCat.diskBoundary.{0} 2))
      (reducedSingularHomologySuccIso_hom intCoeffs 0)
  exact (congrArg (fun k => a ≫ k ≫ H₁.map f) hb).trans
    (h.trans (comp_zero (f := a)).symm)

end JainFirst
