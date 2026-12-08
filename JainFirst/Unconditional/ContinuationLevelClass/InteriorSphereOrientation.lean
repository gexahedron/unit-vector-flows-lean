module

public import JainFirst.EquatorRelativeArea
public import TauCeti.AlgebraicTopology.Singular.Contractible
import all JainFirst.EquatorDisc
import all JainFirst.EquatorRelativeArea
import all TauCeti.Topology.Category.TopPair

/-!
# Calibrate a true compactly supported sphere using the positive disk

The same original map is used on the Riemann sphere and on its inner
hemisphere. If the actual exterior is constant, its outer hemisphere
factors through a point pair and contributes zero. The orientation is
the existing complex orientation of the two actual positive hemispheres,
not a newly declared choice of sphere generator.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Set TauCeti Topology
open OnePoint (infty)

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {M : Type} [TopologicalSpace M]

private theorem native_standard_outer_constant
    (f : C(OnePoint ℂ,M)) (p : M)
    (hInf : f infty = p) (hOut : ∀ z : ℂ, 1 ≤ ‖z‖ → f z = p)
    (z : TopCat.disk.{0} 2) :
    f ((EquatorDisc.standard true 1) (diskComplexParameter z)) = p := by
  let w := diskComplexParameter z
  have hw : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1
    (TrineHolomorphicDisc.diskComplexParameter_mem z)
  rw [EquatorDisc.standard_apply]
  change f ((OnePoint.invChart (𝕜 := ℂ)).symm ((↑(1 : Circle) : ℂ) * w)) = p
  simp only [Circle.coe_one,one_mul]
  by_cases he : w = 0
  · have h := hemisphereChart_symm_zero true
    change (OnePoint.invChart (𝕜 := ℂ)).symm 0 = infty at h
    rw [he,h,hInf]
  · rw [OnePoint.invChart_symm_of_ne_zero he]
    apply hOut
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.2 he)).2 hw

/-- The relative projection of the *actual* compactly supported
oriented sphere class is the positive disk class of its literal affine
closed-disc restriction. In particular, the convention agrees with
the sphere class used for the native continuation bubble payloads. -/
theorem affineSphere_relativeClass_eq_inner_disk_of_constant_exterior
    (f : C(OnePoint ℂ,M)) (p : M)
    (hInf : f infty = p) (hOut : ∀ z : ℂ, 1 ≤ ‖z‖ → f z = p) :
    ∃ j : diskBoundaryPair.{0} 2 ⟶ TopPair.ofSubset (X := TopCat.of M) {p},
      (∀ z : TopCat.disk.{0} 2, TopPair.Hom.fst j z = f (diskComplexParameter z)) ∧
      (TopPair.ofSubset (X := TopCat.of M) {p}).singularHomologyπ Zₘ 2
        (ContinuousMap.singularHomologyMap ℤ 2 f equatorRiemannSphereClass) =
        TopPair.singularHomologyMap j Zₘ 2 complexOrientedDiskClass := by
  let P := TopPair.ofSubset (X := TopCat.of M) {p}
  let F : equatorSpherePair ⟶ P :=
    TopPair.ofSubsetMap (B := sphereEquator) (B' := {p}) (TopCat.ofHom f) (by
      rintro _ ⟨w,rfl⟩
      exact mem_singleton_iff.2 (hOut _ (Circle.norm_coe w).ge))
  let d₀ := (EquatorDisc.standard false 1).pairMap
  let d₁ := (EquatorDisc.standard true 1).pairMap
  refine ⟨d₀ ≫ F,?_,?_⟩
  · intro z
    change f ((EquatorDisc.standard false 1) (diskComplexParameter z)) = _
    simp [EquatorDisc.standard_apply,hemisphereChart,OnePoint.affineChart_symm_apply]
  let pt := TopPair.ofSubset (X := TopCat.of Unit) (univ : Set Unit)
  let A : diskBoundaryPair.{0} 2 ⟶ pt :=
    TopPair.ofHom (TopCat.ofHom (ContinuousMap.const _ ()))
      (TopCat.ofHom (ContinuousMap.const _ ⟨(),mem_univ _⟩)) (TopCat.ext fun _ ↦ rfl)
  let B : pt ⟶ P :=
    TopPair.ofSubsetMap (B := (univ : Set Unit)) (B' := {p})
      (TopCat.ofHom (ContinuousMap.const _ p)) (fun _ _ ↦ mem_singleton p)
  have hAB : d₁ ≫ F = A ≫ B := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext (native_standard_outer_constant f p hInf hOut)
  have hpt : IsZero (pt.singularHomology Zₘ 2) :=
    TopPair.isZero_singularHomology_of_surjective_map pt Zₘ
      (fun x ↦ ⟨⟨x,mem_univ _⟩,rfl⟩) 2
  have hUpper : TopPair.singularHomologyMap (d₁ ≫ F) Zₘ 2 complexOrientedDiskClass = 0 := by
    rw [hAB,TopPair.singularHomologyMap_comp,hpt.eq_of_tgt (TopPair.singularHomologyMap A Zₘ 2) 0,
      zero_comp]
    rfl
  have hNatur := ConcreteCategory.congr_hom (TopPair.singularHomologyπ_naturality F Zₘ 2)
    equatorRiemannSphereClass
  have hπ : P.singularHomologyπ Zₘ 2
      (ContinuousMap.singularHomologyMap ℤ 2 f equatorRiemannSphereClass) =
      TopPair.singularHomologyMap F Zₘ 2
        (equatorSpherePair.singularHomologyπ Zₘ 2 equatorRiemannSphereClass) := hNatur
  calc
    _ = TopPair.singularHomologyMap F Zₘ 2
        (equatorSpherePair.singularHomologyπ Zₘ 2 equatorRiemannSphereClass) := hπ
    _ = _ := by
      rw [← standardHemisphere_sum_eq_sphereImage,map_add]
      have hF (d : diskBoundaryPair.{0} 2 ⟶ equatorSpherePair) :
          TopPair.singularHomologyMap F Zₘ 2
              (TopPair.singularHomologyMap d Zₘ 2 complexOrientedDiskClass) =
            TopPair.singularHomologyMap (d ≫ F) Zₘ 2 complexOrientedDiskClass := by
        rw [TopPair.singularHomologyMap_comp]
        rfl
      change TopPair.singularHomologyMap F Zₘ 2
          (TopPair.singularHomologyMap d₀ Zₘ 2 complexOrientedDiskClass) +
        TopPair.singularHomologyMap F Zₘ 2
          (TopPair.singularHomologyMap d₁ Zₘ 2 complexOrientedDiskClass) = _
      rw [hF d₀,hF d₁,hUpper,add_zero]

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.affineSphere_relativeClass_eq_inner_disk_of_constant_exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.affineSphere_relativeClass_eq_inner_disk_of_constant_exterior
