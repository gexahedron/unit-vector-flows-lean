module

public import JainFirst.DiscLocalHomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

/-!
# Finite local decomposition of a disc class

The complex coordinate of the standard disk sends its generator to a local orientation at
the origin. Extending that orientation to the plane lets us identify the image along any
finite subset of the open disc with Tau Ceti's fundamental class. The finite-set decomposition
then applies to maps into relative homology along an arbitrary target subset.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti Topology

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ
set_option quotPrecheck false in
local notation "liftedInt" => ModuleCat.of ℤ (ULift.{0} ℤ)

private def integralCoefficientsIso : liftedInt ≅ intCoeffs :=
  (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso

private def relativeCoefficientsNatIso (n : ℕ) :
    TopPair.singularHomologyFunctor liftedInt n ≅
      TopPair.singularHomologyFunctor intCoeffs n := by
  rw [TopPair.singularHomologyFunctor_eq_chainComplexFunctor,
    TopPair.singularHomologyFunctor_eq_chainComplexFunctor]
  exact Functor.isoWhiskerRight
    ((TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)).mapIso integralCoefficientsIso)
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)

/-- Identify relative singular homology over `ULift ℤ` with relative homology over `ℤ`. -/
def integralRelativeHomologyIso (P : TopPair.{0}) (n : ℕ) :
    P.singularHomology liftedInt n ≅ P.singularHomology intCoeffs n :=
  (eqToIso (TopPair.singularHomologyFunctor_obj P liftedInt n)).symm ≪≫
    (relativeCoefficientsNatIso n).app P ≪≫
    eqToIso (TopPair.singularHomologyFunctor_obj P intCoeffs n)

/-- The integral coefficient identification commutes with maps of pairs. -/
@[reassoc]
theorem integralRelativeHomologyIso_naturality {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) :
    TopPair.singularHomologyMap f liftedInt n ≫ (integralRelativeHomologyIso Q n).hom =
      (integralRelativeHomologyIso P n).hom ≫ TopPair.singularHomologyMap f intCoeffs n := by
  have h := (relativeCoefficientsNatIso n).hom.naturality f
  rw [TopPair.singularHomologyFunctor_map, TopPair.singularHomologyFunctor_map] at h
  simpa only [integralRelativeHomologyIso, Iso.trans_hom, Iso.symm_hom, eqToIso.inv,
    eqToIso.hom, Iso.app_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.comp_id] using
    congrArg (fun g ↦ eqToHom (TopPair.singularHomologyFunctor_obj P liftedInt n).symm ≫
      g ≫ eqToHom (TopPair.singularHomologyFunctor_obj Q intCoeffs n)) h

/-- The generator of the standard relative two-disc used by the trine intersection maps. -/
@[expose]
def standardDiskClass : ↥((diskBoundaryPair.{0} 2).singularHomology intCoeffs 2) :=
  (singularHomologyDiskBoundaryPairIso intCoeffs 2).inv 1

/-- The disk mapped into the plane relative to the complement of an interior subset. -/
@[expose]
def diskToComplexLocalPairAt {S : Set ℂ} (hS : S ⊆ ball 0 1) :
    diskBoundaryPair.{0} 2 ⟶ TopPair.ofSubset (Sᶜ : Set (TopCat.of ℂ)) := by
  let g := diskComplexParameter.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (w : TopCat.diskBoundary.{0} 2) : g w ∈ Sᶜ := by
    intro hw
    have h := mem_ball_zero_iff.1 (hS hw)
    change ‖diskComplexParameter (TopCat.diskBoundaryInclusion 2 w)‖ < 1 at h
    rw [norm_diskComplexParameter_boundary] at h
    exact (lt_irrefl _ h)
  exact TopPair.ofHom (TopCat.ofHom diskComplexParameter)
    (TopCat.ofHom ⟨fun w ↦ ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩) (by ext; rfl)

/-- The ambient map to the plane is the complex parameter of the disk. -/
@[simp]
theorem diskToComplexLocalPairAt_fst_apply {S : Set ℂ} (hS : S ⊆ ball 0 1)
    (z : TopCat.disk.{0} 2) :
    TopPair.Hom.fst (diskToComplexLocalPairAt hS) z = diskComplexParameter z :=
  rfl

private def diskOrientationIso : liftedInt ≅ localHomology liftedInt {(0 : ℂ)} 2 := by
  letI := isIso_homologyMap_diskToComplexLocalPair 2
  exact integralCoefficientsIso ≪≫ (singularHomologyDiskBoundaryPairIso intCoeffs 2).symm ≪≫
    asIso (TopPair.singularHomologyMap diskToComplexLocalPair intCoeffs 2) ≪≫
    (integralRelativeHomologyIso _ 2).symm

/-- The orientation of the complex plane extending the disk's local generator at the origin. -/
def diskPlaneOrientation : HomologicalOrientation ℂ ℂ 2 :=
  HomologicalOrientation.ofSimplyConnectedSpace 0
    ⟨diskOrientationIso.hom 1, isLocalOrientation_inv_one diskOrientationIso.symm⟩

private def diskClassAlong {S : Set ℂ} (hS : S ⊆ ball 0 1) : ↥(localHomology liftedInt S 2) :=
  (integralRelativeHomologyIso _ 2).inv
    (TopPair.singularHomologyMap (diskToComplexLocalPairAt hS) intCoeffs 2 standardDiskClass)

private theorem diskClassAlong_zero (h : ({0} : Set ℂ) ⊆ ball 0 1) :
    diskClassAlong h = (diskPlaneOrientation 0).val := by
  have hp : diskToComplexLocalPairAt h = diskToComplexLocalPair :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [diskPlaneOrientation, HomologicalOrientation.ofSimplyConnectedSpace_apply_self]
  simp only [diskClassAlong, hp, diskOrientationIso, Iso.trans_hom, Iso.symm_hom, asIso_hom,
    ConcreteCategory.comp_apply, standardDiskClass]
  rfl

private theorem diskClassAlong_restriction {S T : Set ℂ} (h : S ⊆ T) (hT : T ⊆ ball 0 1) :
    localHomologyRestriction liftedInt h 2 (diskClassAlong hT) =
      diskClassAlong (h.trans hT) := by
  let f : TopPair.ofSubset (Tᶜ : Set (TopCat.of ℂ)) ⟶
      TopPair.ofSubset (Sᶜ : Set (TopCat.of ℂ)) :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of ℂ)) (compl_subset_compl.2 h)
  have hf : diskToComplexLocalPairAt hT ≫ f = diskToComplexLocalPairAt (h.trans hT) := by
    apply TopPair.hom_ext_of_fst
    have hfst : TopPair.Hom.fst f = 𝟙 (TopCat.of ℂ) :=
      TopPair.ofSubsetMap_fst _ _
    rw [TopPair.Hom.fst_comp, hfst]
    exact TopCat.ext fun _ ↦ rfl
  apply (ConcreteCategory.bijective_of_isIso (integralRelativeHomologyIso _ 2).hom).injective
  rw [localHomologyRestriction_def]
  change (integralRelativeHomologyIso _ 2).hom
      (TopPair.singularHomologyMap f liftedInt 2 (diskClassAlong hT)) = _
  rw [← ConcreteCategory.comp_apply, integralRelativeHomologyIso_naturality]
  simp only [ConcreteCategory.comp_apply, diskClassAlong, Iso.inv_hom_id_apply]
  rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hf]

private theorem diskClassAlong_fundamental {S : Set ℂ} (hS : S.Finite) (h : S ⊆ ball 0 1) :
    diskClassAlong h = diskPlaneOrientation.fundamentalClassOn Complex.finrank_real_complex
      hS.isCompact := by
  have hsub : insert (0 : ℂ) S ⊆ ball 0 1 := insert_subset (by simp) h
  obtain ⟨z, hz, hmax⟩ := (hS.insert 0).isCompact.exists_isMaxOn (insert_nonempty 0 S)
    (continuous_norm.continuousOn : ContinuousOn (norm : ℂ → ℝ) (insert 0 S))
  let K := closedBall (0 : ℂ) ‖z‖
  have hK : K ⊆ ball 0 1 := closedBall_subset_ball (mem_ball_zero_iff.1 (hsub hz))
  have hSK : S ⊆ K := fun w hw ↦ mem_closedBall_zero_iff.2 (hmax (mem_insert_of_mem _ hw))
  have h0K : (0 : ℂ) ∈ K := mem_closedBall_self (norm_nonneg _)
  have h0 : ({(0 : ℂ)} : Set ℂ) ⊆ K := singleton_subset_iff.2 h0K
  have : IsIso (localHomologyRestriction liftedInt h0 2) := by
    rw [localHomologyRestriction_def]
    exact isIso_singularHomologyMap_compl_of_starConvex liftedInt
      ((convex_closedBall (0 : ℂ) ‖z‖).starConvex h0K) h0K
      (isCompact_closedBall (0 : ℂ) ‖z‖).isBounded 2
  have hKclass : diskClassAlong hK = diskPlaneOrientation.fundamentalClassOn
      Complex.finrank_real_complex (isCompact_closedBall (0 : ℂ) ‖z‖) := by
    apply (ConcreteCategory.bijective_of_isIso
      (localHomologyRestriction liftedInt h0 2)).injective
    rw [diskClassAlong_restriction, diskClassAlong_zero,
      diskPlaneOrientation.localHomologyRestriction_fundamentalClassOn
        Complex.finrank_real_complex (isCompact_closedBall (0 : ℂ) ‖z‖) h0K]
  rw [← diskClassAlong_restriction hSK hK, hKclass,
    diskPlaneOrientation.localHomologyRestriction_fundamentalClassOn_of_subset]

/-- The disk orientation at `z`, read in local homology of an open neighborhood. -/
@[expose]
def diskLocalOrientation {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ↥(localHomology liftedInt ({⟨z, hz⟩} : Set U) 2) :=
  (localHomologyIsoOfIsOpenEmbedding liftedInt hU.isOpenEmbedding_subtypeVal ⟨z, hz⟩ 2).inv
    (diskPlaneOrientation z).val

/-- A disc's relative class pushed to a target pair is a sum of the images of the
local orientations at the finitely many preimages of the target subset. The chosen open
neighborhood of each point must isolate it from the other preimages. -/
theorem diskHomologyMap_eq_sum_local {X : Type} [TopologicalSpace X] (f : C(ℂ, X))
    {S : Set ℂ} {T : Set X} (hS : S.Finite) (hDisc : S ⊆ ball 0 1) (hf : f ⁻¹' T ⊆ S)
    {U : ℂ → Set ℂ} (hU : ∀ z, IsOpen (U z)) (hzU : ∀ z, z ∈ U z)
    (hUS : ∀ z, ∀ w ∈ U z, w ∈ S → w = z) :
    (TopPair.singularHomologyMap (diskToComplexLocalPairAt hDisc) intCoeffs 2 ≫
      localHomologyMap intCoeffs f hf 2) standardDiskClass =
      ∑ z ∈ hS.toFinset, (integralRelativeHomologyIso _ 2).hom
        (localHomologyMap liftedInt (f.restrict (U z)) (S := {⟨z, hzU z⟩}) (T := T)
          (fun w hw ↦ Subtype.ext (hUS z w.1 w.2 (hf hw))) 2
          (diskLocalOrientation (hU z) (hzU z))) := by
  let g : TopPair.ofSubset (Sᶜ : Set (TopCat.of ℂ)) ⟶
      TopPair.ofSubset (Tᶜ : Set (TopCat.of X)) :=
    TopPair.ofSubsetMap (TopCat.ofHom f) ((mapsTo_preimage _ _).mono_left (compl_subset_compl.2 hf))
  have hpush :
      (TopPair.singularHomologyMap (diskToComplexLocalPairAt hDisc) intCoeffs 2 ≫
        localHomologyMap intCoeffs f hf 2) standardDiskClass =
      (integralRelativeHomologyIso _ 2).hom
        (localHomologyMap liftedInt f hf 2 (diskClassAlong hDisc)) := by
    simp only [localHomologyMap_def]
    change _ = (integralRelativeHomologyIso _ 2).hom
      (TopPair.singularHomologyMap g liftedInt 2 (diskClassAlong hDisc))
    rw [← ConcreteCategory.comp_apply, integralRelativeHomologyIso_naturality]
    simp only [ConcreteCategory.comp_apply, diskClassAlong, Iso.inv_hom_id_apply]
    rfl
  rw [hpush, diskClassAlong_fundamental hS,
    diskPlaneOrientation.fundamentalClassOn_eq_sum_localOrientationAlong
      Complex.finrank_real_complex hS hU hzU hUS, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [HomologicalOrientation.localOrientationAlong_def, diskLocalOrientation,
    ← ConcreteCategory.comp_apply]
  simp only [Category.assoc]
  erw [localHomologyMap_comp_assoc]
  rfl

end JainFirst
