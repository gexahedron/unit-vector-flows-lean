module

public import JainFirst.TrineAffineRelativeDisc
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.Geometry.Sphere.Circle
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Local homology of the affine disc

The complex unit disc with its boundary maps to the complex plane relative to
the punctured plane. This induces an isomorphism on relative homology: the
ambient spaces are contractible and the punctured plane retracts to the
boundary circle. The affine inclusion into the Riemann sphere then preserves
the local class by excision.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti

namespace JainFirst

/-- The coordinate of the standard two-disc in the ordered real basis `1, I` of `ℂ`. -/
def diskComplexParameter : C(TopCat.disk.{0} 2, ℂ) :=
  ⟨fun z => Complex.orthonormalBasisOneI.repr.symm z.down.val,
    Complex.orthonormalBasisOneI.repr.symm.continuous.comp
      (continuous_subtype_val.comp continuous_uliftDown)⟩

/-- The boundary in complex coordinates has modulus one. -/
theorem norm_diskComplexParameter_boundary (w : TopCat.diskBoundary.{0} 2) :
    ‖diskComplexParameter (TopCat.diskBoundaryInclusion 2 w)‖ = 1 := by
  change ‖Complex.orthonormalBasisOneI.repr.symm (TopCat.diskBoundaryInclusion 2 w).down.val‖ = 1
  rw [LinearIsometryEquiv.norm_map]
  exact TopCat.norm_diskBoundaryInclusion w

/-- The complex coordinate of a boundary point agrees with the standard circle map. -/
theorem diskComplexParameter_boundary_eq_circle (w : TopCat.diskBoundary.{0} 2) :
    diskComplexParameter (TopCat.diskBoundaryInclusion 2 w) =
      (sphereOneIsoCircleUnlifted.hom w : ℂ) := by
  change Complex.orthonormalBasisOneI.repr.symm (TopCat.diskBoundaryInclusion 2 w).down.val =
    (sphereOneIsoCircleUnlifted.hom w : ℂ)
  rw [TopCat.coe_diskBoundaryInclusion_apply_down]
  exact (EuclideanSpace.coe_sphereHomeomorphCircle_apply w.down).symm.trans
    (congrArg (fun z : Circle => (z : ℂ)) (sphereOneIsoCircleUnlifted_hom_apply w)).symm

/-- The standard disc mapped into the plane relative to the complement of the origin. -/
def diskToComplexLocalPair : diskBoundaryPair.{0} 2 ⟶
    TopPair.ofSubset ({(0 : ℂ)}ᶜ : Set (TopCat.of ℂ)) := by
  let f := diskComplexParameter.comp (TopCat.diskBoundaryInclusion 2).hom
  have h (w : TopCat.diskBoundary.{0} 2) : f w ∈ ({(0 : ℂ)}ᶜ : Set ℂ) := by
    intro hz
    have hz' := norm_diskComplexParameter_boundary w
    change f w = 0 at hz
    change ‖f w‖ = 1 at hz'
    simp [hz] at hz'
  exact TopPair.ofHom (TopCat.ofHom diskComplexParameter)
    (TopCat.ofHom ⟨fun w => ⟨f w, h w⟩, f.continuous.subtype_mk h⟩) (by ext; rfl)

private abbrev diskBoundarySphereIso : TopCat.diskBoundary.{0} 2 ≅
    TopCat.of (sphere (0 : ℂ) 1) := sphereOneIsoCircleUnlifted

private theorem diskToComplexLocalPair_snd :
    TopPair.Hom.snd diskToComplexLocalPair =
      diskBoundarySphereIso.hom ≫
        TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : ℂ)).symm.toFun := by
  apply TopCat.ext
  intro w
  change TopCat.diskBoundary.{0} 2 at w
  apply Subtype.ext
  change diskComplexParameter (TopCat.diskBoundaryInclusion 2 w) =
    ((complSingletonHomotopyEquivSphere (0 : ℂ)).symm (diskBoundarySphereIso.hom w) : ℂ)
  have hrad := coe_complSingletonHomotopyEquivSphere_symm_apply (0 : ℂ)
    (diskBoundarySphereIso.hom w)
  refine Eq.trans ?_ hrad.symm
  change diskComplexParameter (TopCat.diskBoundaryInclusion 2 w) =
    (diskBoundarySphereIso.hom w : ℂ) + 0
  rw [add_zero]
  exact diskComplexParameter_boundary_eq_circle w

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The inclusion of the disc and its boundary into the plane and punctured plane
induces an isomorphism on integral relative homology. -/
theorem isIso_homologyMap_diskToComplexLocalPair (n : ℕ) :
    IsIso (TopPair.singularHomologyMap diskToComplexLocalPair intCoeffs n) := by
  have hfst (k : ℕ) : IsIso
      (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.fst diskToComplexLocalPair))
        intCoeffs k) := by
    change IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj intCoeffs).map
      (TopCat.ofHom diskComplexParameter))
    infer_instance
  have hsnd (k : ℕ) : IsIso
      (SSet.homologyMap (TopCat.toSSet.map (TopPair.Hom.snd diskToComplexLocalPair))
        intCoeffs k) := by
    rw [diskToComplexLocalPair_snd]
    erw [Functor.map_comp, SSet.homologyMap_comp]
    have h := (complSingletonHomotopyEquivSphere (0 : ℂ)).symm.isIso_homologyMap intCoeffs k
    have h₁ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj intCoeffs).mapIso
      diskBoundarySphereIso).isIso_hom
    exact IsIso.comp_isIso' h₁ h
  exact TopPair.isIso_singularHomologyMap_of_isIso intCoeffs diskToComplexLocalPair n
    (hfst n) (hsnd n) (fun k _ => hfst k) (fun k _ => hsnd k)

/-- The affine chart, read as a continuous embedding into the round sphere. -/
def affineRoundSphere : C(ℂ, UnitSphere) :=
  ⟨fun z => OnePoint.homeomorphSphere (z : OnePoint ℂ),
    OnePoint.homeomorphSphere.continuous.comp OnePoint.continuous_coe⟩

/-- Distinct affine coordinates give distinct points of the round sphere. -/
theorem affineRoundSphere_injective : Function.Injective affineRoundSphere :=
  OnePoint.homeomorphSphere.injective.comp OnePoint.coe_injective

/-- The local homology pair at the image of the origin of the affine sphere chart. -/
abbrev affineRoundSphereOriginPair : TopPair.{0} :=
  TopPair.ofSubset ({affineRoundSphere 0}ᶜ : Set (TopCat.of UnitSphere))

/-- The affine chart identifies local homology at the origin with local homology
at its image in the round sphere. -/
def affineRoundSphereLocalIso (n : ℕ) :
    localHomology intCoeffs {(0 : ℂ)} n ≅ localHomology intCoeffs {affineRoundSphere 0} n :=
  localHomologyIsoOfIsOpenEmbedding intCoeffs
    (OnePoint.homeomorphSphere.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe) 0 n

end JainFirst
