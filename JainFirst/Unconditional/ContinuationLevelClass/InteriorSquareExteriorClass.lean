module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorSquareOrientation
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorDiskExterior
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorSquareOrientation
import all JainFirst.DiscHomologyCore
import all JainFirst.SquareRelativeClass
import all TauCeti.Topology.Category.TopPair

/-!
# Same positive source class with the actual exterior retained

The compact rectangle and the affine unit disk map to the same
relative integral class in the actual exterior pair, not just the
puncture pair. This allows pushing the comparison through a capped map
that is constant off its disk, without forcing that map to be constant
on the interior punctured disk.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private theorem native_complexRelativeWinding_injective :
    Function.Injective complexRelativeWinding := by
  let := isIso_homologyMap_diskToComplexLocalPair 2
  let e := ((asIso (TopPair.singularHomologyMap diskToComplexLocalPair Zₘ 2)).symm ≪≫
    singularHomologyDiskBoundaryPairIso Zₘ 2).toLinearEquiv
  let q : ℤ →ₗ[ℤ] ℤ := complexRelativeWinding.hom.comp e.symm.toLinearMap
  have hq (z : ℤ) : q z = z * q 1 := by
    have h := q.map_smul z (1:ℤ)
    simpa only [smul_eq_mul,mul_one] using h
  have hn : q 1 ≠ 0 := by
    intro he
    let a := TopPair.singularHomologyMap diskToComplexLocalPair Zₘ 2 complexOrientedDiskClass
    have hx := hq (e a)
    change complexRelativeWinding (e.symm (e a)) = _ at hx
    rw [e.symm_apply_apply,he,mul_zero] at hx
    exact one_ne_zero (complexRelativeWinding_diskToComplexLocalPair.symm.trans hx)
  have hI : Function.Injective q := by
    intro x y h
    exact mul_right_cancel₀ hn ((hq x).symm.trans (h.trans (hq y)))
  intro x y hxy
  apply e.injective
  apply hI
  exact (congrArg complexRelativeWinding (e.symm_apply_apply x)).trans
    (hxy.trans (congrArg complexRelativeWinding (e.symm_apply_apply y)).symm)

/-- Even its corners are in the complement of the open circular disk.
The real axes and the orientation are untouched. -/
def centeredInteriorSquareExteriorPair : squareBoundaryPair ⟶ nativeDiskExteriorPair :=
  TopPair.ofSubsetMap (TopCat.ofHom centeredInteriorSquare) (by
    rintro ⟨s,t⟩ h
    change s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 at h
    change 1 ≤ ‖centeredInteriorSquare (s,t)‖
    rcases h with h|h|h|h
    · subst s
      exact (by simp [centeredInteriorSquare,Complex.mul_re] :
        1 ≤ |(centeredInteriorSquare (0,t)).re|).trans (Complex.abs_re_le_norm _)
    · subst s
      exact (by simp [centeredInteriorSquare,Complex.mul_re] :
        1 ≤ |(centeredInteriorSquare (1,t)).re|).trans (Complex.abs_re_le_norm _)
    · subst t
      exact (by simp [centeredInteriorSquare] :
        1 ≤ |(centeredInteriorSquare (s,0)).im|).trans (Complex.abs_im_le_norm _)
    · subst t
      exact (by simp [centeredInteriorSquare] :
        1 ≤ |(centeredInteriorSquare (s,1)).im|).trans (Complex.abs_im_le_norm _))

/-- The positive standard disk with its literal unit circle in the same
exterior pair. -/
def orientedDiskExteriorPair : diskBoundaryPair.{0} 2 ⟶ nativeDiskExteriorPair := by
  let g := diskComplexParameter.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (x : TopCat.diskBoundary.{0} 2) : g x ∈ nativeDiskExterior :=
    (norm_diskComplexParameter_boundary x).ge
  exact TopPair.ofHom (TopCat.ofHom diskComplexParameter)
    (TopCat.ofHom ⟨fun x ↦ ⟨g x,hg x⟩,g.continuous.subtype_mk hg⟩)
    (TopCat.ext fun _ ↦ rfl)

theorem centeredInteriorSquare_exteriorClass_eq_disk :
    TopPair.singularHomologyMap centeredInteriorSquareExteriorPair Zₘ 2 orientedSquareRelativeClass =
      TopPair.singularHomologyMap orientedDiskExteriorPair Zₘ 2 complexOrientedDiskClass := by
  let := isIso_nativeDiskExterior_to_punctured 2
  apply (ModuleCat.mono_iff_injective _).1
    (show Mono (TopPair.singularHomologyMap nativeDiskExterior_to_punctured Zₘ 2) from inferInstance)
  apply native_complexRelativeWinding_injective
  have hS : centeredInteriorSquareExteriorPair ≫ nativeDiskExterior_to_punctured =
      centeredInteriorSquarePair := by apply TopPair.hom_ext_of_fst; rfl
  have hD : orientedDiskExteriorPair ≫ nativeDiskExterior_to_punctured =
      diskToComplexLocalPair := by apply TopPair.hom_ext_of_fst; rfl
  have he (P : TopPair.{0}) (g : P ⟶ nativeDiskExteriorPair) (x : ↥(P.singularHomology Zₘ 2)) :
      TopPair.singularHomologyMap nativeDiskExterior_to_punctured Zₘ 2
          (TopPair.singularHomologyMap g Zₘ 2 x) =
        TopPair.singularHomologyMap (g ≫ nativeDiskExterior_to_punctured) Zₘ 2 x := by
    rw [TopPair.singularHomologyMap_comp]
    rfl
  rw [he,he,hS,hD,centeredInteriorSquare_relative_winding,
    complexRelativeWinding_diskToComplexLocalPair]

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.centeredInteriorSquare_exteriorClass_eq_disk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.centeredInteriorSquare_exteriorClass_eq_disk
