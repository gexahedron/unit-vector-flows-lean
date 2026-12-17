module

public import JainFirst.DeterminantSquareDisk
public import JainFirst.RelativeLineWindingNaturality
import all TauCeti.Topology.Category.TopPair

/-!
# Section winding under an actual inverse bundle map

A complex bundle equivalence over the inverse of the prescribed coordinate
homeomorphism pulls a target section to a genuine source section. Its full
integral relative winding is unchanged. No tangent-ray comparison, numerical
Maslov function, or winding equality is an input.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Set TauCeti

namespace JainFirst.Pairwise.NativeCylindricalFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {X Y : TopCat.{0}} {ι κ : Type}
  (C : VectorBundleCore ℂ X ℂ ι) (D : VectorBundleCore ℂ Y ℂ κ)
  (f : X ≃ₜ Y)
  (A : ∀ y : Y, D.Fiber y ≃L[ℂ] C.Fiber (f.symm y))
  (hA : Continuous fun z : D.TotalSpace ↦ (⟨f.symm z.proj, A z.proj z.2⟩ : C.TotalSpace))

/-- The section obtained by the actual inverse complex bundle map. -/
def inverseBundleSection (sec : ∀ y : Y, D.Fiber y) (x : X) : C.Fiber x :=
  A (f x) (sec (f x))

include hA in
/-- The inverse bundle construction is continuous in the actual bundle
topologies, rather than only in a chosen scalar chart. -/
theorem continuous_inverseBundleSection (sec : ∀ y : Y, D.Fiber y)
    (hsec : Continuous fun y ↦ (⟨y, sec y⟩ : D.TotalSpace)) :
    Continuous fun x ↦ (⟨x, inverseBundleSection C D f A sec x⟩ : C.TotalSpace) := by
  have h := hA.comp (hsec.comp f.continuous)
  refine h.congr fun x ↦ ?_
  apply TotalSpace.ext
  · exact f.symm_apply_apply x
  · rfl

/-- Nonvanishing is retained on the same supports under the prescribed
coordinate homeomorphism. -/
theorem inverseBundleSection_ne_zero (S : Set X) (T : Set Y)
    (hST : ∀ x, x ∈ S ↔ f x ∈ T)
    (sec : ∀ y : Y, D.Fiber y) (hnz : ∀ y : T, sec y.val ≠ 0)
    (x : S) : inverseBundleSection C D f A sec x.val ≠ 0 := by
  intro hz
  apply hnz ⟨f x.val, (hST x.val).mp x.property⟩
  exact (A (f x.val)).injective (hz.trans (map_zero (A (f x.val))).symm)

/-- Naturality for every full integral relative class. The bundle map is
complex linear and hence preserves the positive Thom normalization. -/
theorem inverseBundleSection_winding (S : Set X) (T : Set Y)
    (hST : ∀ x, x ∈ S ↔ f x ∈ T)
    (sec : ∀ y : Y, D.Fiber y)
    (hsec : Continuous fun y ↦ (⟨y, sec y⟩ : D.TotalSpace))
    (hnz : ∀ y : T, sec y.val ≠ 0)
    (b : ↥((TopPair.ofSubset S).singularHomology Zₘ 2)) :
    complexLineSectionWinding (determinantSquareSectionPairMap (P := TopPair.ofSubset S)
        (C := C) (inverseBundleSection C D f A sec)
        (continuous_inverseBundleSection C D f A hA sec hsec)
        (inverseBundleSection_ne_zero C D f A S T hST sec hnz)) b =
      complexLineSectionWinding (determinantSquareSectionPairMap (P := TopPair.ofSubset T)
        (C := D) sec hsec hnz)
        (TopPair.singularHomologyMap (TopPair.ofSubsetIso f hST).hom Zₘ 2 b) := by
  let r := (TopPair.ofSubsetIso f hST).hom
  let s := determinantSquareSectionPairMap (P := TopPair.ofSubset T) (C := D) sec hsec hnz
  let g : C(Y, X) := ⟨f.symm, f.symm.continuous⟩
  let t := determinantSquareSectionPairMap (P := TopPair.ofSubset S) (C := C)
    (inverseBundleSection C D f A sec)
    (continuous_inverseBundleSection C D f A hA sec hsec)
    (inverseBundleSection_ne_zero C D f A S T hST sec hnz)
  have ht : t = (r ≫ s) ≫ complexLineThomPairMap g A hA := by
    apply TopPair.hom_ext_of_fst
    apply TopCat.ext
    intro x
    rw [TopPair.Hom.fst_comp, TopCat.comp_app, complexLineThomPairMap_fst_apply]
    change (⟨x, inverseBundleSection C D f A sec x⟩ : C.TotalSpace) =
      ⟨f.symm (f x), A (f x) (sec (f x))⟩
    apply TotalSpace.ext
    · exact (f.symm_apply_apply x).symm
    · rfl
  have hw : complexLineSectionWinding t =
      TopPair.singularHomologyMap r Zₘ 2 ≫ complexLineSectionWinding s := by
    rw [ht]
    exact (complexLineSectionWinding_naturality g A hA (r ≫ s)).trans
      (complexLineSectionWinding_comp s r).symm
  exact ConcreteCategory.congr_hom hw b

end JainFirst.Pairwise.NativeCylindricalFactor
