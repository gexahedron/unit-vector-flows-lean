module

public import JainFirst.LabelledDeterminantMaslov
public import JainFirst.Floer.V3.Cards.NormalizationWinding

/-!
# Actual determinant winding on a common absolute class

SOURCE-ONLY, UNCOMPILED. Two actual sections of the same complex line bundle
may be nonzero on different boundary supports. Their relative Thom windings
agree on the images of one ambient class. The proof uses the canonical actual
two-label Thom map, not a numerically chosen character or a Chern convention.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Restriction to ambient homology depends only on the actual complex line
bundle and its positive Thom normalization, even for different supports. -/
theorem complexLineSectionWinding_absolute_agreement
    {X : TopCat.{0}} {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)
    (S T : Set X) (s t : ∀ x : X, C.Fiber x)
    (hs : Continuous fun x ↦ (⟨x, s x⟩ : C.TotalSpace))
    (ht : Continuous fun x ↦ (⟨x, t x⟩ : C.TotalSpace))
    (hsnz : ∀ x : S, s x.val ≠ 0) (htnz : ∀ x : T, t x.val ≠ 0)
    (a : ↥((TopCat.toSSet.obj X).homology Zₘ 2)) :
    complexLineSectionWinding
      (determinantSquareSectionPairMap (P := TopPair.ofSubset S) (C := C) s hs hsnz)
      ((TopPair.ofSubset S).singularHomologyπ Zₘ 2 a) =
    complexLineSectionWinding
      (determinantSquareSectionPairMap (P := TopPair.ofSubset T) (C := C) t ht htnz)
      ((TopPair.ofSubset T).singularHomologyπ Zₘ 2 a) := by
  let L : Bool → Set X := fun b ↦ if b then T else S
  let sec : Bool → ∀ x : X, C.Fiber x := fun b ↦ if b then t else s
  have hsec : ∀ b, Continuous fun x ↦ (⟨x, sec b x⟩ : C.TotalSpace) := by
    intro b
    cases b
    · exact hs
    · exact ht
  have hnz : ∀ b, ∀ x : L b, sec b x.val ≠ 0 := by
    intro b
    cases b
    · exact hsnz
    · exact htnz
  let μ := closedDeterminantMaslov C L sec hsec hnz
  let d (b : Bool) : (PolygonClass.boundary L).ker :=
    ⟨PolygonClass.disc L b ((TopPair.ofSubset (L b)).singularHomologyπ Zₘ 2 a),
      PolygonClass.boundary_disc L b _⟩
  have hd : d false = d true := by
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (Floer.V3.polygonClass_disc_absolute L false) a).trans
      (ConcreteCategory.congr_hom (Floer.V3.polygonClass_disc_absolute L true) a).symm
  calc
    _ = μ (d false) :=
      (closedDeterminantMaslov_disc C L sec hsec hnz false _).symm
    _ = μ (d true) := congrArg μ hd
    _ = _ := closedDeterminantMaslov_disc C L sec hsec hnz true _

end JainFirst
