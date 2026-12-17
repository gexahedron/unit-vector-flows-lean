module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory
import Mathlib.CategoryTheory.Triangulated.Opposite.Triangulated
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Full faithfulness from split-generation

The five lemma shows that a comparison of homological functors which is an isomorphism
in all shifted degrees on the generators is an isomorphism throughout their triangulated
envelope. Applied to both Hom variables, this gives the propagation step in Section 2
of the proof of Jain's first conjecture.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ComposableArrows
open scoped ZeroObject

namespace JainFirst

section HomologicalComparison

variable {C A : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* A] [Abelian A]
    {H K : C ⥤ A} [H.IsHomological] [K.IsHomological] (α : H ⟶ K)

private abbrev triangleSequence (T : Triangle C) : ComposableArrows C 4 :=
  mk₄ T.invRotate.mor₁ T.mor₁ T.mor₂ T.mor₃

private theorem triangleSequence_map_exact (T : Triangle C) (hT : T ∈ distTriang C) :
    ComposableArrows.Exact (triangleSequence T ⋙ H) := by
  let s₀ := (shortComplexOfDistTriangle T.invRotate (inv_rot_of_distTriang T hT)).map H
  let s₁ := (shortComplexOfDistTriangle T hT).map H
  let s₂ := (shortComplexOfDistTriangle T.rotate (rot_of_distTriang T hT)).map H
  refine { zero := ?_, exact := ?_ }
  · intro i hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
      change i + 2 ≤ 4 at hi
      omega
    · exact s₀.zero
    · exact s₁.zero
    · exact s₂.zero
  · intro i hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by
      change i + 2 ≤ 4 at hi
      omega
    · exact H.map_distinguished_exact _ (inv_rot_of_distTriang T hT)
    · exact H.map_distinguished_exact _ hT
    · exact H.map_distinguished_exact _ (rot_of_distTriang T hT)

private theorem isIso_app_triangle_middle (T : Triangle C) (hT : T ∈ distTriang C)
    (h₀ : IsIso (α.app T.invRotate.obj₁)) (h₁ : IsIso (α.app T.obj₁))
    (h₃ : IsIso (α.app T.obj₃)) (h₄ : IsIso (α.app (T.obj₁⟦(1 : ℤ)⟧))) :
    IsIso (α.app T.obj₂) := by
  let φ := Functor.whiskerLeft (triangleSequence T) α
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
    (triangleSequence_map_exact (H := H) T hT) (triangleSequence_map_exact (H := K) T hT)
    φ (by change Epi (α.app T.invRotate.obj₁); infer_instance) h₁ h₃
    (by change Mono (α.app (T.obj₁⟦(1 : ℤ)⟧)); infer_instance)

private def comparisonIsIso : ObjectProperty C := fun X ↦ ∀ n : ℤ, IsIso (α.app (X⟦n⟧))

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [Abelian A] [H.IsHomological] [K.IsHomological] in
private theorem comparisonIsIso_app {X : C} (h : comparisonIsIso α X) : IsIso (α.app X) :=
  (NatTrans.isIso_app_iff_of_iso α ((shiftFunctorZero C ℤ).app X)).mp (h 0)

private instance comparisonIsIso_retracts : (comparisonIsIso α).IsStableUnderRetracts where
  of_retract r hy n :=
    (MorphismProperty.isomorphisms A).of_retract
      (α.retractArrowApp (r.map (shiftFunctor C n))) (hy n)

private instance comparisonIsIso_shift : (comparisonIsIso α).IsStableUnderShift ℤ :=
  ⟨fun m ↦ ⟨fun X hX n ↦
    (NatTrans.isIso_app_iff_of_iso α ((shiftFunctorAdd C m n).app X)).mp (hX (m + n))⟩⟩

private instance comparisonIsIso_triangulated : (comparisonIsIso α).IsTriangulated where
  exists_zero := by
    refine ⟨0, isZero_zero C, fun n ↦ ?_⟩
    have hH := (shiftFunctor C n ⋙ H).map_isZero (isZero_zero C)
    have hK := (shiftFunctor C n ⋙ K).map_isZero (isZero_zero C)
    rw [hH.eq_of_src (α.app _) (hH.iso hK).hom]
    infer_instance
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk'
    (fun T hT h₁ h₃ n ↦ by
      let T' := T⟦n⟧
      have h₁' : comparisonIsIso α T'.obj₁ := (comparisonIsIso α).le_shift n _ h₁
      have h₃' : comparisonIsIso α T'.obj₃ := (comparisonIsIso α).le_shift n _ h₃
      exact isIso_app_triangle_middle α T' (T.shift_distinguished hT n)
        (h₃' (-1)) (comparisonIsIso_app α h₁') (comparisonIsIso_app α h₃') (h₁' 1))

/-- A natural comparison between homological functors is an isomorphism on the triangulated
envelope of any object property on which it is an isomorphism in every shifted degree. -/
theorem isIso_app_of_triangEnvelope (P : ObjectProperty C)
    (hP : ∀ X, P X → ∀ n : ℤ, IsIso (α.app (X⟦n⟧)))
    [IsTriangulated C] {X : C} (hX : P.triangEnvelope X) : IsIso (α.app X) :=
  comparisonIsIso_app α (((P.triangEnvelope_le_iff (Q := comparisonIsIso α)).mpr hP) X hX)

end HomologicalComparison

section TriangulatedComparison

open CategoryTheory.Pretriangulated.Opposite

universe v u u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {D : Type u'} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

private def coyonedaComparison (G : C) :
    preadditiveCoyoneda.obj (Opposite.op G) ⟶
      F ⋙ preadditiveCoyoneda.obj (Opposite.op (F.obj G)) where
  app _ := AddCommGrpCat.ofHom F.mapAddHom
  naturality U V f := by
    ext g
    change F.map (g ≫ f) = F.map g ≫ F.map f
    exact F.map_comp g f

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] [HasZeroObject D] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [F.IsTriangulated] in
private theorem map_shift_bijective {X Y : C} (n : ℤ)
    (h : Function.Bijective (F.map : (X ⟶ Y) → _)) :
    Function.Bijective (F.map : ((X⟦n⟧) ⟶ Y⟦n⟧) → _) := by
  let eC : (X ⟶ Y) ≃ ((X⟦n⟧) ⟶ Y⟦n⟧) := (shiftEquiv C n).fullyFaithfulFunctor.homEquiv
  let eD : (F.obj X ⟶ F.obj Y) ≃ (F.obj (X⟦n⟧) ⟶ F.obj (Y⟦n⟧)) :=
    (shiftEquiv D n).fullyFaithfulFunctor.homEquiv.trans
      (((F.commShiftIso n).app X).symm.homCongr ((F.commShiftIso n).app Y).symm)
  have hcomm (f : X ⟶ Y) : F.map (eC f) = eD (F.map f) := by
    change F.map (f⟦n⟧') = (F.commShiftIso n).hom.app X ≫ (F.map f)⟦n⟧' ≫
      (F.commShiftIso n).inv.app Y
    rw [← Category.assoc, ← F.commShiftIso_hom_naturality f n]
    simp
  have heq : (F.map : ((X⟦n⟧) ⟶ Y⟦n⟧) → _) = eD ∘ F.map ∘ eC.symm := by
    funext f
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hcomm (eC.symm f)
  rw [heq]
  exact eD.bijective.comp (h.comp eC.symm.bijective)

private theorem singleton_generator_op (G : C)
    (hG : (ObjectProperty.singleton G).IsClassicalTriangulatedGenerator) :
    (ObjectProperty.singleton (Opposite.op G)).IsClassicalTriangulatedGenerator := by
  let P := ObjectProperty.singleton (Opposite.op G)
  let Q : ObjectProperty C := P.triangEnvelope.unop
  have : Q.IsStableUnderRetracts := ⟨fun r h ↦
    ObjectProperty.IsStableUnderRetracts.of_retract (P := P.triangEnvelope) r.op h⟩
  have : Q.IsTriangulated := inferInstanceAs P.triangEnvelope.unop.IsTriangulated
  have hle : (ObjectProperty.singleton G).triangEnvelope ≤ Q := by
    apply ((ObjectProperty.singleton G).triangEnvelope_le_iff (Q := Q)).mpr
    rw [ObjectProperty.singleton_le_iff]
    exact P.le_triangEnvelope _ (ObjectProperty.ofObj_apply _ ())
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff, eq_top_iff]
  intro X _
  apply hle (Opposite.unop X)
  rw [ObjectProperty.isClassicalTriangulatedGenerator_iff] at hG
  rw [hG]
  trivial

/-- An exact triangulated functor is fully faithful when it induces bijections on the
shifted endomorphism groups of a classical triangulated generator. -/
theorem fullyFaithful_of_splitGenerator (G : C)
    (hG : (ObjectProperty.singleton G).IsClassicalTriangulatedGenerator)
    (hGen : ∀ n : ℤ, Function.Bijective (F.map : (G ⟶ G⟦n⟧) → _)) :
    Nonempty F.FullyFaithful := by
  have hGenv : (ObjectProperty.singleton G).triangEnvelope = ⊤ := hG
  have hFromG (X : C) : IsIso ((coyonedaComparison F G).app X) := by
    apply isIso_app_of_triangEnvelope _ (ObjectProperty.singleton G)
    · intro Y hY n
      obtain ⟨⟨⟩, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hY
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (hGen n)
    · rw [hGenv]
      trivial
  have hFromShift (n : ℤ) (Y : C) : Function.Bijective (F.map : ((G⟦n⟧) ⟶ Y) → _) := by
    have h : Function.Bijective (F.map : (G ⟶ Y⟦-n⟧) → _) :=
      (ConcreteCategory.isIso_iff_bijective _).mp (hFromG (Y⟦-n⟧))
    have hs := map_shift_bijective F n h
    let e : (Y⟦-n⟧)⟦n⟧ ≅ Y :=
      ((shiftFunctorAdd' C (-n) n 0 (neg_add_cancel n)).app Y).symm ≪≫
        (shiftFunctorZero C ℤ).app Y
    have hi : IsIso ((coyonedaComparison F (G⟦n⟧)).app ((Y⟦-n⟧)⟦n⟧)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hs
    exact (ConcreteCategory.isIso_iff_bijective _).mp
      ((NatTrans.isIso_app_iff_of_iso (coyonedaComparison F (G⟦n⟧)) e).mp hi)
  have hOpp : (ObjectProperty.singleton (Opposite.op G)).triangEnvelope = ⊤ :=
    singleton_generator_op G hG
  apply (Functor.FullyFaithful.nonempty_iff_map_bijective F).mpr
  intro X Y
  let α := preadditiveYonedaMap F Y
  have hIso : IsIso (α.app (Opposite.op X)) := by
    apply isIso_app_of_triangEnvelope α (ObjectProperty.singleton (Opposite.op G))
    · intro Z hZ n
      obtain ⟨⟨⟩, rfl⟩ := (ObjectProperty.ofObj_iff _ _).mp hZ
      let e := (shiftFunctorOpIso C n (-n) (add_neg_cancel n)).app (Opposite.op G)
      apply (NatTrans.isIso_app_iff_of_iso α e).mpr
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (hFromShift (-n) Y)
    · rw [hOpp]
      trivial
  exact (ConcreteCategory.isIso_iff_bijective _).mp hIso

end TriangulatedComparison

end JainFirst
