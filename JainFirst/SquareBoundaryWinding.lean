module

public import JainFirst.SquareRelativeClass
public import JainFirst.RelativeBoundaryCircleWinding
import all JainFirst.DiscBoundaryWinding
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore

/-!
# Relative winding of two actual squares

The connecting class of each square is its literal signed boundary. Equal
vertical traces cancel, leaving the four horizontal paths and their relative
circle-valued quotient. No gluing construction for an annulus is needed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex TauCeti
open JainFirst.Floer
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
set_option quotPrecheck false in
local notation "H₁" => (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ
local notation "Q" => squareBoundaryPair
local notation "CircleCat" => TopCat.of Circle

/-- Restriction of a boundary circle map to a horizontal side. -/
def squareHorizontalCircle (f : C((Q).snd, Circle)) (t : I) (ht : t = 0 ∨ t = 1) :
    C(I, Circle) := f.comp (squareBoundaryHorizontal t ht)

theorem map_squareFullBoundaryChain_difference (f g : C((Q).snd, Circle))
    (hl : ∀ t, f (squareBoundaryVertical 0 (Or.inl rfl) t) =
      g (squareBoundaryVertical 0 (Or.inl rfl) t))
    (hr : ∀ t, f (squareBoundaryVertical 1 (Or.inr rfl) t) =
      g (squareBoundaryVertical 1 (Or.inr rfl) t)) :
    (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Zₘ).f 1
        squareFullBoundaryChain -
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) Zₘ).f 1
        squareFullBoundaryChain =
      relativeBoundaryCircleChain
        (squareHorizontalCircle f 0 (Or.inl rfl))
        (squareHorizontalCircle f 1 (Or.inr rfl))
        (squareHorizontalCircle g 0 (Or.inl rfl))
        (squareHorizontalCircle g 1 (Or.inr rfl)) := by
  have h₀ : f.comp (squareBoundaryVertical 0 (Or.inl rfl)) =
      g.comp (squareBoundaryVertical 0 (Or.inl rfl)) := ContinuousMap.ext hl
  have h₁ : f.comp (squareBoundaryVertical 1 (Or.inr rfl)) =
      g.comp (squareBoundaryVertical 1 (Or.inr rfl)) := ContinuousMap.ext hr
  simp only [squareFullBoundaryChain, map_add, map_sub,
    chainComplexMap_squareSimplexChain, TopCat.hom_ofHom, ← ContinuousMap.comp_assoc]
  change _ = squareSimplexChain _ - squareSimplexChain _ - squareSimplexChain _ +
    squareSimplexChain _
  rw [h₀, h₁]
  dsimp only [squareHorizontalCircle]
  abel

/-- The two actual full-boundary classes differ by the literal four-path
class after their common vertical sides cancel. -/
theorem map_orientedSquareBoundaryClass_difference (f g : C((Q).snd, Circle))
    (hl : ∀ t, f (squareBoundaryVertical 0 (Or.inl rfl) t) =
      g (squareBoundaryVertical 0 (Or.inl rfl) t))
    (hr : ∀ t, f (squareBoundaryVertical 1 (Or.inr rfl) t) =
      g (squareBoundaryVertical 1 (Or.inr rfl) t)) :
    (H₁).map (TopCat.ofHom f) orientedSquareBoundaryClass -
      (H₁).map (TopCat.ofHom g) orientedSquareBoundaryClass =
      relativeBoundaryCircleClass
        (squareHorizontalCircle f 0 (Or.inl rfl))
        (squareHorizontalCircle f 1 (Or.inr rfl))
        (squareHorizontalCircle g 0 (Or.inl rfl))
        (squareHorizontalCircle g 1 (Or.inr rfl))
        ⟨hl 0, hl 1⟩ ⟨hr 0, hr 1⟩ := by
  change homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) Zₘ) 1
      ((Cₛ (Q).snd).homologyπ 1 orientedSquareBoundaryCycle) -
    homologyMap (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom g)) Zₘ) 1
      ((Cₛ (Q).snd).homologyπ 1 orientedSquareBoundaryCycle) = _
  rw [moduleCat_homologyMap_homologyπ, moduleCat_homologyMap_homologyπ,
    ← map_sub, relativeBoundaryCircleClass]
  apply congrArg ((Cₛ CircleCat).homologyπ 1)
  apply (Cₛ CircleCat).moduleCat_iCycles_injective
  rw [map_sub, moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply,
    orientedSquareBoundaryCycle_chain]
  erw [iCycles_moduleCatCyclesMk]
  exact map_squareFullBoundaryChain_difference f g hl hr

/-- The normalized boundary phase of an actual relative complex square. -/
def scalarSquareBoundaryPhase (f : Q ⟶ complexPuncturedPair) : C((Q).snd, Circle) :=
  puncturedComplexDirection.comp (TopPair.Hom.snd f).hom

theorem scalarSquareBoundaryPhase_eq_of_fst_eq (f g : Q ⟶ complexPuncturedPair)
    (q r : (Q).snd) (h : TopPair.Hom.fst f ((Q).map q) = TopPair.Hom.fst g ((Q).map r)) :
    scalarSquareBoundaryPhase f q = scalarSquareBoundaryPhase g r := by
  apply congrArg puncturedComplexDirection
  apply Subtype.ext
  exact (TopPair.Hom.w_apply f q).trans (h.trans (TopPair.Hom.w_apply g r).symm)

/-- Naturality and the literal connecting-chain formula compute the relative
winding of an actual complex square on its full boundary. -/
theorem complexRelativeWinding_square (f : Q ⟶ complexPuncturedPair) :
    complexRelativeWinding (TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass) =
      circleHomologyWinding
        ((H₁).map (TopCat.ofHom (scalarSquareBoundaryPhase f)) orientedSquareBoundaryClass) := by
  let d : (Q).singularHomology Zₘ 2 ⟶ (H₁).obj (Q).snd := (Q).singularHomologyδ Zₘ 2 1
  let g := TopCat.ofHom puncturedComplexDirection
  have h : TopPair.singularHomologyMap f Zₘ 2 ≫ complexRelativeWinding =
      d ≫ (H₁).map (TopPair.Hom.snd f) ≫ (H₁).map g ≫ circleHomologyWinding := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ (H₁).map g ≫ circleHomologyWinding)
      (TopPair.singularHomologyδ_naturality Zₘ f 2 1 rfl).symm).trans
        (Category.assoc _ _ _)
  have hp : (H₁).map (TopCat.ofHom (scalarSquareBoundaryPhase f)) =
      (H₁).map (TopPair.Hom.snd f) ≫ (H₁).map g := by
    change (H₁).map (TopPair.Hom.snd f ≫ g) = _
    exact CategoryTheory.Functor.map_comp _ _ _
  have he := ConcreteCategory.congr_hom h orientedSquareRelativeClass
  change complexRelativeWinding
      (TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass) =
    circleHomologyWinding ((H₁).map g ((H₁).map (TopPair.Hom.snd f)
      (d orientedSquareRelativeClass))) at he
  refine he.trans ?_
  have hd : d orientedSquareRelativeClass = orientedSquareBoundaryClass :=
    connecting_orientedSquareRelativeClass
  rw [hd]
  exact congrArg circleHomologyWinding
    (ConcreteCategory.congr_hom hp orientedSquareBoundaryClass).symm

/-- The actual quotient of the four horizontal phases of two complex
squares with identical vertical traces. -/
def scalarSquareRelativeLoop (f g : Q ⟶ complexPuncturedPair)
    (hl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t))
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t)) : Path (1 : Circle) 1 :=
  relativeBoundaryCircleLoop
        (squareHorizontalCircle (scalarSquareBoundaryPhase f) 0 (Or.inl rfl))
        (squareHorizontalCircle (scalarSquareBoundaryPhase f) 1 (Or.inr rfl))
        (squareHorizontalCircle (scalarSquareBoundaryPhase g) 0 (Or.inl rfl))
        (squareHorizontalCircle (scalarSquareBoundaryPhase g) 1 (Or.inr rfl))
        ⟨scalarSquareBoundaryPhase_eq_of_fst_eq f g _ _ (hl 0),
          scalarSquareBoundaryPhase_eq_of_fst_eq f g _ _ (hl 1)⟩
        ⟨scalarSquareBoundaryPhase_eq_of_fst_eq f g _ _ (hr 0),
          scalarSquareBoundaryPhase_eq_of_fst_eq f g _ _ (hr 1)⟩

/-- The integer winding of two actual relative square classes is the degree
of their actual four horizontal phases when their vertical traces agree. -/
theorem complexRelativeWinding_square_difference (f g : Q ⟶ complexPuncturedPair)
    (hl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t))
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t)) :
    complexRelativeWinding (TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass) -
      complexRelativeWinding (TopPair.singularHomologyMap g Zₘ 2 orientedSquareRelativeClass) =
      Circle.degree (scalarSquareRelativeLoop f g hl hr) := by
  rw [complexRelativeWinding_square, complexRelativeWinding_square, ← map_sub,
    map_orientedSquareBoundaryClass_difference (scalarSquareBoundaryPhase f)
      (scalarSquareBoundaryPhase g)
      (fun t ↦ scalarSquareBoundaryPhase_eq_of_fst_eq f g _ _ (hl t))
      (fun t ↦ scalarSquareBoundaryPhase_eq_of_fst_eq f g _ _ (hr t))]
  exact circleHomologyWinding_relativeBoundaryCircleClass _ _ _ _ _ _

end JainFirst
