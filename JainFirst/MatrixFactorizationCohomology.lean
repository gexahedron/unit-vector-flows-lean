module

public import JainFirst.MatrixFactorization
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Shift
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Linear
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Tactic.FinCases
import all JainFirst.MatrixFactorization
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import all TauCeti.Algebra.Homology.Curved.Duplex

/-!
# Hom cohomology in the matrix-factorization homotopy category

Even cocycles are closed maps of factorizations and odd boundaries are null-homotopic
maps. Swapping the components of the target identifies odd cohomology with even
cohomology into the shifted target. These comparisons apply to the original finite
matrix factorizations used in the nonorthogonality theorem.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti

namespace JainFirst.MatrixFactorization

universe u

variable {R : Type u} [CommRing R] {w : R}

local notation "I" => TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)
local notation "π" => MorphismIdeal.quotientFunctor I
local notation "S" => ComplexShape.up (ZMod 2)

set_option backward.isDefEq.respectTransparency false

private def forgetHomEquiv (X Y : TauCeti.MatrixFactorization R w) :
    (X ⟶ Y) ≃ₗ[R] (toModuleDuplex X ⟶ toModuleDuplex Y) where
  toFun := toModuleDuplexMap
  invFun f := ⟨
    { f₀ := ⟨f.f₀⟩
      f₁ := ⟨f.f₁⟩
      comm₀ := ObjectProperty.hom_ext _ f.comm₀
      comm₁ := ObjectProperty.hom_ext _ f.comm₁ }⟩
  left_inv f := by cases f; rfl
  right_inv f := by cases f; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev evenShort (X Y : TauCeti.MatrixFactorization R w) :=
  (periodicHom X Y).sc' (1 : ZMod 2) 0 1

private abbrev oddShort (X Y : TauCeti.MatrixFactorization R w) :=
  (periodicHom X Y).sc' (0 : ZMod 2) 1 0

private theorem prev_zero : (S).prev (0 : ZMod 2) = 1 :=
  (S).prev_eq' (show (S).Rel 1 0 by decide)

private theorem next_zero : (S).next (0 : ZMod 2) = 1 :=
  (S).next_eq' (show (S).Rel 0 1 by decide)

private theorem prev_one : (S).prev (1 : ZMod 2) = 0 :=
  (S).prev_eq' (show (S).Rel 0 1 by decide)

private theorem next_one : (S).next (1 : ZMod 2) = 0 :=
  (S).next_eq' (show (S).Rel 1 0 by decide)

private def evenCycles (X Y : TauCeti.MatrixFactorization R w) :
    (X ⟶ Y) ≃ₗ[R] LinearMap.ker (evenShort X Y).g.hom :=
  (forgetHomEquiv X Y).trans (CurvedDuplex.homEquivCycles (toModuleDuplex X) (toModuleDuplex Y))

private theorem evenCycles_val (X Y : TauCeti.MatrixFactorization R w) (f : X ⟶ Y) :
    (evenCycles X Y f).val = (f.hom.f₀.hom, f.hom.f₁.hom) := by
  change (CurvedDuplex.homEquivCycles _ _ (forgetHomEquiv X Y f)).val = _
  rw [CurvedDuplex.homEquivCycles_apply_val]
  rfl

private theorem map_nullHomotopic (X Y : TauCeti.MatrixFactorization R w) :
    ((I).homSubmodule R X Y).map (evenCycles X Y).toLinearMap =
      (evenShort X Y).moduleCatToCycles.range := by
  ext z
  obtain ⟨f, rfl⟩ := (evenCycles X Y).surjective z
  rw [Submodule.mem_map, LinearMap.mem_range]
  simp only [LinearEquiv.coe_coe, (evenCycles X Y).injective.eq_iff,
    exists_eq_right, MorphismIdeal.mem_homSubmodule,
    TauCeti.MatrixFactorization.mem_nullHomotopic_iff]
  constructor
  · rintro ⟨a, b, hab⟩
    refine ⟨(a.hom, b.hom), Subtype.ext ?_⟩
    change CurvedDuplex.oddDifferential (toModuleDuplex X) (toModuleDuplex Y)
      (a.hom, b.hom) = (evenCycles X Y f).val
    rw [CurvedDuplex.oddDifferential_eq_nullHomotopicMap_components, evenCycles_val]
    exact Prod.ext (congrArg (fun g ↦ g.f₀.hom) hab)
      (congrArg (fun g ↦ g.f₁.hom) hab)
  · rintro ⟨⟨a, b⟩, hab⟩
    refine ⟨⟨a⟩, ⟨b⟩, ?_⟩
    have hp := congrArg Subtype.val hab
    change CurvedDuplex.oddDifferential (toModuleDuplex X) (toModuleDuplex Y)
      (a, b) = (evenCycles X Y f).val at hp
    rw [CurvedDuplex.oddDifferential_eq_nullHomotopicMap_components, evenCycles_val] at hp
    ext : 1
    · exact ObjectProperty.hom_ext _ (congrArg Prod.fst hp)
    · exact ObjectProperty.hom_ext _ (congrArg Prod.snd hp)

/-- Even Hom cohomology is the morphism module of the matrix-factorization homotopy category. -/
def evenHomologyEquiv (X Y : TauCeti.MatrixFactorization R w) :
    (periodicHom X Y).homology 0 ≃ₗ[R] ((π).obj X ⟶ (π).obj Y) :=
  ((periodicHom X Y).homologyIsoSc' 1 0 1 prev_zero next_zero).toLinearEquiv ≪≫ₗ
    (evenShort X Y).moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
    (Submodule.Quotient.equiv _ _ (evenCycles X Y) (map_nullHomotopic X Y)).symm ≪≫ₗ
    (I).homLinearEquiv R X Y

private abbrev shiftFactorization (Y : TauCeti.MatrixFactorization R w) :=
  TauCeti.MatrixFactorization.parityShift.obj Y

variable [CharP R 2]

private theorem neg_eq_self_of_charTwo {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    -x = x := by
  rw [neg_eq_iff_add_eq_zero, ← two_smul R, CharTwo.two_eq_zero (R := R), zero_smul]

private def oddEvenShortIso (X Y : TauCeti.MatrixFactorization R w) :
    oddShort X Y ≅ evenShort X (shiftFactorization Y) := by
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  all_goals
    simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
  · change (toModuleDuplex X).oddDifferential (toModuleDuplex (shiftFactorization Y)) a =
      (toModuleDuplex X).evenDifferential (toModuleDuplex Y) a
    simp [toModuleDuplex, shiftFactorization, neg_eq_self_of_charTwo (R := R),
      sub_eq_add_neg, add_comm]
  · change (toModuleDuplex X).evenDifferential (toModuleDuplex (shiftFactorization Y)) a =
      (toModuleDuplex X).oddDifferential (toModuleDuplex Y) a
    simp [toModuleDuplex, shiftFactorization, neg_eq_self_of_charTwo (R := R),
      sub_eq_add_neg, add_comm]

/-- Odd Hom cohomology is even Hom cohomology into the parity shift of the target. -/
def oddHomologyEquiv (X Y : TauCeti.MatrixFactorization R w) :
    (periodicHom X Y).homology 1 ≃ₗ[R] ((π).obj X ⟶ ((π).obj Y)⟦(1 : ℤ)⟧) :=
  ((periodicHom X Y).homologyIsoSc' 0 1 0 prev_one next_one).toLinearEquiv ≪≫ₗ
    (ShortComplex.homologyMapIso (oddEvenShortIso X Y)).toLinearEquiv ≪≫ₗ
    ((periodicHom X (shiftFactorization Y)).homologyIsoSc' 1 0 1 prev_zero
      next_zero).symm.toLinearEquiv ≪≫ₗ
    evenHomologyEquiv X (shiftFactorization Y) ≪≫ₗ
    Linear.homCongr R (Iso.refl _)
      ((TauCeti.MatrixFactorization.HomotopyCategory.parityShiftCompQuotientFunctorIso R w).app Y)

omit [CharP R 2] in
/-- An object that is zero in the homotopy category has zero Hom cohomology out of it. -/
theorem isZero_evenHomology_of_isZero {X Y : TauCeti.MatrixFactorization R w}
    (hX : IsZero ((π).obj X)) :
    IsZero ((periodicHom X Y).homology 0) := by
  let : Subsingleton ((π).obj X ⟶ (π).obj Y) := ⟨hX.eq_of_src⟩
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ((evenHomologyEquiv X Y).injective.subsingleton)

/-- An object that is zero in the homotopy category has zero Hom cohomology in both parities. -/
theorem isZero_periodicHom_homology_of_isZero {X Y : TauCeti.MatrixFactorization R w}
    (hX : IsZero ((π).obj X)) (p : ZMod 2) :
    IsZero ((periodicHom X Y).homology p) := by
  fin_cases p
  · exact isZero_evenHomology_of_isZero hX
  · let : Subsingleton ((π).obj X ⟶ ((π).obj Y)⟦(1 : ℤ)⟧) := ⟨hX.eq_of_src⟩
    exact ModuleCat.isZero_iff_subsingleton.mpr ((oddHomologyEquiv X Y).injective.subsingleton)

end JainFirst.MatrixFactorization
