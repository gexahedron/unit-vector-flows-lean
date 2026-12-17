module

public import JainFirst.MatrixFactorization
public import JainFirst.ParityDGCategory
public import JainFirst.ParityAInfinityFunctor
public import JainFirst.FloerTensor
public import TauCeti.Algebra.Homology.Curved.Composition
import all JainFirst.ParityDGCategory
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Tactic.FinCases

/-!
# The parity DG category of matrix factorizations

The Hom module is the product of its even and odd cochains. The two differential
components and the four composition components are those of Tau Ceti's curved duplexes.
The objects can be any family of duplexes of a common potential, including the finite
matrix factorizations and, at potential zero, two-periodic complexes.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TauCeti
open scoped DirectSum

namespace JainFirst

universe u v w k o

section ProductGrading

variable (R : Type w) [CommRing R]
  (E H : Type v) [AddCommGroup E] [Module R E] [AddCommGroup H] [Module R H]

private theorem parity_cases (p : ZMod 2) : p = 0 ∨ p = 1 := by
  fin_cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

private def pairPiece (p : ZMod 2) : Submodule R (E × H) :=
  if p = 0 then (LinearMap.inl R E H).range else (LinearMap.inr R E H).range

private def pairGrading : InternalGrading R (E × H) (ZMod 2) where
  piece := pairPiece R E H
  isInternal := by
    apply (DirectSum.isInternal_submodule_iff_isCompl _ (by decide : (0 : ZMod 2) ≠ 1) _).2
    · simpa [pairPiece] using (LinearMap.isCompl_range_inl_inr (R := R) (M := E) (M₂ := H))
    · ext p
      rcases parity_cases p with rfl | rfl <;> simp

@[simp] private theorem pairGrading_zero (f : E × H) :
    f ∈ (pairGrading R E H).piece 0 ↔ f.2 = 0 := by
  change f ∈ pairPiece R E H 0 ↔ _
  rw [pairPiece, ite_eq_left rfl]
  constructor
  · rintro ⟨e, rfl⟩
    rfl
  · intro hf
    exact ⟨f.1, Prod.ext rfl hf.symm⟩

@[simp] private theorem pairGrading_one (f : E × H) :
    f ∈ (pairGrading R E H).piece 1 ↔ f.1 = 0 := by
  change f ∈ pairPiece R E H 1 ↔ _
  rw [pairPiece, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro hf
    exact ⟨f.2, Prod.ext hf.symm rfl⟩

end ProductGrading

namespace CurvedDuplexDG

open CurvedDuplex LinearMap

variable {R : Type w} [CommRing R] {w₀ : R} {O : Type u}
  (U : O → CurvedDuplex (ModuleCat.{v} R) w₀)

/-- The total cochain module for the Hom complex of two curved duplexes. -/
abbrev Cochains (X Y : O) := EvenCochain (U X) (U Y) × OddCochain (U X) (U Y)

/-- The quiver of parity-graded cochains for the given family of duplexes. -/
def quiver : ParityLinearQuiver R O :=
  ParityLinearQuiver.ofHom (fun X Y ↦ ModuleCat.of R (Cochains U X Y))
    (fun _ _ ↦ pairGrading R _ _)

/-- The differential swaps the parity components using the internal Hom differential. -/
def differential (X Y : O) : Cochains U X Y →ₗ[R] Cochains U X Y :=
  ((U X).oddDifferential (U Y) ∘ₗ snd R _ _).prod
    ((U X).evenDifferential (U Y) ∘ₗ fst R _ _)

/-- Composition of arbitrary cochains is the bilinear sum of the four parity components. -/
def composition (X Y Z : O) : Cochains U X Y →ₗ[R] Cochains U Y Z →ₗ[R] Cochains U X Z :=
  (compEvenEven.compl₁₂ (fst R _ _) (fst R _ _)).compr₂ (inl R _ _) +
  (compEvenOdd.compl₁₂ (fst R _ _) (snd R _ _)).compr₂ (inr R _ _) +
  (compOddEven.compl₁₂ (snd R _ _) (fst R _ _)).compr₂ (inr R _ _) +
  (compOddOdd.compl₁₂ (snd R _ _) (snd R _ _)).compr₂ (inl R _ _)

private theorem differential_apply (X Y : O) (f : Cochains U X Y) :
    differential U X Y f = ((U X).oddDifferential (U Y) f.2,
      (U X).evenDifferential (U Y) f.1) := rfl

private theorem composition_apply (X Y Z : O) (f : Cochains U X Y) (g : Cochains U Y Z) :
    composition U X Y Z f g = (compEvenEven f.1 g.1 + compOddOdd f.2 g.2,
      compEvenOdd f.1 g.2 + compOddEven f.2 g.1) := by
  simp [composition]

private theorem odd_even_zero (X Y : O) (f : EvenCochain (U X) (U Y)) :
    (U X).oddDifferential (U Y) ((U X).evenDifferential (U Y) f) = 0 :=
  LinearMap.congr_fun (oddDifferential_comp_evenDifferential (U X) (U Y)) f

private theorem even_odd_zero (X Y : O) (f : OddCochain (U X) (U Y)) :
    (U X).evenDifferential (U Y) ((U X).oddDifferential (U Y) f) = 0 :=
  LinearMap.congr_fun (evenDifferential_comp_oddDifferential (U X) (U Y)) f

variable [CharP R 2]

private theorem sub_eq_add_of_charTwo {M : Type*} [AddCommGroup M] [Module R M] (a b : M) :
    a - b = a + b := by
  have h : -b = b := by
    rw [neg_eq_iff_add_eq_zero, ← two_smul R, CharTwo.two_eq_zero (R := R), zero_smul]
  rw [sub_eq_add_neg, h]

/-- The DG category of a family of curved duplexes of fixed potential in characteristic two. -/
def category : ParityDGCategory (quiver U) where
  d := differential U
  d_grade X Y {p f} hf := by
    change f ∈ (pairGrading R _ _).piece p at hf
    change differential U X Y f ∈ (pairGrading R _ _).piece (p + 1)
    rcases parity_cases p with rfl | rfl
    · simpa [differential_apply] using
        congrArg (U X |>.oddDifferential (U Y)) ((pairGrading_zero _ _ _ f).mp hf)
    · have he : (1 + 1 : ZMod 2) = 0 := by decide
      rw [he, pairGrading_zero, differential_apply]
      rw [(pairGrading_one _ _ _ f).mp hf, map_zero]
  d_sq X Y f := by
    change differential U X Y (differential U X Y f) = (0, 0)
    simp only [differential_apply, odd_even_zero, even_odd_zero]
  comp := composition U
  comp_grade X Y Z {p q f g} hf hg := by
    change f ∈ (pairGrading R _ _).piece p at hf
    change g ∈ (pairGrading R _ _).piece q at hg
    change composition U X Y Z f g ∈ (pairGrading R _ _).piece (p + q)
    rcases parity_cases p with rfl | rfl <;> rcases parity_cases q with rfl | rfl
    · have hf' := (pairGrading_zero R _ _ f).mp hf
      have hg' := (pairGrading_zero R _ _ g).mp hg
      simp [composition_apply, hf', hg']
    · have hf' := (pairGrading_zero R _ _ f).mp hf
      have hg' := (pairGrading_one R _ _ g).mp hg
      simp [composition_apply, hf', hg']
    · have hf' := (pairGrading_one R _ _ f).mp hf
      have hg' := (pairGrading_zero R _ _ g).mp hg
      simp [composition_apply, hf', hg']
    · have hf' := (pairGrading_one R _ _ f).mp hf
      have hg' := (pairGrading_one R _ _ g).mp hg
      simp [composition_apply, hf', hg', show (1 + 1 : ZMod 2) = 0 by decide]
  leibniz X Y Z f g := by
    change differential U X Z (composition U X Y Z f g) =
      composition U X Y Z (differential U X Y f) g +
        composition U X Y Z f (differential U Y Z g)
    apply Prod.ext
    · simp only [composition_apply, differential_apply, Prod.fst_add, map_add,
        oddDifferential_compEvenOdd, oddDifferential_compOddEven, sub_eq_add_of_charTwo (R := R)]
      abel
    · simp only [composition_apply, differential_apply, Prod.snd_add, map_add,
        evenDifferential_compEvenEven, evenDifferential_compOddOdd, sub_eq_add_of_charTwo (R := R)]
      abel
  assoc W X Y Z f g h := by
    change composition U W Y Z (composition U W X Y f g) h =
      composition U W X Z f (composition U X Y Z g h)
    simp only [composition_apply, Prod.mk.injEq, map_add, LinearMap.add_apply,
      compEvenEven_compEvenEven, compEvenEven_compEvenOdd, compEvenOdd_compOddEven,
      compEvenOdd_compOddOdd, compOddEven_compOddEven, compOddEven_compOddOdd,
      compOddOdd_compEvenEven, compOddOdd_compEvenOdd]
    exact ⟨by abel, by abel⟩
  id X := (idEven (U X), 0)
  id_grade X := (pairGrading_zero _ _ _ _).mpr rfl
  d_id X := by
    apply Prod.ext
    · exact map_zero ((U X).oddDifferential (U X))
    · change (U X).evenDifferential (U X) (idEven (U X)) = 0
      simp
  id_comp X Y f := by
    change composition U X X Y (idEven (U X), 0) f = f
    simp [composition_apply]
  comp_id X Y f := by
    change composition U X Y Y f (idEven (U Y), 0) = f
    simp [composition_apply]

private def evenPieceEquiv (X Y : O) :
    ((quiver U).grading X Y).piece (0 : ZMod 2) ≃ₗ[R] EvenCochain (U X) (U Y) where
  toFun f := f.val.1
  invFun f := ⟨(f, 0), (pairGrading_zero _ _ _ _).mpr rfl⟩
  left_inv f := Subtype.ext (Prod.ext rfl ((pairGrading_zero _ _ _ _).mp f.property).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def oddPieceEquiv (X Y : O) :
    ((quiver U).grading X Y).piece (1 : ZMod 2) ≃ₗ[R] OddCochain (U X) (U Y) where
  toFun f := f.val.2
  invFun f := ⟨(0, f), (pairGrading_one _ _ _ _).mpr rfl⟩
  left_inv f := Subtype.ext (Prod.ext ((pairGrading_one _ _ _ _).mp f.property).symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev periodicComplex (X Y : O) :=
  (CurvedDuplex.toPeriodicComplex (ModuleCat.{v} R) R).obj ((U X).homComplex (U Y))

private def comparisonComponent (X Y : O) : ∀ p : ZMod 2,
    ((category U).toAInfinity.homComplex X Y).X p ≅ (periodicComplex U X Y).X p
  | 0 => (evenPieceEquiv U X Y).toModuleIso
  | 1 => (oddPieceEquiv U X Y).toModuleIso

/-- The local DG Hom complex is the two-periodic curved-duplex internal Hom. -/
def homComplexIso (X Y : O) :
    (category U).toAInfinity.homComplex X Y ≅
      (CurvedDuplex.toPeriodicComplex (ModuleCat.{v} R) R).obj ((U X).homComplex (U Y)) := by
  refine HomologicalComplex.Hom.isoOfComponents (comparisonComponent U X Y) ?_
  intro p q hpq
  change p + 1 = q at hpq
  subst q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rcases parity_cases p with rfl | rfl
  · intro a
    have h := (category U).toAInfinity.homComplex_d_apply X Y 0 a
    rw [ParityDGCategory.toAInfinity_differential] at h
    exact (congrArg Prod.snd h).symm
  · intro a
    have h := (category U).toAInfinity.homComplex_d_apply X Y 1 a
    rw [ParityDGCategory.toAInfinity_differential] at h
    exact (congrArg Prod.fst h).symm

end CurvedDuplexDG

namespace ParityDGCategory

variable {R : Type w} [CommRing R] [CharP R 2] {K : Type k} [CommRing K] [CharP K 2]
  [Algebra K R] {O : Type u} (Q : ParityLinearQuiver.{u, v, w} R O) (D : ParityDGCategory Q)

/-- The Hom complex of the coefficient-restricted DG category is termwise restriction of
the original Hom complex. -/
def restrictScalarsHomComplexIso (X Y : O) :
    (ParityDGCategory.restrictScalars (K := K) Q D).toAInfinity.homComplex X Y ≅
      ((ModuleCat.restrictScalars (algebraMap K R)).mapHomologicalComplex
        (ComplexShape.up (ZMod 2))).obj (D.toAInfinity.homComplex X Y) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) ?_
  intro p q h
  change p + 1 = q at h
  subst q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  have hK := (ParityDGCategory.restrictScalars (K := K) Q D).toAInfinity.homComplex_d_apply
    X Y p a
  have hR := D.toAInfinity.homComplex_d_apply X Y p a
  rw [ParityDGCategory.toAInfinity_differential] at hK hR
  exact hR.trans hK.symm

end ParityDGCategory

namespace MatrixFactorization

variable {R : Type u} [CommRing R] [CharP R 2] (w : R)

/-- The parity-graded quiver of cochains between finite projective matrix factorizations. -/
abbrev dgQuiver := CurvedDuplexDG.quiver (toModuleDuplex (R := R) (w := w))

/-- The DG category of finite projective matrix factorizations of a fixed potential. -/
def dgCategory : ParityDGCategory (dgQuiver w) :=
  CurvedDuplexDG.category _

/-- In either parity, the cohomology of the DG model agrees with the checked matrix
factorization Hom cohomology. -/
def dgCohomologyEquiv (X Y : TauCeti.MatrixFactorization R w) (p : ZMod 2) :
    ((dgCategory w).toAInfinity.cohomologyGrading X Y).piece p ≃ₗ[R]
      (periodicHom X Y).homology p := by
  let e := HomologicalComplex.homologyMapIso (CurvedDuplexDG.homComplexIso toModuleDuplex X Y) p
  exact ((dgCategory w).toAInfinity.homComplexHomologyEquiv X Y p).symm.trans e.toLinearEquiv

variable (K : Type k) [CommRing K] [CharP K 2] [Algebra K R]

/-- The matrix-factorization DG category viewed over the coefficient ring underlying the
localized Floer category. -/
def dgCategoryOver : ParityDGCategory ((dgQuiver w).restrictScalars (K := K)) :=
  ParityDGCategory.restrictScalars _ (dgCategory w)

/-- The Hom cohomology of the restricted DG model is the periodic matrix-factorization
Hom cohomology with scalars restricted. -/
def dgCohomologyEquivOver (X Y : TauCeti.MatrixFactorization R w) (p : ZMod 2) :
    ((dgCategoryOver (K := K) (w := w)).toAInfinity.cohomologyGrading X Y).piece p ≃ₗ[K]
      (ModuleCat.restrictScalars (algebraMap K R)).obj ((periodicHom X Y).homology p) := by
  let F := ModuleCat.restrictScalars (algebraMap K R)
  let eR : (dgCategory w).toAInfinity.homComplex X Y ≅ periodicHom X Y :=
    CurvedDuplexDG.homComplexIso toModuleDuplex X Y
  let e := ParityDGCategory.restrictScalarsHomComplexIso (K := K) _ (dgCategory w) X Y ≪≫
    (F.mapHomologicalComplex _).mapIso eR
  let f := HomologicalComplex.homologyMapIso e p ≪≫ ((periodicHom X Y).sc p).mapHomologyIso F
  exact ((dgCategoryOver (K := K) (w := w)).toAInfinity.homComplexHomologyEquiv X Y p).symm.trans
    f.toLinearEquiv

end MatrixFactorization

namespace AInfinityCategory.ParityFunctor

variable {K : Type k} [CommRing K] [CharP K 2] {R : Type u} [CommRing R] [CharP R 2]
  [Algebra K R] {w₀ : R} {O : Type o} {Q : ParityLinearQuiver.{o, v, k} K O}
  {C : AInfinityCategory Q}
  (F : C.ParityFunctor (MatrixFactorization.dgCategoryOver (K := K) (w := w₀)).toAInfinity)

/-- The unary component of an A∞ functor to matrix factorizations induces the comparison
to periodic matrix-factorization cohomology in each parity. -/
def matrixFactorizationCohomologyMap (X Y : O) (p : ZMod 2) :
    (C.cohomologyGrading X Y).piece p →ₗ[K]
      (ModuleCat.restrictScalars (algebraMap K R)).obj
        ((MatrixFactorization.periodicHom (F.obj X) (F.obj Y)).homology p) :=
  (MatrixFactorization.dgCohomologyEquivOver (K := K) (w := w₀)
    (F.obj X) (F.obj Y) p).toLinearMap ∘ₗ F.cohomologyMapAt X Y p

/-- A total cohomology isomorphism gives bijective matrix-factorization comparisons
in both parities. -/
theorem matrixFactorizationCohomologyMap_bijective (X Y : O)
    (h : Function.Bijective (F.cohomologyMap X Y)) (p : ZMod 2) :
    Function.Bijective (F.matrixFactorizationCohomologyMap X Y p) :=
  (MatrixFactorization.dgCohomologyEquivOver (K := K) (w := w₀)
    (F.obj X) (F.obj Y) p).bijective.comp (F.cohomologyMapAt_bijective X Y h p)

end AInfinityCategory.ParityFunctor

end JainFirst
