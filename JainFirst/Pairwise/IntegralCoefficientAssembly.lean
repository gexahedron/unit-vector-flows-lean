module

public import JainFirst.Pairwise.NativeCoefficientAssembly

/-! Relative characters with values in an arbitrary integral module give actual
background branes and one labelled evaluation. In particular coefficients can
first be assembled in an integer exponent lattice, before choosing a field. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti

namespace JainFirst.Pairwise.IntegralCoefficients

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The native relative Kronecker isomorphism with arbitrary integral coefficients. -/
def relativeKronecker (P : TopPair.{0}) (M : ModuleCat.{0} ℤ)
    (h : IsZero (P.singularHomology Zₘ 1)) :
    P.singularCohomology Zₘ ℤ M 2 ≃ₗ[ℤ] (P.singularHomology Zₘ 2 ⟶ M) := by
  let := h.projective
  apply LinearEquiv.ofBijective (P.singularKronecker ℤ 2)
  have hb := P.singularKronecker_bijective_succ_of_projective_homology Zₘ M 1
  rw [← NativeTorusWeights.moduleCat_intLinear_eq] at hb
  exact hb

/-- The native ambient Kronecker isomorphism with arbitrary integral coefficients. -/
def ambientKronecker (X : TopCat.{0}) (M : ModuleCat.{0} ℤ)
    (h : IsZero ((TopCat.toSSet.obj X).homology Zₘ 1)) :
    CohomologyTwo M X ≃ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj X ⟶ M) := by
  let : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).obj X) :=
    h.projective
  apply LinearEquiv.ofBijective (X.singularKronecker ℤ 2)
  have hb := X.singularKronecker_bijective_succ_of_projective_homology Zₘ M 1
  rw [← NativeTorusWeights.moduleCat_intLinear_eq] at hb
  exact hb

/-- Construct the actual relative class from a homology character. -/
def relativeBackground (P : TopPair.{0}) (M : ModuleCat.{0} ℤ)
    (h : IsZero (P.singularHomology Zₘ 1)) (c : P.singularHomology Zₘ 2 ⟶ M) :
    P.singularCohomology Zₘ ℤ M 2 := (relativeKronecker P M h).symm c

theorem relativeBackground_kronecker (P : TopPair.{0}) (M : ModuleCat.{0} ℤ)
    (h : IsZero (P.singularHomology Zₘ 1)) (c : P.singularHomology Zₘ 2 ⟶ M) :
    P.singularKronecker ℤ 2 (relativeBackground P M h c) = c :=
  (relativeKronecker P M h).apply_symm_apply c

/-- Construct the actual common ambient class from its degree character. -/
def ambientBackground (X : TopCat.{0}) (M : ModuleCat.{0} ℤ)
    (h : IsZero ((TopCat.toSSet.obj X).homology Zₘ 1))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj X ⟶ M) :
    CohomologyTwo M X := (ambientKronecker X M h).symm c

theorem ambientBackground_kronecker (X : TopCat.{0}) (M : ModuleCat.{0} ℤ)
    (h : IsZero ((TopCat.toSSet.obj X).homology Zₘ 1))
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj X ⟶ M) :
    X.singularKronecker ℤ 2 (ambientBackground X M h c) = c :=
  (ambientKronecker X M h).apply_symm_apply c

/-- Agreement on absolute classes proves the actual relative lift equation. -/
theorem relativeBackground_lifts (P : TopPair.{0}) (M : ModuleCat.{0} ℤ)
    (hP : IsZero (P.singularHomology Zₘ 1))
    (hX : IsZero ((TopCat.toSSet.obj P.fst).homology Zₘ 1))
    (c : P.singularHomology Zₘ 2 ⟶ M)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj P.fst ⟶ M)
    (ha : P.singularHomologyπ Zₘ 2 ≫ c = a) :
    P.singularCohomologyπ Zₘ ℤ M 2 (relativeBackground P M hP c) =
      ambientBackground P.fst M hX a := by
  apply (ambientKronecker P.fst M hX).injective
  change P.fst.singularKronecker ℤ 2 _ = P.fst.singularKronecker ℤ 2 _
  rw [TopPair.singularKronecker_singularCohomologyπ,
    relativeBackground_kronecker, ambientBackground_kronecker, ha]

/-- An actual brane obtained from the specified relative and absolute characters. -/
def brane (P : TopPair.{0}) (M : ModuleCat.{0} ℤ)
    (hP : IsZero (P.singularHomology Zₘ 1))
    (hX : IsZero ((TopCat.toSSet.obj P.fst).homology Zₘ 1))
    (c : P.singularHomology Zₘ 2 ⟶ M)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj P.fst ⟶ M)
    (ha : P.singularHomologyπ Zₘ 2 ≫ c = a) :
    BackgroundBrane P M (ambientBackground P.fst M hX a) :=
  ⟨relativeBackground P M hP c, relativeBackground_lifts P M hP hX c a ha⟩

/-- The constructed brane evaluates by the original relative character. -/
theorem brane_evaluate (P : TopPair.{0}) (M : ModuleCat.{0} ℤ)
    (hP : IsZero (P.singularHomology Zₘ 1))
    (hX : IsZero ((TopCat.toSSet.obj P.fst).homology Zₘ 1))
    (c : P.singularHomology Zₘ 2 ⟶ M)
    (a : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj P.fst ⟶ M)
    (ha : P.singularHomologyπ Zₘ 2 ≫ c = a) (z : ↥(P.singularHomology Zₘ 2)) :
    (brane P M hP hX c a ha).evaluate z = c z := by
  change (P.singularKronecker ℤ 2 (relativeBackground P M hP c)).hom z = _
  rw [relativeBackground_kronecker]

end JainFirst.Pairwise.IntegralCoefficients
