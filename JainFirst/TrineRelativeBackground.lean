module

public import JainFirst.BackgroundRestriction
public import JainFirst.TrineRelativeWeights
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The weighted background on the trine

The relative character determines a relative singular cohomology class by
the Kronecker equivalence with divisible coefficients. Its absolute class
is the sum of the three sphere backgrounds when the character takes the
specified values on the factor spheres.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ
local notation "unitsCoeff" K => ModuleCat.of ℤ (Additive Kˣ)
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) intCoeffs

variable {K : Type} [Field K] [IsAlgClosed K]

/-- The ambient trine background specified on the three sphere factors. -/
def trineSphereBackground (q : Fin 3 → Kˣ) : CohomologyTwo (unitsCoeff K) TrineProduct :=
  ∑ i, pullbackTwo _ (trineSphereProjection i) (sphereClassOfUnit K (q i))

/-- The linear morphism on integral homology associated to the relative character. -/
def trineRelativeCharacterMorphism (b : Fin 3 → Kˣ) :
    IntegralTrineRelativeSecondHomology ⟶ unitsCoeff K :=
  ModuleCat.ofHom
    { toFun := trineRelativeCharacter b
      map_add' := (trineRelativeCharacter b).map_add
      map_smul' n x := by
        have e : Int.cast n = n := Int.cast_id
        rw [RingHom.id_apply, ← e, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact map_zsmul (trineRelativeCharacter b) n x }

/-- The relative singular cohomology class realizing the trine character. -/
def trineRelativeBackground (b : Fin 3 → Kˣ) :
    trinePair.singularCohomology intCoeffs ℤ (unitsCoeff K) 2 := by
  let : Injective (unitsCoeff K) := injective_units_module K
  exact (ChainComplex.kroneckerEquiv ℤ (trinePair.singularChainComplex intCoeffs)
    (unitsCoeff K) 2).symm (trineRelativeCharacterMorphism b)

/-- Kronecker evaluation of the relative class is its multiplicative character. -/
theorem singularKronecker_trineRelativeBackground (b : Fin 3 → Kˣ) :
    trinePair.singularKronecker ℤ 2 (trineRelativeBackground b) =
      trineRelativeCharacterMorphism b := by
  let : Injective (unitsCoeff K) := injective_units_module K
  rw [TopPair.singularKronecker_def, ← ChainComplex.kroneckerEquiv_apply, trineRelativeBackground]
  exact LinearEquiv.apply_symm_apply _ _

/-- The relative cohomology lift assigns the prescribed units to the diagonal-oriented discs. -/
theorem trineRelativeBackground_eval_diagonalBasis (b : Fin 3 → Kˣ) (i : Fin 3) :
    (trinePair.singularKronecker ℤ 2 (trineRelativeBackground b)).hom
      (trineDiagonalBasis i) = Additive.ofMul (b i) := by
  rw [singularKronecker_trineRelativeBackground]
  exact trineRelativeCharacter_diagonalBasis b i

private theorem sphereClassOfUnit_kronecker (q : Kˣ) :
    (TopCat.of UnitSphere).singularKronecker ℤ 2 (sphereClassOfUnit K q) =
      sphereTwoHomologyIso.hom ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Additive Kˣ) (Additive.ofMul q)) := by
  rw [sphereTwoHomologyIso]
  exact singularKronecker_sphereClassOfUnit K q

private theorem trineSphereBackground_kronecker_on_factor (q : Fin 3 → Kˣ)
    (p : TrineProduct) (i : Fin 3) :
    ((TopCat.of TrineProduct).singularKronecker ℤ 2 (trineSphereBackground q)).hom
      (trineSphereFactorClass p i) = Additive.ofMul (q i) := by
  classical
  let x : (H₂).obj (TopCat.of TrineProduct) := trineSphereFactorClass p i
  change ((TopCat.of TrineProduct).singularKronecker ℤ 2 (trineSphereBackground q)).hom x = _
  rw [trineSphereBackground, map_sum]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  have h (j : Fin 3) : ((TopCat.of TrineProduct).singularKronecker ℤ 2
      (pullbackTwo _ (trineSphereProjection j) (sphereClassOfUnit K (q j)))).hom
      x =
    (LinearMap.toSpanSingleton ℤ (Additive Kˣ) (Additive.ofMul (q j)))
      (trineSecondHomologyCoordinates p (trineSphereFactorClass p i) j) := by
    rw [trineSecondHomologyCoordinates_apply, orientedSphereH2_apply]
    change ((TopCat.of TrineProduct).singularKronecker ℤ 2
      (TopCat.singularCohomologyMap (TopCat.ofHom (trineSphereProjection j)) 2
        (sphereClassOfUnit K (q j)))).hom x = _
    rw [TopCat.singularKronecker_naturality, sphereClassOfUnit_kronecker]
    rfl
  simp_rw [h, trineSecondHomologyCoordinates_factorClass]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- If the character has the given factor values, its relative class lifts the actual
sum of the sphere cohomology classes. -/
theorem trineRelativeBackground_lifts (b q : Fin 3 → Kˣ) (p : TrineProduct)
    (h : ∀ i, trineRelativeCharacter b
      ((trinePair.singularHomologyπ intCoeffs 2).hom (trineSphereFactorClass p i)) =
        Additive.ofMul (q i)) :
    trinePair.singularCohomologyπ intCoeffs ℤ (unitsCoeff K) 2 (trineRelativeBackground b) =
      trineSphereBackground q := by
  let : Injective (unitsCoeff K) := injective_units_module K
  apply ((TopCat.of TrineProduct).singularKroneckerEquiv (R := intCoeffs)
    (M := unitsCoeff K) ℤ 2).injective
  erw [TopCat.singularKroneckerEquiv_apply, TopCat.singularKroneckerEquiv_apply]
  change trinePair.fst.singularKronecker ℤ 2
      (trinePair.singularCohomologyπ intCoeffs ℤ (unitsCoeff K) 2 (trineRelativeBackground b)) = _
  rw [TopPair.singularKronecker_singularCohomologyπ, singularKronecker_trineRelativeBackground]
  apply ModuleCat.hom_ext
  apply (trineSecondHomologyBasis p).ext
  intro i
  rw [trineSecondHomologyBasis_apply]
  exact (h i).trans (trineSphereBackground_kronecker_on_factor q p i).symm

/-- The prescribed background has a relative lift whose diagonal weights sum to zero. -/
theorem exists_trineRelativeBackground (q : Fin 3 → Kˣ)
    (h : ∑ i, ((q i : K)⁻¹) = 0) :
    ∃ b : Fin 3 → Kˣ, (∑ i, (b i : K)) = 0 ∧
      trinePair.singularCohomologyπ intCoeffs ℤ (unitsCoeff K) 2 (trineRelativeBackground b) =
        trineSphereBackground q := by
  obtain ⟨b, hb, hq⟩ := exists_trineRelativeCharacter q h
  let p := roundTrineDisc 0
  exact ⟨b, hb, trineRelativeBackground_lifts b q p (hq p)⟩

/-- In characteristic two the relative lift of the ambient trine background is unique. -/
theorem injective_trineRelativeBackground_to_absolute [CharP K 2] :
    Function.Injective (trinePair.singularCohomologyπ intCoeffs ℤ (unitsCoeff K) 2) := by
  let E := trinePair.singularCohomology_exact_relative intCoeffs ℤ (unitsCoeff K) 1 2 (by decide)
  have h1 := subsingleton_singularCohomology_units_of_realProjectiveThree
    trineHomeomorphRealProjectiveThree K 1 (Or.inl rfl)
  have hz : Limits.IsZero (trinePair.snd.singularCohomology intCoeffs ℤ (unitsCoeff K) 1) :=
    ModuleCat.isZero_iff_subsingleton.mpr h1
  have hm : Mono (trinePair.singularCohomologyπ intCoeffs ℤ (unitsCoeff K) 2) :=
    E.mono_g (hz.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective _).mp hm

end JainFirst
