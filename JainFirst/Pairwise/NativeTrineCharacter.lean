module

public import JainFirst.TrineProjectiveHomology
public import JainFirst.TrinePair
public import JainFirst.TrineSphereDegrees
public import JainFirst.Pairwise.CanonicalDoubleWeights
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

/-! The canonical character on the actual native relative trine homology.
All geometric homology inputs are proved in the imported native modules.
No relative basis, ambient Kunneth decomposition, or character-existence
hypothesis is used by this constructor. -/

noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Pairwise.CanonicalDoubleWeights
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTrineWeights

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The actual native absolute-relative-boundary complex. -/
abbrev trineHomologyComplex : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk _ _ (trinePair.singularHomologyπ_comp_singularHomologyδ Zₘ 2 1 (by decide))

/-- The native integral boundary group is Z/2. -/
def trineBoundaryCoordinates : trineHomologyComplex.X₃ ≃+ ZMod 2 :=
  (singularHomologyOneIntOfRealProjectiveThree
    trineTopologicalHomeomorphRealProjectiveThree).toAddEquiv

/-- The actual inclusion on H₂ is injective because the native trine has H₂=0. -/
theorem nativeTrineInclusion_injective :
    Function.Injective (trinePair.singularHomologyπ Zₘ 2).hom := by
  have hz := isZero_singularHomologyTwoInt_of_realProjectiveThree
    trineTopologicalHomeomorphRealProjectiveThree
  exact (ModuleCat.mono_iff_injective _).1
    ((trinePair.singularHomology_exact_space Zₘ 2).mono_g (hz.eq_of_src _ _))

/-- Exactness and the actual Z/2 boundary group give a doubled lift.
No vanishing theorem for ambient H₁ is needed. -/
theorem nativeTrineDouble_exists (B : IntegralTrineRelativeSecondHomology) :
    ∃ s : IntegralSecondHomology TrineProduct,
      (trinePair.singularHomologyπ Zₘ 2).hom s = (2 : ℕ) • B := by
  apply double_lift_exists_of_exact trineHomologyComplex.f.hom.toAddMonoidHom
    trineHomologyComplex.g.hom.toAddMonoidHom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact trineHomologyComplex).mp
      (trinePair.singularHomology_exact_relative Zₘ 2 1 (by decide)))
  intro q
  apply trineBoundaryCoordinates.injective
  rw [map_nsmul, map_zero]
  exact CharTwo.two_nsmul (trineBoundaryCoordinates q)

/-- The unique absolute class whose relative image is twice the given native class. -/
def nativeTrineDoubleLift : IntegralTrineRelativeSecondHomology →+
    IntegralSecondHomology TrineProduct :=
  doubleLift (trinePair.singularHomologyπ Zₘ 2).hom.toAddMonoidHom
    nativeTrineInclusion_injective nativeTrineDouble_exists

theorem nativeTrineDoubleLift_spec (B : IntegralTrineRelativeSecondHomology) :
    (trinePair.singularHomologyπ Zₘ 2).hom (nativeTrineDoubleLift B) = (2 : ℕ) • B :=
  doubleLift_spec (trinePair.singularHomologyπ Zₘ 2).hom.toAddMonoidHom
    nativeTrineInclusion_injective nativeTrineDouble_exists B

theorem nativeTrineDoubleLift_sphere (s : IntegralSecondHomology TrineProduct) :
    nativeTrineDoubleLift ((trinePair.singularHomologyπ Zₘ 2).hom s) = (2 : ℕ) • s :=
  doubleLift_image (trinePair.singularHomologyπ Zₘ 2).hom.toAddMonoidHom
    nativeTrineInclusion_injective nativeTrineDouble_exists s

/-- The three degrees of the actual doubled class, read by factor projections. -/
def nativeTrineDoubleDegrees : IntegralTrineRelativeSecondHomology →+ (Fin 3 → ℤ) :=
  trineProjectionDegrees.toAddMonoidHom.comp nativeTrineDoubleLift

theorem nativeTrineDoubleDegrees_apply (B : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    nativeTrineDoubleDegrees B i = trineProjectionDegrees (nativeTrineDoubleLift B) i := rfl

theorem nativeTrineDoubleDegrees_sphere (s : IntegralSecondHomology TrineProduct) :
    nativeTrineDoubleDegrees ((trinePair.singularHomologyπ Zₘ 2).hom s) =
      (2 : ℕ) • trineProjectionDegrees s := by
  change trineProjectionDegrees (nativeTrineDoubleLift
    ((trinePair.singularHomologyπ Zₘ 2).hom s)) = (2 : ℕ) • trineProjectionDegrees s
  rw [nativeTrineDoubleLift_sphere, map_nsmul]

variable {K : Type*} [Field K]

/-- The character of the actual native relative homology, defined over K itself. -/
def nativeTrineCharacter (lambda : Fin 3 → Kˣ) :
    IntegralTrineRelativeSecondHomology →+ Additive Kˣ :=
  (sphereRootCharacter lambda).comp nativeTrineDoubleDegrees

theorem nativeTrineCharacter_apply (lambda : Fin 3 → Kˣ)
    (B : IntegralTrineRelativeSecondHomology) :
    (nativeTrineCharacter lambda B).toMul =
      ∏ i, lambda i ^ nativeTrineDoubleDegrees B i := rfl

/-- The character has the prescribed degree character on every absolute sphere class. -/
theorem nativeTrineCharacter_sphere (lambda : Fin 3 → Kˣ)
    (s : IntegralSecondHomology TrineProduct) :
    nativeTrineCharacter lambda ((trinePair.singularHomologyπ Zₘ 2).hom s) =
      sphereRootCharacter (fun i => lambda i ^ 2) (trineProjectionDegrees s) := by
  simp only [nativeTrineCharacter, AddMonoidHom.comp_apply, nativeTrineDoubleDegrees_sphere,
    map_nsmul]
  exact (sphereRootCharacter_sq lambda (trineProjectionDegrees s)).symm

/-- On each actual factor sphere the weight is the required square. -/
theorem nativeTrineCharacter_factorSphere (lambda : Fin 3 → Kˣ)
    (p : TrineProduct) (i : Fin 3) :
    (nativeTrineCharacter lambda ((trinePair.singularHomologyπ Zₘ 2).hom
      (trineSphereFactorClass p i))).toMul = lambda i ^ 2 := by
  rw [nativeTrineCharacter_sphere, trineProjectionDegrees_factorClass]
  simp [sphereRootCharacter, Pi.single_apply]

/-- In characteristic two the prescribed sphere character has this unique extension. -/
theorem nativeTrineCharacter_unique [CharP K 2] (lambda : Fin 3 → Kˣ)
    (chi : IntegralTrineRelativeSecondHomology →+ Additive Kˣ)
    (hchi : ∀ s, chi ((trinePair.singularHomologyπ Zₘ 2).hom s) =
      sphereRootCharacter (fun i => lambda i ^ 2) (trineProjectionDegrees s)) :
    chi = nativeTrineCharacter lambda := by
  apply unit_character_ext (trinePair.singularHomologyπ Zₘ 2).hom.toAddMonoidHom
    nativeTrineDouble_exists
  apply AddMonoidHom.ext
  intro s
  exact (hchi s).trans (nativeTrineCharacter_sphere lambda s).symm

end JainFirst.Pairwise.NativeTrineWeights
