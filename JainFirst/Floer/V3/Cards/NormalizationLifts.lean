module

public import JainFirst.Floer.V3.Cards.NormalizationCoordinates
import all JainFirst.Floer.V3.Weights
import all JainFirst.BackgroundRestriction
import all JainFirst.EquatorTorusWeights
import TauCeti.Algebra.Homology.Kronecker
import all TauCeti.Topology.Category.TopPair

/-!
# Normalized relative lifts on the round torus

The integrated hemisphere-coordinate calculation applies directly to each actual round
factor projection. Its outer coordinate, weighted by the prescribed unit, constructs a
relative character. The injective-coefficient Kronecker equivalence realizes that character
as a relative cohomology class and verifies its absolute background.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators Classical

namespace JainFirst.Floer.V3

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Uₘ" => ModuleCat.of ℤ (Additive Kˣ)

private def relativeCharacterClass (P : TopPair.{0})
    (a : ↥(P.singularHomology Zₘ 2) →ₗ[ℤ] Additive Kˣ) :
    P.singularCohomology Zₘ ℤ Uₘ 2 := by
  let : Injective Uₘ := injective_units_module K
  exact (ChainComplex.kroneckerEquiv ℤ (P.singularChainComplex Zₘ) Uₘ 2).symm
    (ModuleCat.ofHom a)

private theorem relativeCharacterClass_evaluate (P : TopPair.{0})
    (a : ↥(P.singularHomology Zₘ 2) →ₗ[ℤ] Additive Kˣ) :
    P.singularKronecker ℤ 2 (relativeCharacterClass P a) = ModuleCat.ofHom a := by
  let : Injective Uₘ := injective_units_module K
  unfold relativeCharacterClass
  rw [TopPair.singularKronecker_def, ← ChainComplex.kroneckerEquiv_apply]
  exact LinearEquiv.apply_symm_apply _ _

/-- Realize an explicitly specified relative character with the specified absolute values.
The hypothesis is exactly the required equality on absolute homology. -/
def normalizationLiftOfCharacter (P : TopPair.{0}) (χ : CohomologyTwo Uₘ P.fst)
    (a : ↥(P.singularHomology Zₘ 2) →ₗ[ℤ] Additive Kˣ)
    (ha : ∀ B, a (P.singularHomologyπ Zₘ 2 B) =
      (P.fst.singularKronecker ℤ 2 χ).hom B) : Lift P χ := by
  refine ⟨relativeCharacterClass P a, ?_⟩
  let : Injective Uₘ := injective_units_module K
  apply (P.fst.singularKroneckerEquiv (R := Zₘ) (M := Uₘ) ℤ 2).injective
  simp only [TopCat.singularKroneckerEquiv_apply]
  rw [TopPair.singularKronecker_singularCohomologyπ, relativeCharacterClass_evaluate]
  apply ModuleCat.hom_ext
  exact LinearMap.ext ha

/-- The constructed lift has the original character on every relative class. -/
theorem normalizationLiftOfCharacter_evaluate (P : TopPair.{0})
    (χ : CohomologyTwo Uₘ P.fst)
    (a : ↥(P.singularHomology Zₘ 2) →ₗ[ℤ] Additive Kˣ)
    (ha : ∀ B, a (P.singularHomologyπ Zₘ 2 B) =
      (P.fst.singularKronecker ℤ 2 χ).hom B)
    (B : ↥(P.singularHomology Zₘ 2)) :
    (normalizationLiftOfCharacter P χ a ha).evaluate B = a B :=
  ConcreteCategory.congr_hom (relativeCharacterClass_evaluate P a) B

variable {E : Type} [Fintype E]
  (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : TorusCoordinates e)

local notation "Pₜ" =>
  TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (cliffordTorus (Dart E))

/-- The outer hemisphere degree in an actual round sphere factor. -/
def normalizationOuterDegree (i : Dart E) : (Pₜ).singularHomology Zₘ 2 ⟶ Zₘ :=
  TopPair.singularHomologyMap (torusProjection e he i) Zₘ 2 ≫ hemisphereDegree true

omit [Fintype E] in
private theorem normalizationOuterDegree_absolute (i : Dart E)
    (B : IntegralSecondHomology (Dart E → UnitSphere)) :
    normalizationOuterDegree e he i ((Pₜ).singularHomologyπ Zₘ 2 B) =
      sphereTwoHomologyIso.hom (ContinuousMap.singularHomologyMap ℤ 2
        (ContinuousMap.eval i : C(Dart E → UnitSphere, UnitSphere)) B) := by
  have h := ConcreteCategory.congr_hom
    (TopPair.singularHomologyπ_naturality (torusProjection e he i) Zₘ 2) B
  change equatorSpherePair.singularHomologyπ Zₘ 2
      (ContinuousMap.singularHomologyMap ℤ 2
        (TopPair.Hom.fst (torusProjection e he i)).hom B) =
    TopPair.singularHomologyMap (torusProjection e he i) Zₘ 2
      ((Pₜ).singularHomologyπ Zₘ 2 B) at h
  unfold normalizationOuterDegree
  rw [ConcreteCategory.comp_apply, ← h, hemisphereDegree_absolute]
  let proj : C(Dart E → UnitSphere, OnePoint ℂ) :=
    ⟨fun p ↦ OnePoint.homeomorphSphere.symm (p i), by fun_prop⟩
  have hproj : ((TopPair.Hom.fst (torusProjection e he i)).hom :
      C(Dart E → UnitSphere, OnePoint ℂ)) = proj := by
    ext p
    exact torusProjection_fst_apply e he i p
  rw [hproj]
  have hf : (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)).comp proj =
      (ContinuousMap.eval i : C(Dart E → UnitSphere, UnitSphere)) := by
    exact ContinuousMap.ext fun p ↦ OnePoint.homeomorphSphere.apply_symm_apply (p i)
  have hm := ContinuousMap.singularHomologyMap_comp (k := ℤ) (n := 2)
    (OnePoint.homeomorphSphere : C(OnePoint ℂ, UnitSphere)) proj B
  rw [hf] at hm
  exact congrArg sphereTwoHomologyIso.hom hm.symm

/-- The reference character assigns a unit to each outer hemisphere coordinate. -/
def normalizationTorusCharacter (q : Dart E → Kˣ) :
    ↥((Pₜ).singularHomology Zₘ 2) →ₗ[ℤ] Additive Kˣ :=
  ∑ i, (LinearMap.toSpanSingleton ℤ (Additive Kˣ) (Additive.ofMul (q i))).comp
    (normalizationOuterDegree e he i).hom

private theorem normalizationTorusCharacter_absolute (q : Dart E → Kˣ)
    (B : IntegralSecondHomology (Dart E → UnitSphere)) :
    normalizationTorusCharacter e he q ((Pₜ).singularHomologyπ Zₘ 2 B) =
      ((TopCat.of (Dart E → UnitSphere)).singularKronecker ℤ 2 (twistingClass q)).hom B := by
  unfold normalizationTorusCharacter twistingClass sphereBackground summedSphereClass
  simp only [map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change normalizationOuterDegree e he i ((Pₜ).singularHomologyπ Zₘ 2 B) •
    Additive.ofMul (q i) = _
  rw [normalizationOuterDegree_absolute]
  have h := TopCat.singularKronecker_naturality (R := Zₘ) (M := Uₘ)
    (TopCat.ofHom (ContinuousMap.eval i : C(Dart E → UnitSphere, UnitSphere)))
      ℤ 2 (sphereClassOfUnit K (q i))
  rw [singularKronecker_sphereClassOfUnit] at h
  exact (ConcreteCategory.congr_hom h B).symm

/-- The reference torus lift of the given background in the actual round ambient space. -/
def normalizationTorusLift (q : Dart E → Kˣ) : Lift Pₜ (twistingClass q) :=
  normalizationLiftOfCharacter (Pₜ) (twistingClass q) (normalizationTorusCharacter e he q)
    (normalizationTorusCharacter_absolute e he q)

omit [Fintype E] in
private theorem normalizationOuterDegree_hemisphere (i j : Dart E) (b : Bool) :
    normalizationOuterDegree e he j
      (TopPair.singularHomologyMap (torusFactor e he i) Zₘ 2
        (EquatorDisc.standard b 1).relClass) = if j = i then (if b then 1 else 0) else 0 := by
  unfold normalizationOuterDegree
  rw [ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply
    (TopPair.singularHomologyMap (torusFactor e he i) Zₘ 2),
    ← TopPair.singularHomologyMap_comp]
  by_cases h : j = i
  · subst j
    rw [torusFactor_comp_projection, TopPair.singularHomologyMap_id,
      ConcreteCategory.id_apply, EquatorDisc.hemisphereDegree_standard]
    cases b <;> simp
  · rw [torusFactor_projection_homology_zero e he i j h]
    simp [h]

/-- The reference lift has weights `1,qᵢ` on exactly the inserted standard hemispheres. -/
theorem TorusLiftNormalization_holds (q : Dart E → Kˣ) :
    TorusLiftNormalization q e he (normalizationTorusLift e he q) := by
  intro i b
  rw [normalizationTorusLift, normalizationLiftOfCharacter_evaluate,
    normalizationTorusCharacter, LinearMap.sum_apply]
  rw [Finset.sum_eq_single i]
  · change normalizationOuterDegree e he i
      (TopPair.singularHomologyMap (torusFactor e he i) Zₘ 2
        (EquatorDisc.standard b 1).relClass) • Additive.ofMul (q i) = _
    erw [normalizationOuterDegree_hemisphere]
    cases b <;> simp
  · intro j _ hji
    change normalizationOuterDegree e he j
      (TopPair.singularHomologyMap (torusFactor e he i) Zₘ 2
        (EquatorDisc.standard b 1).relClass) • Additive.ofMul (q j) = 0
    erw [normalizationOuterDegree_hemisphere]
    simp [hji]
  · simp

end JainFirst.Floer.V3
