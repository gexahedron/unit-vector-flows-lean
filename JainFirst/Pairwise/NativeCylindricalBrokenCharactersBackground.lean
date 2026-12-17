module

public import JainFirst.BackgroundBraneCore
public import JainFirst.SphereIntersection
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

/-!
# Integral lifts of the original cylindrical characters

Every integral relative degree character is the Kronecker evaluation of a
relative cohomology class: use the section of the universal coefficient
map on the actual relative singular chains. Relative first homology need
not vanish. Vanishing of ambient first homology then identifies its
absolute restriction with any fixed background having the same absolute
degree character. This constructs a brane over that fixed background,
using the absolute equality and no premise on relative first homology.

The literal planar-times-sphere cylinder has vanishing first integral
homology, by the product fundamental group and the first Hurewicz theorem.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti

namespace JainFirst.Pairwise.NativeCylindricalBroken.Characters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private theorem characters_intLinear_eq :
    (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) = ModuleCat.instLinear := by
  cases (Linear.preadditiveIntLinear : Linear ℤ (ModuleCat.{0} ℤ)) with
  | mk h h₁ h₂ =>
    cases (ModuleCat.instLinear : Linear ℤ (ModuleCat.{0} ℤ)) with
    | mk h' h₁' h₂' =>
      have hh : h = h' := by funext X Y; exact Subsingleton.elim _ _
      cases hh
      rfl

private theorem characters_ambientKronecker_injective (X : TopCat.{0})
    (Z : ModuleCat.{0} ℤ) (hX : IsZero ((TopCat.toSSet.obj X).homology Zₘ 1)) :
    Function.Injective (X.singularKronecker (R := Zₘ) (M := Z) ℤ 2) := by
  let : Projective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).obj X) :=
    hX.projective
  have hb := X.singularKronecker_bijective_succ_of_projective_homology Zₘ Z 1
  rw [← characters_intLinear_eq] at hb
  exact hb.1

/-- The actual universal-coefficient section lifts any specified integral
relative character. There is no relative first-homology hypothesis. -/
def relativeCharacterLift (P : TopPair.{0}) (Z : ModuleCat.{0} ℤ)
    (c : P.singularHomology Zₘ 2 ⟶ Z) : P.singularCohomology Zₘ ℤ Z 2 :=
  TauCeti.ChainComplex.kroneckerSection ℤ (P.singularChainComplex Zₘ) Z 2 c

/-- The chosen lift evaluates by the original relative character exactly. -/
theorem relativeCharacterLift_kronecker (P : TopPair.{0}) (Z : ModuleCat.{0} ℤ)
    (c : P.singularHomology Zₘ 2 ⟶ Z) :
    P.singularKronecker ℤ 2 (relativeCharacterLift P Z c) = c := by
  rw [TopPair.singularKronecker_def]
  exact TauCeti.ChainComplex.kronecker_kroneckerSection
    (X := P.singularChainComplex Zₘ) 2 c

/-- Agreement on every absolute class proves that the relative lift lies
over the SAME supplied ambient background. Only ambient H₁ vanishes. -/
theorem relativeCharacterLift_lifts (P : TopPair.{0}) (Z : ModuleCat.{0} ℤ)
    (hX : IsZero ((TopCat.toSSet.obj P.fst).homology Zₘ 1))
    (χ : CohomologyTwo Z P.fst) (c : P.singularHomology Zₘ 2 ⟶ Z)
    (ha : P.singularHomologyπ Zₘ 2 ≫ c = P.fst.singularKronecker ℤ 2 χ) :
    P.singularCohomologyπ Zₘ ℤ Z 2 (relativeCharacterLift P Z c) = χ := by
  apply characters_ambientKronecker_injective P.fst Z hX
  rw [TopPair.singularKronecker_singularCohomologyπ, relativeCharacterLift_kronecker]
  exact ha

/-- A genuine background brane over the fixed χ, constructed from its
specified integral relative degree character and its absolute restriction. -/
def backgroundBraneOfCharacter (P : TopPair.{0}) (Z : ModuleCat.{0} ℤ)
    (hX : IsZero ((TopCat.toSSet.obj P.fst).homology Zₘ 1))
    (χ : CohomologyTwo Z P.fst) (c : P.singularHomology Zₘ 2 ⟶ Z)
    (ha : P.singularHomologyπ Zₘ 2 ≫ c = P.fst.singularKronecker ℤ 2 χ) :
    BackgroundBrane P Z χ :=
  ⟨relativeCharacterLift P Z c, relativeCharacterLift_lifts P Z hX χ c ha⟩

/-- The constructed brane retains the specified integral character on all
relative classes, including classes with nonzero boundary. -/
theorem backgroundBraneOfCharacter_evaluate (P : TopPair.{0}) (Z : ModuleCat.{0} ℤ)
    (hX : IsZero ((TopCat.toSSet.obj P.fst).homology Zₘ 1))
    (χ : CohomologyTwo Z P.fst) (c : P.singularHomology Zₘ 2 ⟶ Z)
    (ha : P.singularHomologyπ Zₘ 2 ≫ c = P.fst.singularKronecker ℤ 2 χ)
    (B : ↥(P.singularHomology Zₘ 2)) :
    (backgroundBraneOfCharacter P Z hX χ c ha).evaluate B = c B := by
  change (P.singularKronecker ℤ 2 (relativeCharacterLift P Z c)).hom B = _
  rw [relativeCharacterLift_kronecker]

/-- The original noncompact cylinder has zero first integral homology.
Its plane is contractible and every sphere factor is simply connected;
the proof retains the literal product, including an empty factor index. -/
theorem cylindricalAmbient_homologyOne_zero (D : Type) :
    IsZero ((TopCat.toSSet.obj
      (TopCat.of ((ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere)))).homology Zₘ 1) := by
  let : SimplyConnectedSpace UnitSphere :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by decide)
  let pole : UnitSphere := Classical.arbitrary UnitSphere
  let rest : D → UnitSphere := fun _ ↦ pole
  let x : (ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere) := ((0, (pole, pole)), rest)
  let : Subsingleton (FundamentalGroup (D → UnitSphere) rest) :=
    (FundamentalGroup.piMulEquiv rest).injective.subsingleton
  let : Subsingleton (FundamentalGroup (UnitSphere × UnitSphere) (pole, pole)) :=
    (FundamentalGroup.prodMulEquiv pole pole).injective.subsingleton
  let : Subsingleton (FundamentalGroup (ℂ × (UnitSphere × UnitSphere)) (0, (pole, pole))) :=
    (FundamentalGroup.prodMulEquiv (0 : ℂ) (pole, pole)).injective.subsingleton
  let : Subsingleton (FundamentalGroup ((ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere)) x) :=
    (FundamentalGroup.prodMulEquiv (0, (pole, pole)) rest).injective.subsingleton
  let : Subsingleton (Group.Abelianization
      (FundamentalGroup ((ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere)) x)) :=
    (Group.Abelianization.surjective_of _).subsingleton
  change IsZero (((singularChains ℤ).obj
    (TopCat.of ((ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere)))).homology 1)
  have := (HurewiczOne.hurewiczHomologyAddEquiv
    (X := TopCat.of ((ℂ × (UnitSphere × UnitSphere)) × (D → UnitSphere))) x).surjective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end JainFirst.Pairwise.NativeCylindricalBroken.Characters
