module

public import JainFirst.Floer.DiscPotential
public import JainFirst.GraphBranes
public import JainFirst.RelativeMonotonicity

/-!
# The antidiagonal disc potential

The parametrized graph pair used in the checked Maslov calculation is
homeomorphic, as a pair, to the ambient product with the antidiagonal subset.
-/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

/-- The antidiagonal in the product of two round spheres. -/
abbrev antidiagonal : Set (UnitSphere × UnitSphere) :=
  {p | p.2 = roundSphereAntipode p.1}

/-- The model on two round sphere factors. -/
abbrev antidiagonalModel := ModelWithCorners.prod (𝓡 2) (𝓡 2)

local notation "P" => TopPair.ofSubset (X := TopCat.of (UnitSphere × UnitSphere)) antidiagonal

/-- The pair map reading the antidiagonal point in its first sphere coordinate. -/
def antidiagonalCoordinates : P ⟶ antidiagonalPair :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom (ContinuousMap.fst.comp (ContinuousMap.subtypeVal _))) (by
    apply TopCat.ext
    intro p
    exact Prod.ext rfl p.property.symm)

/-- A Maslov index on an antidiagonal relative class in the subset presentation. -/
def antidiagonalMaslov (B : DiscClass antidiagonal) : ℤ :=
  antidiagonalRelativeMaslov
    (TopPair.singularHomologyMap antidiagonalCoordinates (ModuleCat.of ℤ ℤ) 2 B)

/-- Every index in the antidiagonal pair is divisible by four. -/
theorem four_dvd_antidiagonalMaslov (B : DiscClass antidiagonal) : 4 ∣ antidiagonalMaslov B :=
  four_dvd_antidiagonalRelativeMaslov _

variable {k : Type} [Field k]
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of (UnitSphere × UnitSphere))}

/-- The curvature assertion in Lemma 4.3 follows from the absence of Maslov-two
classes, and holds for every lift. -/
theorem antidiagonal_discPotential_eq_zero
    (J : SmoothAlmostComplexStructure antidiagonalModel (UnitSphere × UnitSphere))
    (lift : BackgroundBrane P (ModuleCat.of ℤ (Additive kˣ)) χ) (p : antidiagonal)
    [Finite (MaslovTwoEvaluationFiber (L := antidiagonal) J antidiagonalMaslov p)] :
    discPotential (L := antidiagonal) J lift antidiagonalMaslov p = 0 := by
  apply discPotential_eq_zero
  intro B h
  have hd := four_dvd_antidiagonalMaslov B
  rw [h] at hd
  norm_num at hd

end JainFirst.Floer
