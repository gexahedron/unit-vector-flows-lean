module

public import JainFirst.TrineClasses
public import JainFirst.TrineRotatedDiscs
public import JainFirst.TrineSphereHomology
import JainFirst.TrineExactSequence
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The integral relative homology basis of the trine

The short exact sequence of the pair and the nonzero disc boundaries reduce
the relative basis statement to the two geometric intersection identities.
Each disc may be given either orientation for the basis calculation.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The second integral relative homology of the product of the three spheres and its trine. -/
abbrev IntegralTrineRelativeSecondHomology := trinePair.singularHomology intCoeffs 2

variable (p : TrineProduct) (I : IntegralTrineRelativeSecondHomology →ₗ[ℤ] (Fin 3 → ℤ))
  (ε : Fin 3 → ℤˣ)
  (hs : ∀ a : IntegralSecondHomology TrineProduct,
    I ((trinePair.singularHomologyπ intCoeffs 2).hom a) =
      sphereIntersections (trineSecondHomologyCoordinates p a))
  (hB : ∀ i, I ((trineDiscClasses i).hom 1) = (ε i : ℤ) • Pi.single i 1)

include p ε hs hB

/-- The geometric intersection identities identify integral relative homology with `ℤ³`. -/
theorem trineRelativeIntersection_bijective : Function.Bijective I := by
  let C := trineSecondHomologyCoordinates p
  let e := singularHomologyOneIntOfRealProjectiveThree trineHomeomorphRealProjectiveThree
  let π := (trinePair.singularHomologyπ intCoeffs 2).hom
  let δ := (trinePair.singularHomologyδ intCoeffs 2 1).hom
  let s := π.comp C.symm.toLinearMap
  let boundary := e.toLinearMap.comp δ
  let D (i : Fin 3) : IntegralTrineRelativeSecondHomology := (trineDiscClasses i).hom 1
  let B (i : Fin 3) : IntegralTrineRelativeSecondHomology := (ε i)⁻¹ • D i
  have hexact (a : IntegralTrineRelativeSecondHomology) (ha : boundary a = 0) :
      ∃ x, s x = a := by
    have hδ : δ a = 0 := e.injective (ha.trans e.map_zero.symm)
    obtain ⟨z, hz⟩ : ∃ z : IntegralSecondHomology TrineProduct, π z = a :=
      (ShortComplex.moduleCat_exact_iff _).mp shortExact_trinePair.exact a hδ
    exact ⟨C z, (congrArg π (C.symm_apply_apply z)).trans hz⟩
  have hSphere (x : Fin 3 → ℤ) : I (s x) = sphereIntersections x := by
    change I (π (C.symm x)) = sphereIntersections x
    rw [hs, LinearEquiv.apply_symm_apply]
  have hDisc (i : Fin 3) : I (B i) = Pi.single i 1 := by
    change I ((ε i)⁻¹ • D i) = Pi.single i 1
    have hi : I (D i) = ε i • Pi.single i 1 := hB i
    rw [map_zsmul_unit, hi, smul_smul, inv_mul_cancel, one_smul]
  have hBoundary : boundary (B 0) = 1 := by
    have hraw : boundary (D 0) = 1 := trineDiscClasses_boundary_generator 0
    change boundary ((ε 0)⁻¹ • D 0) = 1
    rw [map_zsmul_unit, hraw]
    rcases Int.units_eq_one_or ((ε 0)⁻¹) with h | h
    · simp [h]
    · rw [h]
      decide
  exact relative_intersection_bijective s.toAddMonoidHom boundary.toAddMonoidHom
    I.toAddMonoidHom B hexact hSphere hDisc hBoundary

/-- The original three disc classes form an integral basis under the intersection identities. -/
def trineRelativeHomologyBasis : Module.Basis (Fin 3) ℤ IntegralTrineRelativeSecondHomology :=
  let e := LinearEquiv.ofBijective I (trineRelativeIntersection_bijective p I ε hs hB)
  ((Pi.basisFun ℤ (Fin 3)).unitsSMul ε).map e.symm

/-- Each basis vector is the original oriented generator of the corresponding disc. -/
theorem trineRelativeHomologyBasis_apply (i : Fin 3) :
    trineRelativeHomologyBasis p I ε hs hB i = (trineDiscClasses i).hom 1 := by
  let e := LinearEquiv.ofBijective I (trineRelativeIntersection_bijective p I ε hs hB)
  apply e.injective
  unfold trineRelativeHomologyBasis
  rw [Module.Basis.map_apply]
  change e (e.symm (((Pi.basisFun ℤ (Fin 3)).unitsSMul ε) i)) = I _
  rw [e.apply_symm_apply, Module.Basis.unitsSMul_apply, Pi.basisFun_apply, Units.smul_def]
  exact (hB i).symm

/-- A coefficient in the original disc basis is the signed intersection number. -/
theorem trineRelativeHomologyBasis_repr_apply
    (a : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    (trineRelativeHomologyBasis p I ε hs hB).repr a i = (↑((ε i)⁻¹) : ℤ) * I a i := by
  change ((Pi.basisFun ℤ (Fin 3)).unitsSMul ε).repr (I a) i = _
  rw [Module.Basis.repr_unitsSMul, Pi.basisFun_repr, Units.smul_def]
  rfl

end JainFirst
