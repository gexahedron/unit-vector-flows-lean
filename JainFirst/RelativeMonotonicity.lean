module

public import JainFirst.TrineMaslovValues
public import JainFirst.AntidiagonalMaslovValues
public import JainFirst.RelativeAreaValues
public import JainFirst.AntidiagonalRelativePiTwo
import Mathlib.Tactic.Ring

/-!
# Relative monotonicity and minimal Maslov numbers

The trine and antidiagonal Maslov homomorphisms are determined on their signed
integral generators. The area homomorphisms have the same coefficients up to
the common factor `π`. The positive generators are realized by relative
homotopy classes.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The trine Maslov index is twice the sum of the three signed intersection numbers. -/
theorem trineRelativeMaslov_eq_intersection_sum (a : IntegralTrineRelativeSecondHomology) :
    trineRelativeMaslov a = 2 * ∑ i, trineIntersection a i := by
  have h : trineRelativeMaslov a =
      ∑ i, trineIntersection a i • trineRelativeMaslov (trineDiagonalBasis i) :=
    relative_addHom_eq_sum trineIntersection.toAddMonoidHom trineDiagonalBasis
      trineIntersection_bijective.injective trineIntersection_trineDiagonalBasis
      trineRelativeMaslov.hom.toAddMonoidHom a
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [trineRelativeMaslov_diagonalBasis, zsmul_eq_mul, mul_comm]
  rfl

/-- The antidiagonal Maslov index is four times the normalized degree. -/
theorem antidiagonalRelativeMaslov_eq_degree_mul
    (a : ↥(antidiagonalPair.singularHomology Zₘ 2)) :
    antidiagonalRelativeMaslov a = 4 * antidiagonalSecondHomologyIso.hom a := by
  let g := antidiagonalSphereFactorClass roundSphereNorth false
  let n : ℤ := antidiagonalSecondHomologyIso.hom a
  have hg : antidiagonalSecondHomologyIso.hom g = 1 :=
    antidiagonalSecondHomologyIso_sphereFactor _ _
  have ha : a = n • g := by
    apply antidiagonalSecondHomologyIso.toLinearEquiv.injective
    change n = antidiagonalSecondHomologyIso.hom (n • g)
    rw [map_zsmul, hg, zsmul_eq_mul, mul_one]
    rfl
  calc
    antidiagonalRelativeMaslov a = antidiagonalRelativeMaslov (n • g) := congrArg _ ha
    _ = 4 * n := by
      have h : antidiagonalRelativeMaslov g = 4 :=
        antidiagonalRelativeMaslov_sphereFactor roundSphereNorth false
      rw [map_zsmul, h, zsmul_eq_mul, mul_comm]
      rfl

/-- The trine relative area is π times its integral Maslov index. -/
theorem trineRelativeArea_eq_pi_mul_maslov (a : IntegralTrineRelativeSecondHomology) :
    trineRelativeArea a = Real.pi * (trineRelativeMaslov a : ℝ) := by
  rw [trineRelativeArea_eq_intersection_sum, trineRelativeMaslov_eq_intersection_sum]
  push_cast
  ring

/-- The antidiagonal relative area is π times its integral Maslov index. -/
theorem antidiagonalRelativeArea_eq_pi_mul_maslov
    (a : ↥(antidiagonalPair.singularHomology Zₘ 2)) :
    antidiagonalRelativeArea a = Real.pi * (antidiagonalRelativeMaslov a : ℝ) := by
  rw [antidiagonalRelativeArea_eq_degree_mul, antidiagonalRelativeMaslov_eq_degree_mul]
  push_cast
  ring

/-- Every trine relative Maslov index is even. -/
theorem trineRelativeMaslov_even (a : IntegralTrineRelativeSecondHomology) :
    Even (trineRelativeMaslov a) := by
  rw [even_iff_two_dvd, trineRelativeMaslov_eq_intersection_sum]
  exact dvd_mul_right _ _

/-- Every antidiagonal relative Maslov index is divisible by four. -/
theorem four_dvd_antidiagonalRelativeMaslov (a : ↥(antidiagonalPair.singularHomology Zₘ 2)) :
    4 ∣ antidiagonalRelativeMaslov a := by
  rw [antidiagonalRelativeMaslov_eq_degree_mul]
  exact dvd_mul_right _ _

/-- Every positive trine basis class is the relative Hurewicz image of a based disc class. -/
theorem exists_hurewicz_eq_trineDiagonalBasis (i : Fin 3) (b : TrineLevel) :
    ∃ d : RelHomotopyGroup (Fin 1) ⟨trinePair, b⟩,
      (RelHomotopyGroup.hurewicz Zₘ 1 d).hom 1 = trineDiagonalBasis i := by
  obtain ⟨d, hd⟩ := exists_hurewicz_eq_trineDiscClasses i b
  refine ⟨d⁻¹, ?_⟩
  rw [RelHomotopyGroup.hurewicz_inv (X := ⟨trinePair, b⟩) Zₘ 0 d, ModuleCat.hom_neg,
    LinearMap.neg_apply, hd, trineDiagonalBasis_eq_neg_trineDiscBasis, trineDiscBasis_apply]

/-- At every trine basepoint the value two is attained on the relative Hurewicz image. -/
theorem exists_trineRelativeMaslov_hurewicz_eq_two (b : TrineLevel) :
    ∃ d : RelHomotopyGroup (Fin 1) ⟨trinePair, b⟩,
      trineRelativeMaslov ((RelHomotopyGroup.hurewicz Zₘ 1 d).hom 1) = 2 := by
  obtain ⟨d, hd⟩ := exists_hurewicz_eq_trineDiagonalBasis 0 b
  refine ⟨d, ?_⟩
  rw [hd, trineRelativeMaslov_diagonalBasis]

/-- The antidiagonal relative homotopy generator has Maslov index four via Hurewicz. -/
theorem antidiagonalRelativeMaslov_hurewicz_generator (b : antidiagonalGraph) :
    antidiagonalRelativeMaslov
      (antidiagonalRelativeHurewicz b (antidiagonalRelativePiTwoGenerator b)) = 4 := by
  rw [antidiagonalRelativePiTwoGenerator_hurewicz b roundSphereNorth false,
    antidiagonalRelativeMaslov_sphereFactor]

end JainFirst
