module

public import JainFirst.TrineCapDegreeCore
public import JainFirst.TrineEquatorDegree

/-! Native orientation normalization, independent of any relative basis. -/
public noncomputable section
open CategoryTheory
namespace JainFirst
local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The diagonal degree of the standard affine trine disk generator is minus one. -/
theorem trineDiscClass_primary_diagonal_eq_neg :
    trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap 0) intCoeffs 2 ≫
      diagonalRelativeDegree = -𝟙 intCoeffs := by
  let a : ℝ := -(Real.sqrt 3)⁻¹
  have ha : a < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.2 (by norm_num)))
  have haz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne
  have hs : (-trineDiscScale : ℂ) = (a : ℂ) := by
    simp [a, trineDiscScale]
  rw [trineDiscClass_primary_diagonal_via_local]
  simp only [hs]
  rw [diskAffineLocalMap_degree_eq_equator]
  exact affineRoundSphere_negScale_equator_degree a ha
    (TopPair.Hom.snd (diskToRoundSpherePuncturedPair (a : ℂ) haz))
    (diskToRoundSpherePuncturedPair_snd_value (a : ℂ) haz)


end JainFirst
