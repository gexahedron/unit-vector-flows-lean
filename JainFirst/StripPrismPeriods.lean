module

public import JainFirst.RelativeMonotonicity
public import JainFirst.EquatorAreaSymmetry
public import JainFirst.EquatorDiscMaslov
public import JainFirst.EquatorTorusDisc
public import JainFirst.StripPrismRelativeArea
import Mathlib.Tactic.Ring

/-!
# Relative periods of the strip boundary branes

The equator has the same monotonicity constant as the trine and antidiagonal.
The labelled-area restriction theorem transfers any of these relative formulas
to the labelled mapping cone, without an extra comparison of area evaluations.
The product-equator formula uses the existing factor-sum homomorphisms.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

namespace StripPrism

/-- The equator relative area is π times its integral Maslov index. -/
theorem equatorRelativeArea_eq_pi_mul_maslov
    (z : ↥(equatorSpherePair.singularHomology Zₘ 2)) :
    equatorRelativeArea z = Real.pi * (equatorRelativeMaslov z : ℝ) := by
  rw [equatorRelativeArea_eq_hemisphereDegrees, equatorRelativeMaslov_eq_hemisphereDegrees]
  push_cast
  ring

/-- The product equator has the same monotonicity constant, factor by factor. -/
theorem equatorTorusRelativeArea_eq_pi_mul_maslov {n : ℕ} (z : EquatorTorusH₂ n) :
    equatorTorusRelativeArea n z = Real.pi * (equatorTorusRelativeMaslov n z : ℝ) := by
  rw [equatorTorusRelativeArea_eq_sum, equatorTorusRelativeMaslov_eq_sum]
  push_cast
  ring

/-- Trine relative areas have spacing `2π`, including classes with negative area. -/
theorem exists_int_trineRelativeArea_period (z : IntegralTrineRelativeSecondHomology) :
    ∃ k : ℤ, trineRelativeArea z = (2 * Real.pi) * k := by
  refine ⟨∑ i, trineIntersection z i, ?_⟩
  rw [trineRelativeArea_eq_intersection_sum, Int.cast_sum]

/-- Antidiagonal relative areas have spacing `4π`. -/
theorem exists_int_antidiagonalRelativeArea_period
    (z : ↥(antidiagonalPair.singularHomology Zₘ 2)) :
    ∃ k : ℤ, antidiagonalRelativeArea z = (4 * Real.pi) * k := by
  refine ⟨antidiagonalSecondHomologyIso.hom z, ?_⟩
  rw [antidiagonalRelativeArea_eq_degree_mul, mul_comm]

/-- Equator relative areas have spacing `2π`. -/
theorem exists_int_equatorRelativeArea_period
    (z : ↥(equatorSpherePair.singularHomology Zₘ 2)) :
    ∃ k : ℤ, equatorRelativeArea z = (2 * Real.pi) * k := by
  refine ⟨hemisphereDegree false z + hemisphereDegree true z, ?_⟩
  rw [equatorRelativeArea_eq_hemisphereDegrees, Int.cast_add]

/-- Product-equator relative areas have spacing `2π`. -/
theorem exists_int_equatorTorusRelativeArea_period {n : ℕ} (z : EquatorTorusH₂ n) :
    ∃ k : ℤ, equatorTorusRelativeArea n z = (2 * Real.pi) * k := by
  refine ⟨∑ v, torusHemisphereDegree v z, ?_⟩
  rw [equatorTorusRelativeArea_eq_sum, Int.cast_sum]

end StripPrism

namespace PolygonClass

variable {E H M F H' ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  (L : ι → Set M) [∀ j, ChartedSpace H' (L j)] [∀ j, SigmaCompactSpace (L j)]
  [∀ j, IsManifold I' ∞ (L j)]

/-- Relative monotonicity gives the labelled disc comparison with no further area hypothesis. -/
theorem areaEvaluation_disc_eq_pi_mul
    (φ : SmoothForm I M ℝ 2) (hφ : mextDeriv φ.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) φ.val = 0)
    (μ : ∀ j,
      ↥((TopPair.ofSubset (X := TopCat.of M) (L j)).singularHomology Zₘ 2) →+ ℤ)
    (hmono : ∀ j z, relativeArea (hSmooth j) Topology.IsEmbedding.subtypeVal
      φ hφ (hVan j) z = Real.pi * (μ j z : ℝ))
    (j : ι) (z : ↥((TopPair.ofSubset (X := TopCat.of M) (L j)).singularHomology Zₘ 2)) :
    areaEvaluation L φ hφ hSmooth hVan (disc (X := TopCat.of M) L j z) =
      Real.pi * (μ j z : ℝ) := by
  rw [areaEvaluation_disc]
  exact hmono j z

end PolygonClass

end JainFirst
