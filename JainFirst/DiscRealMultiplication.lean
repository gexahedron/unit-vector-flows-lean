module

public import JainFirst.TriangleDiscRegularityConjugation
import all JainFirst.TriangleDiscRegularityConjugation

/-! Smooth real-linear multiplication on the ordinary disc Sobolev space. -/

public noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ContDiff ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private abbrev coefficientBasis := finBasis ℝ (E →L[ℝ] E)
private abbrev ι := Fin (finrank ℝ (E →L[ℝ] E))

private def realMultiplierCoordinate {A : ℂ → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    (i : ι (E := E)) : TriangleSmoothFrame E E where
  A := 0
  B₁ := coefficientBasis i
  B₂ := 0
  ψ₁ z := coefficientBasis.coord i (A z)
  ψ₂ _ := 0
  contDiff_ψ₁ := (coefficientBasis.coord i).toContinuousLinearMap.contDiff.comp hA
  contDiff_ψ₂ := contDiff_const

omit [CompleteSpace E] in
private theorem sum_toFun_realMultiplierCoordinate {A : ℂ → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A)
    (z : ℂ) : ∑ i : ι (E := E), (realMultiplierCoordinate hA i).toFun z = A z := by
  simp only [TriangleSmoothFrame.toFun, realMultiplierCoordinate, zero_add, smul_zero, add_zero, Basis.coord_apply]
  exact (coefficientBasis (E := E)).sum_repr (A z)

/-- Pointwise multiplication by a smooth field of real endomorphisms is bounded
on the graph norm of the weak derivative. -/
def realMultiplicationW1pL {A : ℂ → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A) :
    DiscW1p E q →L[ℝ] DiscW1p E q :=
  ∑ i : ι (E := E), (realMultiplierCoordinate hA i).mulW1pL

/-- The continuous reader also computes this product on the entire closed disc. -/
theorem representativeL_realMultiplicationW1pL (hq : 2 < q)
    {A : ℂ → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A) (u : DiscW1p E q)
    (z : closedBall (0 : ℂ) 1) :
    representativeL hq (realMultiplicationW1pL hA u) z = A z (representativeL hq u z) := by
  classical
  rw [realMultiplicationW1pL, sum_apply, map_sum, ContinuousMap.sum_apply]
  simp_rw [TriangleSmoothFrame.representative_mulW1pL]
  rw [← sum_apply, sum_toFun_realMultiplierCoordinate]

/-- The product acts on the literal value class almost everywhere. -/
theorem valueL_realMultiplicationW1pL_ae (hq : 2 < q)
    {A : ℂ → E →L[ℝ] E} (hA : ContDiff ℝ ∞ A) (u : DiscW1p E q) :
    valueL (realMultiplicationW1pL hA u) =ᵐ[discMeasure] fun z ↦ A z (valueL u z) := by
  filter_upwards [representativeL_ae hq (realMultiplicationW1pL hA u),
    representativeL_ae hq u, ae_restrict_mem disc.isOpen.measurableSet] with z hf hu hz
  rw [← hf hz, representativeL_realMultiplicationW1pL, hu hz]

end JainFirst.DiscSobolev
