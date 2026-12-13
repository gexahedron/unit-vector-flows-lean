module

public import JainFirst.Unconditional.ContinuationBreakingValueUniqueness.Core
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-! Value absorption with one tolerance before the problem varies. At composition length T even the continuation data and the two boundary tracks may vary with T. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.MovingCompositionCoverage

open ContinuationBreakingValueUniqueness ContinuationBreakingNonlinear

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F))]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}


theorem moving_value_tolerance
    (A : FixedCoefficients incl F) {B : ℝ} (hB : 0 < B) :
    ∃ ν > (0 : ℝ), ∀ {K : ContinuationData form} {lower upper : ChordInterval → Set M}
      {L H' : ChordInterval → BraneData I M} {i o : C(ChordInterval,M)}
      {centre : C(ChordInterval × ChordInterval,M)}
      (S : FramedSectionAt K δ lower upper L H' i o A centre)
      (e : StripW1p δ S.planes 4 ≃L[ℝ] StripLp (E := X) 4),
      e.toContinuousLinearMap = fderiv ℝ S.sectionMap 0 →
      ‖e.symm.toContinuousLinearMap‖ ≤ B →
      ∀ y : StripW1p δ S.planes 4, y ∈ S.tube.region → S.sectionMap y = 0 →
        ‖S.tube.fullBoundedValue y‖ ≤ ν → ‖y‖ ≤ 2 * B * ‖S.sectionMap 0‖ := by
  have : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨L,hL,hLip⟩ := JainFirst.Floer.V4.exists_spatialSplice_fibre_lipschitz_of_compact
    A.principal A.zeroth A.backgroundSet_compact A.domain_open A.backgroundSet_subset
    A.radius_pos A.principal_smooth A.zeroth_smooth
  obtain ⟨ν,hν,hνr,hsmall⟩ : ∃ ν > (0 : ℝ), ν < A.radius / 2 ∧ 2 * B * (2 * L) * ν ≤ 1 := by
    have := A.radius_pos
    refine ⟨min (A.radius/4) (1/(4*B*L+1)), by positivity, ?_, ?_⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    rw [mul_one_div]
    exact (div_le_one (by positivity)).mpr (by nlinarith)
  refine ⟨ν,hν,?_⟩
  intro K l u L₀ L₁ i o p S e he hQ y hy hz hv
  let Q := e.symm.toContinuousLinearMap
  have hD : (fderiv ℝ S.sectionMap 0).comp Q = ContinuousLinearMap.id ℝ _ := by
    rw [← he]
    exact ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
  have hrem := framed_section_remainder_le_value S hL
    (fun q hq u hu v hv ↦ hLip q hq u v hu hv) y hy (hv.trans_lt hνr)
  have hq : y ∈ Q.range := ⟨e y,e.symm_apply_apply _⟩
  have h := norm_le_two_inverse_centre_of_value_remainder S.sectionMap
    (fderiv ℝ S.sectionMap 0) Q hD hB.le hQ hq hz
    (hrem.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (by positivity)) (norm_nonneg _))) hsmall
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (Q.le_of_opNorm_le hQ _) zero_le_two)

end JainFirst.Unconditional.MovingCompositionCoverage
