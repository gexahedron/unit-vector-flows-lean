module

public import JainFirst.Native.StripAnalysis.StripScalarCrossingRange
public import JainFirst.Native.StripAnalysis.StripScalarCrossingKernel
public import JainFirst.Native.StripAnalysis.StripScalarAngleGauge

/-! Index of the actual weighted elementary scalar rotating-line crossing. -/

public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "J" => scalarStripComplexStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The unwound positive crossing is onto whenever its actual native range
is closed and the weight is below the scalar decay rate. -/
theorem surjective_scalarStripCrossing_of_isFredholm {a δ : ℝ} (ha : 0 < a)
    (hπ : 2 * a ≤ Real.pi) (hδ : δ < a)
    (hFred : (scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4).IsFredholm) :
    Surjective (scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4) := by
  intro y
  have hy := denseRange_scalarStripCrossing ha hπ hδ y
  have hClosed : IsClosed (range (scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4)) :=
    hFred.isClosed_range
  change y ∈ range (scalarStripOperator (scalarStripCrossingPotential a ha.le) δ 4)
  rwa [hClosed.closure_eq] at hy

/-- On the original growing-weight W¹⁴ completion with a fixed real lower
line and upper line rotating from angle `a` to `-a`, the actual constant
principal strip operator is Fredholm of index one at every sufficiently
small nonnegative weight. -/
theorem exists_smallWeight_fredholm_index_scalarStripCrossing {a : ℝ}
    (ha : 0 < a) (hπ : 2 * a ≤ Real.pi) :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 ≤ δ → δ < ε →
      (stripConstantPrincipal J δ (scalarStripAngledPlanes (scalarStripCrossing a)) 4).IsFredholm ∧
      (stripConstantPrincipal J δ (scalarStripAngledPlanes (scalarStripCrossing a)) 4).index = 1 := by
  let q := scalarStripCrossingPotential a ha.le
  have hsin : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha (by linarith)).ne'
  have hsin' : Real.sin (-a) ≠ 0 := by rwa [Real.sin_neg, neg_ne_zero]
  have hl : ∀ s < (-1 : ℝ), q s = -a := fun s hs ↦ scalarStripCrossing_left a hs.le
  have hr : ∀ s > (1 : ℝ), q s = a := fun s hs ↦ scalarStripCrossing_right a hs.le
  obtain ⟨ε, hε, hphys⟩ := exists_smallWeight_isFredholm_scalarStripAngled q
    (contDiff_scalarStripCrossing a) (-a) a 1 zero_le_one hsin' hsin hl hr
  refine ⟨min ε a, lt_min hε ha, fun δ hδ hδ' ↦ ?_⟩
  have hδa : δ < a := (lt_min_iff.mp hδ').2
  have hP := hphys δ hδ (lt_min_iff.mp hδ').1
  obtain ⟨hD, hInd⟩ := fredholm_index_scalarStripAngled_eq_operator q
    (contDiff_scalarStripCrossing a) hδ hl hr hP
  refine ⟨hP, hInd.symm.trans ?_⟩
  rw [ContinuousLinearMap.index_of_surjective _ (surjective_scalarStripCrossing_of_isFredholm ha hπ hδa hD),
    scalarStripCrossing_finrank_ker ha hπ hδ hδa]
  rfl

end JainFirst.Native.StripAnalysis

