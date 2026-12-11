module

public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
public import JainFirst.Native.StripAnalysis.StripFibreSpliceOperator
import all JainFirst.Native.BlockF2WeightGauge

/-!
# The original weight through a variable comparison frame

UNCOMPILED SOURCE CANDIDATE.

The full raw-jet lift retains both derivatives of the actual frame field.
The difference between the two weight corrections is exactly the scalar
slope difference acting on its value slot. No frame is assumed constant
or close to the identity. The central comparison has the same source
coordinate and weight, so this scalar difference cancels exactly.

For an ordinary patch the actual smooth weight differs from the signed
directional model by at most δ / (R / 4)^2 on the whole relevant
half-strip. The unweighted geometric defect remains in every estimate;
this file does not supply that defect or construct a boundary map.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight

open JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "Endo" => (E →L[ℝ] E)
local notation "Symbol" => (Jet →L[ℝ] E)
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)
local notation "Coeff" => Lp Symbol ∞ ν
local notation "value" => (ContinuousLinearMap.fst ℝ E (E × E))

/-- Both frame derivatives stay inside the same full jet lift. Only the
two scalar weight slopes contribute an additional value-slot term. -/
theorem variableFrame_weighted_defect_eq
    (G : Point → Endo) (z : Point) (A N : Symbol) (a b : ℝ) :
    (A - a • value).comp (stripFibreJetField G z) -
        (G z).comp (N - b • value) =
      (A.comp (stripFibreJetField G z) - (G z).comp N) +
        (b - a) • ((G z).comp value) := by
  apply ContinuousLinearMap.ext
  intro j
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_sub, map_smul]
  change A (stripFibreJetField G z j) - a • G z j.1 -
      (G z (N j) - b • G z j.1) =
    (A (stripFibreJetField G z j) - G z (N j)) + (b - a) • G z j.1
  rw [sub_smul]
  abel

/-- The scalar correction needs only the value norm of the same frame.
All of its derivative terms remain in the unweighted defect. -/
theorem norm_variableFrame_weighted_defect_le
    (G : Point → Endo) (z : Point) (A N : Symbol) (a b : ℝ) :
    ‖(A - a • value).comp (stripFibreJetField G z) -
        (G z).comp (N - b • value)‖ ≤
      ‖A.comp (stripFibreJetField G z) - (G z).comp N‖ +
        |b - a| * ‖G z‖ := by
  rw [variableFrame_weighted_defect_eq]
  apply (norm_add_le _ _).trans
  apply add_le_add (le_refl _)
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))

/-- The exact identity for the production smooth-weight symbol and the
original shifted directional symbol, with an arbitrary moving frame. -/
theorem smoothWeight_directional_fibre_defect_ae
    (G : Point → Endo) (A N : Coeff) (δ b shift : ℝ) :
    ∀ᵐ z ∂ν,
      (stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField G z) -
          (G z).comp (stripDirectionalSymbol N b (z + (shift, 0))) =
        ((A z).comp (stripFibreJetField G z) - (G z).comp (N (z + (shift, 0)))) +
          (b - stripWeightLogDerivative δ z.1) • ((G z).comp value) := by
  have hN := (measurePreserving_nativeStripShift shift).quasiMeasurePreserving.tendsto_ae.eventually
    (stripDirectionalSymbol_ae N b)
  filter_upwards [stripSmoothWeightSpliceSymbol_ae A δ, hN] with z hSmooth hDir
  have hAeq : stripSmoothWeightSpliceSymbol A δ z =
      A z - stripWeightLogDerivative δ z.1 • value := by
    apply ContinuousLinearMap.ext
    intro j
    exact hSmooth j
  have hNeq : stripDirectionalSymbol N b (z + (shift, 0)) =
      N (z + (shift, 0)) - b • value := by
    apply ContinuousLinearMap.ext
    intro j
    exact hDir j
  rw [hAeq, hNeq]
  exact variableFrame_weighted_defect_eq G z _ _ _ _

/-- A full moving-frame estimate for the original smooth and directional
symbols, keeping the actual unweighted operator defect as a summand. -/
theorem norm_smoothWeight_directional_fibre_defect_ae
    (G : Point → Endo) (A N : Coeff) (δ b shift : ℝ) :
    ∀ᵐ z ∂ν,
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField G z) -
          (G z).comp (stripDirectionalSymbol N b (z + (shift, 0)))‖ ≤
        ‖(A z).comp (stripFibreJetField G z) - (G z).comp (N (z + (shift, 0)))‖ +
          |b - stripWeightLogDerivative δ z.1| * ‖G z‖ := by
  filter_upwards [smoothWeight_directional_fibre_defect_ae G A N δ b shift] with z hz
  rw [hz]
  apply (norm_add_le _ _).trans
  apply add_le_add (le_refl _)
  rw [norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))

/-- On the central patch both operators keep the same source coordinate
and the same smooth weight. Its scalar correction cancels for the actual
variable frame as well. -/
theorem smoothWeight_sameWeight_fibre_defect_ae
    (G : Point → Endo) (A N : Coeff) (δ : ℝ) :
    ∀ᵐ z ∂ν,
      (stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField G z) -
          (G z).comp (stripSmoothWeightSpliceSymbol N δ z) =
        (A z).comp (stripFibreJetField G z) - (G z).comp (N z) := by
  filter_upwards [stripSmoothWeightSpliceSymbol_ae A δ,
    stripSmoothWeightSpliceSymbol_ae N δ] with z hA hN
  have hAeq : stripSmoothWeightSpliceSymbol A δ z =
      A z - stripWeightLogDerivative δ z.1 • value := by
    apply ContinuousLinearMap.ext
    intro j
    exact hA j
  have hNeq : stripSmoothWeightSpliceSymbol N δ z =
      N z - stripWeightLogDerivative δ z.1 • value := by
    apply ContinuousLinearMap.ext
    intro j
    exact hN j
  rw [hAeq, hNeq]
  simpa only [sub_self, zero_smul, add_zero] using
    variableFrame_weighted_defect_eq G z (A z) (N z)
      (stripWeightLogDerivative δ z.1) (stripWeightLogDerivative δ z.1)

/-- On either ordinary half-strip the actual directional slope differs
from the original smooth logarithmic slope by O(R⁻²). The unchanged
full unweighted defect is still required. -/
theorem norm_smoothWeight_directional_fibre_defect_le_of_distance
    (G : Point → Endo) (A N : Coeff) (U : Set Point) {δ R : ℝ}
    (b shift : ℝ) (hδ : 0 ≤ δ) (hR : 0 < R)
    (hDist : ∀ z ∈ U, R / 4 ≤ |z.1| ∧ b = if 0 ≤ z.1 then δ else -δ) :
    ∀ᵐ z ∂ν, z ∈ U →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField G z) -
          (G z).comp (stripDirectionalSymbol N b (z + (shift, 0)))‖ ≤
        ‖(A z).comp (stripFibreJetField G z) - (G z).comp (N (z + (shift, 0)))‖ +
          (δ / (R / 4)^2) * ‖G z‖ := by
  filter_upwards [norm_smoothWeight_directional_fibre_defect_ae G A N δ b shift]
    with z hz hU
  obtain ⟨hDistance, hSlope⟩ := hDist z hU
  have hRp : 0 < R / 4 := by positivity
  have hz0 : z.1 ≠ 0 := abs_pos.mp (hRp.trans_le hDistance)
  have hBound : |b - stripWeightLogDerivative δ z.1| ≤ δ / (R / 4)^2 := by
    rw [hSlope, abs_sub_comm]
    apply (abs_stripWeightLogDerivative_sub_directional_le hδ hz0).trans
    gcongr
  exact hz.trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right hBound (norm_nonneg _)))

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight
