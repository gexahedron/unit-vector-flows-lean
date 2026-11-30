module

public import JainFirst.NativeInterface.PolygonEndSobolevRestriction
public import JainFirst.NativeInterface.PolygonEndLpInsertion
public import JainFirst.Native.StripAnalysis.StripScalarCutoffJet
import all JainFirst.NativeInterface.Sobolev

/-! Compact end errors on the original polygon completion factor through
a genuine strip read and weighted Rellich compactness. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : Perturbation (form := form) d) {S : SobolevData} (hS : S.Valid d)
  {δ : ℝ} (hC : CylindricalOnEnds D S δ) (i : Fin (n + 1))
  (F : Fin (n + 1) → ℂ → Submodule ℝ V)

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- Read the original weighted value slot on the actual half-strip,
with zero extension to the full model strip. -/
def endWeightedValueRead (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PolygonW1p S d F p →L[ℝ] Lp V p μ :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ).comp
    ((readEndLp D hS hC i p).comp (PolygonW1p S d F p).subtypeL)

theorem endWeightedValueRead_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (v : PolygonW1p S d F p) :
    (endWeightedValueRead D hS hC i F p v : Point → V) =ᵐ[μ]
      (endInterior i).indicator (fun q ↦ (v.val ((D.endChart i).toFun q)).1) := by
  filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL
      (readEndLp D hS hC i p v.val), readEndLp_ae D hS hC i p v.val] with q hv hr
  change endWeightedValueRead D hS hC i F p v q = _ at hv
  rw [hv, hr]
  by_cases hq : q ∈ endInterior i
  · rw [indicator_of_mem hq, indicator_of_mem hq]
    rfl
  · rw [indicator_of_notMem hq, indicator_of_notMem hq]
    rfl

variable [FiniteDimensional ℝ V]

/-- An actual end value error with bounded longitudinal support is compact
on the original polygon domain. The auxiliary read preserves the coefficient
on its support; its target planes are unrestricted. -/
theorem isCompactOperator_endWeightedValueRead_mul
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (hδ : 0 ≤ δ) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (a : Lp (V →L[ℝ] W) ∞ μ) (R B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ᵐ q ∂μ, ‖a q‖ ≤ B)
    (hZero : ∀ᵐ q ∂μ, R < |q.1| → a q = 0)
    (A : Point → V →L[ℝ] V) (hA : ContDiffOn ℝ ∞ A closedStrip)
    (aBound : ℝ) (haBound : ∀ q ∈ openStrip, ‖A q‖ + ‖fderiv ℝ A q‖ ≤ aBound)
    {r : ℝ} (hr : 0 < r)
    (hAZero : ∀ q ∈ closedStrip, signedEndLength i q ≤ r → A q = 0)
    (side : Bool → Fin (n + 1))
    (hSide : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      (D.endChart i).toFun (s, if b then 1 else 0) ∈ d.side (side b))
    (hGuard : ∀ᵐ q ∂μ, ∀ v : V, a q (A q v) = a q v) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp
      (endWeightedValueRead D hS hC i F p)) := by
  let Q : Bool → ℝ → Submodule ℝ V := fun _ _ ↦ ⊤
  have hPlane : ∀ b s, (s, if b then 1 else 0) ∈ endHalfStrip (decide (i = 0)) →
      MapsTo (A (s, if b then 1 else 0))
        (F (side b) ((D.endChart i).toFun (s, if b then 1 else 0))) (Q b s) :=
    fun _ _ _ _ _ ↦ Submodule.mem_top
  let read := readEndW1p D i hS hC p F Q A hA aBound haBound hr hAZero side hSide hPlane
  have heq : (Lp.operatorMultiplication p a).comp (endWeightedValueRead D hS hC i F p) =
      ((Lp.operatorMultiplication p a).comp (stripGrowingValueL δ Q p)).comp read := by
    ext1 v
    apply Lp.ext
    filter_upwards [Lp.operatorMultiplication_ae a (endWeightedValueRead D hS hC i F p v),
      Lp.operatorMultiplication_ae a (stripGrowingValueL δ Q p (read v)),
      endWeightedValueRead_ae D hS hC i F p v,
      stripGrowingValueL_ae δ Q p (read v),
      readEndW1p_ae D i hS hC p F Q A hA aBound haBound hr hAZero side hSide hPlane v,
      hGuard] with q hl hr hv hval hjet hg
    change Lp.operatorMultiplication p a (endWeightedValueRead D hS hC i F p v) q =
      Lp.operatorMultiplication p a (stripGrowingValueL δ Q p (read v)) q
    rw [hl, hr, hv, hval, hjet]
    by_cases hq : q ∈ endInterior i
    · simp only [indicator_of_mem hq]
      exact (hg _).symm
    · simp only [indicator_of_notMem hq, map_zero, Prod.fst_zero]
  rw [heq]
  exact (isCompactOperator_stripGrowingValue_mul_of_boundedSupport δ hδ Q hp a
    R B hB hBound hZero).comp_clm read

end JainFirst.NativeInterface.PolygonEndLocalization
