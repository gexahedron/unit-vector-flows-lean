module

public import JainFirst.Native.StripAnalysis.StationaryDirectionalStrip
import all JainFirst.Native.BlockF2WeightGauge

/-! The native growing norm has an exact smooth-gauge realization.
The stationary centre retains the entire smooth logarithmic transition. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν

private theorem smoothWeightValueSymbol_memLp (δ : ℝ) :
    MemLp (fun z : Point ↦ stripWeightLogDerivative δ z.1 • ContinuousLinearMap.fst ℝ V (V × V)) ∞ ν := by
  have hC : Continuous (fun z : Point ↦ stripWeightLogDerivative δ z.1 • ContinuousLinearMap.fst ℝ V (V × V)) :=
    ((continuous_stripWeightLogDerivative δ).comp continuous_fst).smul continuous_const
  apply memLp_top_of_bound hC.aestronglyMeasurable |δ|
  apply ae_of_all
  intro z
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans
    (abs_stripWeightLogDerivative_le δ z.1)

/-- Symbol obtained by the exact smooth change of the original two-ended
weight to weight zero, with the same first two derivative coefficients. -/
def stripSmoothWeightSpliceSymbol (A : Symbol) (δ : ℝ) : Symbol :=
  A - (smoothWeightValueSymbol_memLp δ).toLp _

theorem stripSmoothWeightSpliceSymbol_ae (A : Symbol) (δ : ℝ) :
    ∀ᵐ z ∂ν, ∀ j : Jet, stripSmoothWeightSpliceSymbol A δ z j =
      A z j - stripWeightLogDerivative δ z.1 • j.1 := by
  unfold stripSmoothWeightSpliceSymbol
  let f (z : Point) : Jet →L[ℝ] V :=
    stripWeightLogDerivative δ z.1 • ContinuousLinearMap.fst ℝ V (V × V)
  let hf : MemLp f ∞ ν := smoothWeightValueSymbol_memLp (V := V) δ
  filter_upwards [Lp.coeFn_sub A (hf.toLp f),hf.coeFn_toLp] with z hz he j
  have heq : (A-hf.toLp f) z = A z-f z := by
    rw [hz,Pi.sub_apply,he]
  exact DFunLike.congr_fun heq j

theorem stripJetOperator_smoothWeightSplice_eq_sub
    (P : PlaneField) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Symbol) (δ : ℝ) :
    stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ) =
      stripJetOperator 0 P p A - stripWeightCorrection 0 δ P p := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  simp only [sub_apply]
  filter_upwards [stripJetOperator_ae 0 P p (stripSmoothWeightSpliceSymbol A δ) x,
    stripSmoothWeightSpliceSymbol_ae A δ,stripJetOperator_ae 0 P p A x,
    stripWeightCorrection_ae 0 δ P p x,
    Lp.coeFn_sub (stripJetOperator 0 P p A x) (stripWeightCorrection 0 δ P p x)] with z hx ha h₁ h₂ hsub
  rw [hx,ha,hsub,Pi.sub_apply,h₁,h₂]

theorem stripJetOperator_smoothWeightSplice_gauge
    (P : PlaneField) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Symbol) (δ : ℝ)
    (hA : ∀ᵐ z ∂ν, ∀ v : V, A z (0,v,0) = v) :
    (stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ)).comp
        (stripWeightGauge δ 0 P p).toContinuousLinearMap =
      (stripWeightTargetGauge (V := V) δ p).toContinuousLinearMap.comp (stripJetOperator δ P p A) := by
  rw [stripJetOperator_smoothWeightSplice_eq_sub]
  simpa only [sub_zero] using stripJetOperator_weightGauge δ 0 P p A hA

/-- The same chosen native weight is recovered by exact conjugacy from
the inverse of the smooth-weight symbol at that same fixed δ. -/
theorem exists_weightedRightInverse_of_smoothWeightSpliceSymbol
    (P : PlaneField) (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Symbol) (δ : ℝ)
    (hA : ∀ᵐ z ∂ν, ∀ v : V, A z (0,v,0) = v)
    (Q : StripLp (E := V) p →L[ℝ] StripW1p 0 P p)
    (hQ : (stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ)).comp Q =
      ContinuousLinearMap.id ℝ _) :
    ∃ Q' : StripLp (E := V) p →L[ℝ] StripW1p δ P p,
      (stripJetOperator δ P p A).comp Q' = ContinuousLinearMap.id ℝ _ ∧
      ‖Q'‖ ≤ Real.exp (2*|δ|) * (1+|δ|) * ‖Q‖ := by
  let G := stripWeightGauge δ 0 P p
  let T := stripWeightTargetGauge (V := V) δ p
  let D := stripJetOperator δ P p A
  let D₀ := stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ)
  let Q' := G.symm.toContinuousLinearMap.comp (Q.comp T.toContinuousLinearMap)
  have hG := stripJetOperator_smoothWeightSplice_gauge P p A δ hA
  refine ⟨Q',?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    apply T.injective
    have h := DFunLike.congr_fun hG (Q' y)
    have he : G (Q' y) = Q (T y) := G.apply_symm_apply _
    change D₀ (G (Q' y)) = T (D (Q' y)) at h
    change T (D (Q' y)) = T y
    rw [← h,he]
    exact DFunLike.congr_fun hQ (T y)
  · have hNormG : ‖G.symm.toContinuousLinearMap‖ ≤ Real.exp |δ| * (1+|δ|) := by
      change ‖(stripWeightGauge 0 δ P p).toContinuousLinearMap‖ ≤ _
      simpa only [zero_sub,abs_neg] using norm_stripWeightGauge_le 0 δ P p
    have hNormT : ‖T.toContinuousLinearMap‖ ≤ Real.exp |δ| := norm_stripWeightTargetGauge_le δ p
    calc
      ‖Q'‖ ≤ ‖G.symm.toContinuousLinearMap‖ * (‖Q‖ * ‖T.toContinuousLinearMap‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ (Real.exp |δ| * (1+|δ|)) * (‖Q‖ * Real.exp |δ|) := by gcongr
      _ = _ := by rw [show 2*|δ| = |δ|+|δ| by ring,Real.exp_add]; ring

/-- The central comparison is the exact stationary operator at the
chosen native weight transported by the smooth gauge. -/
theorem stationary_smoothWeightSplice_isInvertible
    (B : Bool → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : V →L[ℝ] V) (δ : ℝ)
    (hInv : (stripConstantPrincipal J δ (fun side _ ↦ B side) p).IsInvertible) :
    (stripJetOperator 0 (fun side _ ↦ B side) p (stripSmoothWeightSpliceSymbol (constantStripJetSymbol J) δ)).IsInvertible := by
  let P : PlaneField := fun side _ ↦ B side
  let A := constantStripJetSymbol J
  let G := stripWeightGauge δ 0 P p
  let T := stripWeightTargetGauge (V := V) δ p
  have hA : ∀ᵐ z ∂ν, ∀ v : V, A z (0,v,0) = v := by
    filter_upwards [constantStripJetSymbol_ae J] with z hz v
    simp only [A,hz,map_zero,add_zero]
  have hG := stripJetOperator_smoothWeightSplice_gauge P p A δ hA
  rw [stripJetOperator_constantStripJetSymbol] at hG
  obtain ⟨D,hD⟩ := hInv
  refine ⟨G.symm.trans (D.trans T),?_⟩
  apply ContinuousLinearMap.ext
  intro y
  have h := DFunLike.congr_fun hG (G.symm y)
  have he := DFunLike.congr_fun hD (G.symm y)
  change stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ) (G (G.symm y)) =
    T (stripConstantPrincipal J δ P p (G.symm y)) at h
  change T (D (G.symm y)) = stripJetOperator 0 P p (stripSmoothWeightSpliceSymbol A δ) y
  rw [G.apply_symm_apply] at h
  exact (congrArg T he).trans h.symm

theorem abs_stripWeightLogDerivative_sub_directional_le {δ s : ℝ} (hδ : 0 ≤ δ) (hs : s ≠ 0) :
    |stripWeightLogDerivative δ s - (if 0 ≤ s then δ else -δ)| ≤ δ/(|s|^2) := by
  let h := smoothHeight s
  have hPos : 0 < h := smoothHeight_pos s
  have hAbs : |s| ≤ h := abs_le_smoothHeight s
  have hA : 0 < |s| := abs_pos.mpr hs
  have hSq : h^2 = |s|^2+1 := by rw [sq_abs]; exact smoothHeight_sq s
  have hEq : 1-|s|/h = (h*(h+|s|))⁻¹ := by
    have hMul : (h-|s|)*(h+|s|) = 1 := by nlinarith only [hSq]
    field_simp
    nlinarith only [hMul]
  have hRead : |stripWeightLogDerivative δ s - (if 0 ≤ s then δ else -δ)| =
      δ*(1-|s|/h) := by
    have hSmall := (div_le_one hPos).2 hAbs
    unfold stripWeightLogDerivative
    change |δ * (s/h) - (if 0 ≤ s then δ else -δ)| = _
    by_cases hp : 0 ≤ s
    · rw [ite_eq_left hp,abs_of_nonneg hp] at *
      rw [abs_of_nonpos (by nlinarith only [mul_le_mul_of_nonneg_left hSmall hδ])]
      ring
    · rw [ite_eq_right hp,abs_of_neg (lt_of_not_ge hp)] at *
      have hRatio : s/h = -(-s/h) := by ring
      rw [hRatio,abs_of_nonneg (by nlinarith only [mul_le_mul_of_nonneg_left hSmall hδ])]
      ring
  rw [hRead,hEq,div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hδ
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  calc
    |s|^2 = |s| * |s| := sq _
    _ ≤ h*(h+|s|) := mul_le_mul hAbs (by linarith [hPos.le]) (abs_nonneg _) hPos.le

end JainFirst.Native.StripAnalysis
