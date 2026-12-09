module

public import JainFirst.Native.BlockF2FibreFieldTransport
public import JainFirst.Native.StripAnalysis.Rellich
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Exact cutoff commutators retain only the weighted value slot. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- The scalar cutoff contributes only its two directional derivatives,
applied to the unchanged value of the uncut fibre field. -/
theorem stripFibreJetField_scalar_cutoff
    (χ : Point → ℝ) (C : Point → Endomorphism) {q : Point}
    (hχ : DifferentiableAt ℝ χ q) (hC : DifferentiableAt ℝ C q) (j : Jet) :
    stripFibreJetField (fun z ↦ χ z • C z) q j =
      χ q • stripFibreJetField C q j +
        (0, (fderiv ℝ χ q (1, 0)) • C q j.1,
          (fderiv ℝ χ q (0, 1)) • C q j.1) := by
  have hfd := (hχ.hasFDerivAt.smul hC.hasFDerivAt).fderiv
  change fderiv ℝ (fun z ↦ χ z • C z) q = _ at hfd
  rw [stripFibreJetField_apply, stripFibreJetField_apply, hfd]
  simp only [smul_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, Prod.smul_mk, Prod.mk_add_mk]
  apply Prod.ext
  · simp only [add_zero]
  · apply Prod.ext <;> simp only [smul_add] <;> abel

/-- When the uncut native jet intertwines exactly, the localized model
commutator is a zeroth-order term supported where the scalar cutoff changes. -/
theorem stripJet_scalar_cutoff_commutator
    (χ : Point → ℝ) (C : Point → Endomorphism) {q : Point}
    (hχ : DifferentiableAt ℝ χ q) (hC : DifferentiableAt ℝ C q)
    (L N : Jet →L[ℝ] V) (J B T : Endomorphism)
    (hL : ∀ j : Jet, L j = j.2.1 + J j.2.2 + B j.1)
    (hExact : ∀ j : Jet, L (stripFibreJetField C q j) = T (N j))
    (j : Jet) :
    L (stripFibreJetField (fun z ↦ χ z • C z) q j) - χ q • T (N j) =
      (fderiv ℝ χ q (1, 0)) • C q j.1 +
        J ((fderiv ℝ χ q (0, 1)) • C q j.1) := by
  rw [stripFibreJetField_scalar_cutoff χ C hχ hC, map_add, map_smul, hExact, hL]
  simp only [map_zero, add_zero]
  abel

variable [FiniteDimensional ℝ V]

/-- A bounded coefficient with bounded longitudinal support gives a compact
value error on the original weighted strip completion. -/
theorem isCompactOperator_stripGrowingValue_mul_of_boundedSupport
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (a : Lp (V →L[ℝ] W) ∞ μ) (R B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ᵐ q ∂μ, ‖a q‖ ≤ B)
    (hZero : ∀ᵐ q ∂μ, R < |q.1| → a q = 0) :
    IsCompactOperator ((Lp.operatorMultiplication p a).comp
      (stripGrowingValueL δ planes p)) := by
  apply isCompactOperator_stripGrowingValue_mul_of_exp_decay δ hδ planes hp a
    (C := B * Real.exp R) (κ := 1) (by positivity) one_pos
  filter_upwards [hBound, hZero] with q hb hz
  by_cases hq : R < |q.1|
  · rw [hz hq, norm_zero]
    positivity
  · have he : 1 ≤ Real.exp R * Real.exp (-1 * |q.1|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [le_of_not_gt hq])
    calc
      ‖a q‖ ≤ B := hb
      _ ≤ B * (Real.exp R * Real.exp (-1 * |q.1|)) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he hB
      _ = _ := (mul_assoc _ _ _).symm

end JainFirst.Native.StripAnalysis
