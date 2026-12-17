module

public import JainFirst.Native.StripAnalysis.JetOperator
public import JainFirst.Native.StripAnalysis.Rellich

/-!
# Compact zeroth-order perturbations of the literal native operator

This reduces Fredholmness and index comparisons to the principal reference
without changing the growing weight or the completed moving boundary planes.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal NNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- Two completed native operators with identical principal parts and a decaying
difference of zeroth-order coefficients differ by a compact operator. -/
theorem isCompactOperator_stripJetOperator_sub_of_exp_decay
    (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (M N : Lp (V × V × V →L[ℝ]
      V) ∞ μ)
    (a : Lp (V →L[ℝ] V) ∞ μ) {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (hcoeff : ∀ᵐ z ∂μ, M z - N z = (a z).comp
      (ContinuousLinearMap.fst ℝ V (V × V)))
    (hdecay : ∀ᵐ z ∂μ, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    IsCompactOperator (fun v : StripW1p δ planes p ↦
      (stripJetOperator δ planes p M - stripJetOperator δ planes p N) v) := by
  have heq : stripJetOperator δ planes p M - stripJetOperator δ planes p N =
      (Lp.operatorMultiplication p a).comp (stripGrowingValueL δ planes p) := by
    ext1 v
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (stripJetOperator δ planes p M v)
        (stripJetOperator δ planes p N v),
      stripJetOperator_ae δ planes p M v, stripJetOperator_ae δ planes p N v,
      Lp.operatorMultiplication_ae a (stripGrowingValueL δ planes p v),
      stripGrowingValueL_ae δ planes p v, hcoeff] with z hsub hM hN ha hv hc
    change (stripJetOperator δ planes p M v - stripJetOperator δ planes p N v) z =
      Lp.operatorMultiplication p a (stripGrowingValueL δ planes p v) z
    rw [hsub]
    simp only [Pi.sub_apply, hM, hN, ha, hv]
    exact DFunLike.congr_fun hc (v.val z)
  rw [heq]
  exact isCompactOperator_stripGrowingValue_mul_of_exp_decay δ hδ planes hp a hC hκ hdecay

/-- A decaying change of the zeroth-order term preserves the Fredholm index
of the completed native operator once its principal reference is Fredholm. -/
theorem fredholm_index_stripJetOperator_of_exp_decay
    (δ : ℝ) (hδ : 0 ≤ δ) (planes : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (M N : Lp (V × V × V →L[ℝ]
      V) ∞ μ)
    (a : Lp (V →L[ℝ] V) ∞ μ) {C κ : ℝ}
    (hC : 0 ≤ C) (hκ : 0 < κ)
    (hcoeff : ∀ᵐ z ∂μ, M z - N z = (a z).comp
      (ContinuousLinearMap.fst ℝ V (V × V)))
    (hdecay : ∀ᵐ z ∂μ, ‖a z‖ ≤ C * Real.exp (-κ * |z.1|))
    (hN : (stripJetOperator δ planes p N).IsFredholm) :
    (stripJetOperator δ planes p M).IsFredholm ∧
      (stripJetOperator δ planes p M).index = (stripJetOperator δ planes p N).index := by
  let : CompleteSpace (StripW1p δ planes p) := Submodule.topologicalClosure.completeSpace _
  let A := stripJetOperator δ planes p M
  let B := stripJetOperator δ planes p N
  have hcompact := isCompactOperator_stripJetOperator_sub_of_exp_decay
    δ hδ planes hp M N a hC hκ hcoeff hdecay
  change IsCompactOperator (⇑(A - B)) at hcompact
  change A.IsFredholm ∧ A.index = B.index
  have hsum : B + (A - B) = A := by abel
  rw [← hsum]
  exact ⟨hN.add_of_isCompactOperator hcompact,
    ContinuousLinearMap.index_add_of_isCompactOperator hN hcompact⟩

end JainFirst.Native.StripAnalysis
