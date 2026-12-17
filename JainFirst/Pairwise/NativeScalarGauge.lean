module

public import JainFirst.Native.StripAnalysis.ScalarStripOperator
public import JainFirst.Pairwise.ScalarGaugeCompletion

@[expose] public section

/-!
# Completed gauge conjugacy for the actual named native scalar strip operator

The source and core identifications below are definitional. Equality of the
named operators is proved by their almost-everywhere formulas, so it remains
valid for the native coefficient selected using `Classical.choose`.
-/

noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Simplification14

open JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Simplification13

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem native_stripJet_eq_weightedRawJet (δ : ℝ) (u : GaugePoint → ℂ) :
    stripJet δ u = weightedRawJet δ u := rfl

theorem native_stripCore_eq_boundaryCore (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ ℂ) (p : ℝ≥0∞) :
    stripCore δ P p = boundaryCore δ P p := rfl

theorem native_stripW1p_eq_closedSpan (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ ℂ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ P p = (Submodule.span ℝ (boundaryCore δ P p)).topologicalClosure := rfl

/-- This is the previously missing equality with the actual native named operator.
It is a proof about its selected coefficient, not a replacement definition. -/
theorem native_scalarStripOperator_eq_completedCR (c : ℝ →ᵇ ℝ)
    (hc : MemLp (crCoefficient c) ∞ gaugeStripMeasure)
    (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    scalarStripOperator c δ p = completedCR c hc δ scalarStripRealPlanes p := by
  apply ContinuousLinearMap.ext
  intro x
  change (scalarStripOperator c δ p x : Lp ℂ p gaugeStripMeasure) =
    (completedCR c hc δ scalarStripRealPlanes p x : Lp ℂ p gaugeStripMeasure)
  apply Lp.ext
  filter_upwards [scalarStripOperator_ae c δ p x,
    completedCR_ae c hc δ scalarStripRealPlanes p x] with z hnative hnew
  simp only [scalarCRJet] at hnew
  simp only [Complex.real_smul] at hnative
  exact hnative.trans hnew.symm

/-- The actual tanh coefficient in the bounded-continuous native coefficient type. -/
def balancedPotentialBCF (a : ℝ) (ha : 0 ≤ a) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (balancedPotential a)
    (balancedPotential_continuous a) a
    (fun s ↦ by simpa only [Real.norm_eq_abs] using balancedPotential_bound ha s)

@[simp] theorem balancedPotentialBCF_apply (a : ℝ) (ha : 0 ≤ a) (s : ℝ) :
    balancedPotentialBCF a ha s = a * Real.tanh (a * s) := rfl

/-- The proved raw-jet gauge on the actual native completed source. -/
def nativeCrossingGaugeEquiv {q : ℝ →ᵇ ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ scalarStripRealPlanes p ≃L[ℝ] StripW1p δ scalarStripRealPlanes p :=
  crossingGaugeCompletedEquiv ha hq hb hl hr δ scalarStripRealPlanes p

/-- Exact conjugacy of the actual named native operators on the native completion. -/
theorem native_crossingGauge_conjugacy {q : ℝ →ᵇ ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (scalarStripOperator (balancedPotentialBCF a ha) δ p).comp
        (nativeCrossingGaugeEquiv ha hq hb hl hr δ p).toContinuousLinearMap =
      (crossingGaugeTargetEquiv ha hq hb hl hr p).toContinuousLinearMap.comp
        (scalarStripOperator q δ p) := by
  rw [native_scalarStripOperator_eq_completedCR (balancedPotentialBCF a ha)
      (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _),
    native_scalarStripOperator_eq_completedCR q (crCoefficient_memLp hq.continuous hb _)]
  exact crossingGauge_completed_conjugacy ha hq hb hl hr δ scalarStripRealPlanes p

theorem native_crossingGauge_surjective_iff {q : ℝ →ᵇ ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Surjective (scalarStripOperator (balancedPotentialBCF a ha) δ p) ↔
      Surjective (scalarStripOperator q δ p) := by
  rw [native_scalarStripOperator_eq_completedCR (balancedPotentialBCF a ha)
      (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _),
    native_scalarStripOperator_eq_completedCR q (crCoefficient_memLp hq.continuous hb _)]
  exact crossingGauge_completed_surjective_iff ha hq hb hl hr δ scalarStripRealPlanes p

theorem native_crossingGauge_fredholm_index {q : ℝ →ᵇ ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ (q : ℝ → ℝ)) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hD : (scalarStripOperator q δ p).IsFredholm) :
    (scalarStripOperator (balancedPotentialBCF a ha) δ p).IsFredholm ∧
      (scalarStripOperator (balancedPotentialBCF a ha) δ p).index =
        (scalarStripOperator q δ p).index := by
  exact fredholm_index_of_exact_equivalences
    (nativeCrossingGaugeEquiv ha hq hb hl hr δ p)
    (crossingGaugeTargetEquiv ha hq hb hl hr p) _ _
    (native_crossingGauge_conjugacy ha hq hb hl hr δ p) hD

end JainFirst.Simplification14
