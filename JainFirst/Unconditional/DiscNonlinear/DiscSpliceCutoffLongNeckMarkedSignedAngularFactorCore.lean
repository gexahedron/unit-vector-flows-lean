module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar

set_option autoImplicit false
set_option Elab.async false

/-- Literal angular fourth density at original node `node`, with the
original ray sign supplied as `s`. The pointwise weight retains
`|node + s * r * cos θ|`, with neither node nor angle frozen. -/
def nodeSignedDeltaAngularDensity (s node δ r θ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (4 * δ * |node + s * r * Real.cos θ|))

/-- The angular factor of the original longitudinal weight on the
physical half-angle. In the native caller `s = sideSign upper`. -/
def nodeSignedDeltaAngularFactor (s node δ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Ioo (0 : ℝ) Real.pi, nodeSignedDeltaAngularDensity s node δ r θ

private theorem nodeSignedDeltaAngularDensity_measurable (s node δ r : ℝ) :
    Measurable (nodeSignedDeltaAngularDensity s node δ r) := by
  have h : Continuous (fun θ : ℝ ↦ node + s * r * Real.cos θ) :=
    continuous_const.add (continuous_const.mul Real.continuous_cos)
  exact (Real.continuous_exp.comp (continuous_const.mul h.abs)).measurable.ennreal_ofReal

private theorem nodeSignedDeltaAngularFactor_le (s node δ r₁ r₂ : ℝ) (hs : |s| = 1) :
    nodeSignedDeltaAngularFactor s node δ r₂ ≤
      ENNReal.ofReal (Real.exp (4 * |δ| * |r₂ - r₁|)) *
        nodeSignedDeltaAngularFactor s node δ r₁ := by
  let J := Ioo (0 : ℝ) Real.pi
  let μ := (volume : Measure ℝ).restrict J
  let c := ENNReal.ofReal (Real.exp (4 * |δ| * |r₂ - r₁|))
  change (∫⁻ θ, nodeSignedDeltaAngularDensity s node δ r₂ θ ∂μ) ≤
    c * ∫⁻ θ, nodeSignedDeltaAngularDensity s node δ r₁ θ ∂μ
  calc
    _ ≤ ∫⁻ θ, c * nodeSignedDeltaAngularDensity s node δ r₁ θ ∂μ := by
      apply lintegral_mono
      intro θ
      let z₁ := node + s * r₁ * Real.cos θ
      let z₂ := node + s * r₂ * Real.cos θ
      have hz : z₂ - z₁ = s * (r₂ - r₁) * Real.cos θ := by
        dsimp only [z₁, z₂]
        ring
      have hDist : |z₂ - z₁| ≤ |r₂ - r₁| := by
        rw [hz, abs_mul, abs_mul, hs, one_mul]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg (r₂ - r₁))
      have hAbs : |(|z₂| - |z₁|)| ≤ |r₂ - r₁| :=
        (abs_abs_sub_abs_le_abs_sub z₂ z₁).trans hDist
      have hδ : δ * (|z₂| - |z₁|) ≤ |δ| * |r₂ - r₁| := calc
        _ ≤ |δ * (|z₂| - |z₁|)| := le_abs_self _
        _ = |δ| * |(|z₂| - |z₁|)| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hAbs (abs_nonneg δ)
      have hExp : 4 * δ * |z₂| ≤ 4 * |δ| * |r₂ - r₁| + 4 * δ * |z₁| := calc
        _ = 4 * (δ * (|z₂| - |z₁|)) + 4 * δ * |z₁| := by ring
        _ ≤ 4 * (|δ| * |r₂ - r₁|) + 4 * δ * |z₁| :=
          add_le_add (mul_le_mul_of_nonneg_left hδ (by norm_num : (0 : ℝ) ≤ 4)) le_rfl
        _ = _ := by ring
      change ENNReal.ofReal (Real.exp (4 * δ * |z₂|)) ≤
        ENNReal.ofReal (Real.exp (4 * |δ| * |r₂ - r₁|)) * ENNReal.ofReal (Real.exp (4 * δ * |z₁|))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hExp)
    _ = _ := lintegral_const_mul c (nodeSignedDeltaAngularDensity_measurable s node δ r₁)

/-- Two-sided comparison at an arbitrary original node and signed ray chart.
Neither ordering of radii implies a needed ordering of angular factors.
No division by an angular mass or restriction on the sign of delta is used. -/
theorem nodeSignedDeltaAngularFactor_compare (s node δ r₁ r₂ : ℝ) (hs : |s| = 1) :
    let k := ENNReal.ofReal (Real.exp (4 * |δ| * |r₂ - r₁|))
    nodeSignedDeltaAngularFactor s node δ r₂ ≤ k * nodeSignedDeltaAngularFactor s node δ r₁ ∧
      nodeSignedDeltaAngularFactor s node δ r₁ ≤ k * nodeSignedDeltaAngularFactor s node δ r₂ := by
  change nodeSignedDeltaAngularFactor s node δ r₂ ≤
      ENNReal.ofReal (Real.exp (4 * |δ| * |r₂ - r₁|)) * nodeSignedDeltaAngularFactor s node δ r₁ ∧
    nodeSignedDeltaAngularFactor s node δ r₁ ≤
      ENNReal.ofReal (Real.exp (4 * |δ| * |r₂ - r₁|)) * nodeSignedDeltaAngularFactor s node δ r₂
  refine ⟨nodeSignedDeltaAngularFactor_le s node δ r₁ r₂ hs, ?_⟩
  rw [abs_sub_comm r₂ r₁]
  exact nodeSignedDeltaAngularFactor_le s node δ r₂ r₁ hs

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.nodeSignedDeltaAngularFactor_compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ExtendedMarkedPolar.nodeSignedDeltaAngularFactor_compare
