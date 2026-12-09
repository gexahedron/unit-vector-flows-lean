module

public import JainFirst.Floer.V4.PinnedRegularity
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import all JainFirst.Floer.V4.PinnedRegularity
import all JainFirst.Floer.V4.PinnedEnds

/-!
# Pinned weights under translation of strip length

Moving the origin of a strip coordinate by `a` changes the prescribed growing weight
by a factor between `exp (-δ |a|)` and `exp (δ |a|)`, at both ends. Weighted integrability
is unchanged, and the same uniform two-sided bounds hold for the actual `L⁴` norm.
The exponent is the original chordwise `δ`; no new end weight is selected.

This proves the weight part of coordinate-translation invariance. Bounded nonlinear
coordinate maps, geometric tangent readings and their source/target comparisons remain
separate obligations in `RealizesPinned`.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Floer.V4

/-- Shifting strip length changes the growing multiplier by at most a fixed factor.
The estimate uses `|s|` and hence applies equally at input and output ends. -/
theorem sobolevEndMultiplier_shift_le (δ a : ℝ) (hδ : 0 ≤ δ) (p : ℝ × ℝ) :
    sobolevEndMultiplier δ (p.1 + a, p.2) ≤
      Real.exp (δ * |a|) * sobolevEndMultiplier δ p := by
  rw [sobolevEndMultiplier, sobolevEndMultiplier, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [abs_add_le p.1 a]

/-- The reverse multiplier bound supplies the positive lower norm comparison. -/
theorem sobolevEndMultiplier_le_shift (δ a : ℝ) (hδ : 0 ≤ δ) (p : ℝ × ℝ) :
    sobolevEndMultiplier δ p ≤
      Real.exp (δ * |a|) * sobolevEndMultiplier δ (p.1 + a, p.2) := by
  rw [sobolevEndMultiplier, sobolevEndMultiplier, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have habs : |p.1| ≤ |p.1 + a| + |a| := by
    simpa only [add_sub_cancel_right] using abs_sub (p.1 + a) a
  nlinarith

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_weight_shift_le (δ a : ℝ) (hδ : 0 ≤ δ)
    (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    ‖sobolevEndMultiplier δ (p.1 + a, p.2) • f p‖ ≤
      Real.exp (δ * |a|) * ‖sobolevEndMultiplier δ p • f p‖ := by
  simpa only [norm_smul, Real.norm_of_nonneg (sobolevEndMultiplier_pos δ _).le,
    mul_assoc] using
    mul_le_mul_of_nonneg_right (sobolevEndMultiplier_shift_le δ a hδ p) (norm_nonneg (f p))

private theorem norm_weight_le_shift (δ a : ℝ) (hδ : 0 ≤ δ)
    (f : ℝ × ℝ → F) (p : ℝ × ℝ) :
    ‖sobolevEndMultiplier δ p • f p‖ ≤
      Real.exp (δ * |a|) * ‖sobolevEndMultiplier δ (p.1 + a, p.2) • f p‖ := by
  simpa only [norm_smul, Real.norm_of_nonneg (sobolevEndMultiplier_pos δ _).le,
    mul_assoc] using
    mul_le_mul_of_nonneg_right (sobolevEndMultiplier_le_shift δ a hδ p) (norm_nonneg (f p))

/-- Weighted integrability is independent of the origin of strip length, on any
fixed observation measure. This includes measures restricted to either end region. -/
theorem memLp_shifted_sobolevEndMultiplier_iff {μ : Measure (ℝ × ℝ)}
    (δ a : ℝ) (hδ : 0 ≤ δ) {f : ℝ × ℝ → F} (hf : AEStronglyMeasurable f μ)
    (p : ℝ≥0∞) :
    MemLp (fun z ↦ sobolevEndMultiplier δ (z.1 + a, z.2) • f z) p μ ↔
      MemLp (fun z ↦ sobolevEndMultiplier δ z • f z) p μ := by
  have hw : Continuous (fun z : ℝ × ℝ ↦ sobolevEndMultiplier δ z) := by
    unfold sobolevEndMultiplier
    fun_prop
  have hws : Continuous (fun z : ℝ × ℝ ↦ sobolevEndMultiplier δ (z.1 + a, z.2)) := by
    unfold sobolevEndMultiplier
    fun_prop
  have hC := (Real.exp_pos (δ * |a|)).le
  constructor
  · intro h
    apply (h.const_smul (Real.exp (δ * |a|))).of_le (hw.aestronglyMeasurable.smul hf)
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa only [Pi.smul_apply, Pi.smul_apply', norm_smul, Real.norm_of_nonneg hC]
        using norm_weight_le_shift δ a hδ f z
  · intro h
    apply (h.const_smul (Real.exp (δ * |a|))).of_le (hws.aestronglyMeasurable.smul hf)
    exact Filter.Eventually.of_forall fun z ↦ by
      simpa only [Pi.smul_apply, Pi.smul_apply', norm_smul, Real.norm_of_nonneg hC]
        using norm_weight_shift_le δ a hδ f z

omit [NormedSpace ℝ F] in
private theorem toReal_eLpNorm_le_mul_of_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f g : α → F}
    (hf : MemLp f p μ) (hg : MemLp g p μ) {C : ℝ}
    (hbound : ∀ z, ‖f z‖ ≤ C * ‖g z‖) :
    (eLpNorm f p μ).toReal ≤ C * (eLpNorm g p μ).toReal := by
  have hnorm : ‖hf.toLp f‖ ≤ C * ‖hg.toLp g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hf hg
    simpa only [hf, hg] using hbound z
  simpa only [Lp.norm_toLp] using hnorm

/-- The actual pinned `L⁴` norm has positive uniform comparison constants after
changing length origin. This applies separately to values and derivative readings. -/
theorem pinnedWeightedNorm_lengthOrigin_bounds (δ a : ℝ) (hδ : 0 ≤ δ)
    (f : ℝ × ℝ → F) (S : Set (ℝ × ℝ))
    (hf : AEStronglyMeasurable f (volume.restrict S))
    (hmem : MemLp (fun z ↦ sobolevEndMultiplier δ z • f z) 4 (volume.restrict S)) :
    let N := (eLpNorm (fun z ↦ sobolevEndMultiplier δ (z.1 + a, z.2) • f z)
      4 (volume.restrict S)).toReal
    N ≤ Real.exp (δ * |a|) * pinnedWeightedNorm δ f S ∧
      pinnedWeightedNorm δ f S ≤ Real.exp (δ * |a|) * N := by
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hshift := (memLp_shifted_sobolevEndMultiplier_iff δ a hδ hf 4).2 hmem
  exact ⟨toReal_eLpNorm_le_mul_of_bound hshift hmem (norm_weight_shift_le δ a hδ f),
    toReal_eLpNorm_le_mul_of_bound hmem hshift (norm_weight_le_shift δ a hδ f)⟩

end JainFirst.Floer.V4
