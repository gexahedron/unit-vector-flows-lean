module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPointSlice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips

/-!
# A compactly supported averaged slice in native strip coordinates

The actual continuous reader takes the same completed orbit as input.
An interior nonzero value gives a smooth compact test with positive
pairing, then the dual vector is rescaled to normalize the orbit.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_compact_mul (β : Point → ℝ) (hc : HasCompactSupport β)
    (g : Point → ℝ) : HasCompactSupport (fun z ↦ β z * g z) :=
  hc.of_isClosed_subset isClosed_closure tsupport_mul_subset_left

/-- The scalar integral against one compactly supported continuous weight
is a bounded functional of the continuous representative. -/
@[expose] def averagedValueFunctional (β : Point → ℝ) (hβ : Continuous β) (hc : HasCompactSupport β)
    (ℓ : E →L[ℝ] ℝ) : (Point →ᵇ E) →L[ℝ] ℝ := by
  let f (b : Point →ᵇ E) := fun z ↦ β z * ℓ (b z)
  have hInt (b : Point →ᵇ E) : Integrable (f b) volume :=
    (hβ.mul (ℓ.continuous.comp b.continuous)).integrable_of_hasCompactSupport
      (hc.of_isClosed_subset isClosed_closure tsupport_mul_subset_left)
  let L : (Point →ᵇ E) →ₗ[ℝ] ℝ :=
    { toFun := fun b ↦ ∫ z, f b z
      map_add' := fun a b ↦ by
        change (∫ z, β z * ℓ ((a + b) z)) = (∫ z, f a z) + ∫ z, f b z
        simp only [add_apply, map_add, mul_add]
        exact integral_add (hInt a) (hInt b)
      map_smul' := fun r b ↦ by
        change (∫ z, β z * ℓ ((r • b) z)) = r * ∫ z, f b z
        simp only [smul_apply, map_smul, smul_eq_mul]
        simp_rw [mul_left_comm (β _) r]
        exact integral_const_mul r (f b) }
  refine L.mkContinuous (‖ℓ‖ * ∫ z, |β z|) fun b ↦ ?_
  have hβabs : Integrable (fun z ↦ |β z|) volume := by
    simpa only [Real.norm_eq_abs] using (hβ.integrable_of_hasCompactSupport hc).norm
  change ‖∫ z, f b z‖ ≤ (‖ℓ‖ * ∫ z, |β z|) * ‖b‖
  calc
    _ ≤ ∫ z, |β z| * (‖ℓ‖ * ‖b‖) := by
      apply norm_integral_le_of_norm_le (hβabs.mul_const _)
      apply ae_of_all
      intro z
      rw [show ‖f b z‖ = |β z| * ‖ℓ (b z)‖ by rw [show f b z = β z * ℓ (b z) from rfl,
        norm_mul, Real.norm_eq_abs (β z)]]
      exact mul_le_mul_of_nonneg_left ((ℓ.le_opNorm (b z)).trans
        (mul_le_mul_of_nonneg_left (b.norm_coe_le_norm z) (norm_nonneg _))) (abs_nonneg _)
    _ = _ := by
      rw [integral_mul_const]
      ring

@[simp] theorem averagedValueFunctional_apply (β : Point → ℝ) (hβ : Continuous β)
    (hc : HasCompactSupport β) (ℓ : E →L[ℝ] ℝ) (b : Point →ᵇ E) :
    averagedValueFunctional β hβ hc ℓ b = ∫ z, β z * ℓ (b z) := rfl

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [CompleteSpace E]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "W" => StripW1p δ planes 4

/-- A compact nonnegative smooth test and a fibre dual vector give an
exact normalization of any nonzero vector in the original completion. -/
theorem exists_normalized_averagedSlice (T : SpatialStripTube I (M := M) δ planes)
    (hδ : 0 ≤ δ) {orbit : W} (hOrbit : orbit ≠ 0) :
    ∃ (β : Point → ℝ) (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β)
      (ℓ : E →L[ℝ] ℝ),
      tsupport β ⊆ openStrip ∧ (∀ z, 0 ≤ β z) ∧
      ((averagedValueFunctional β hβ.continuous hc ℓ).comp T.fullBoundedValue) orbit = 1 := by
  obtain ⟨z, hz, ℓ, hℓ⟩ := T.exists_normalized_pointEvaluation hδ hOrbit
  let g := fun w ↦ ℓ (T.fullBoundedValue orbit w)
  have hg : Continuous g := ℓ.continuous.comp (T.fullBoundedValue orbit).continuous
  let U := openStrip ∩ {w | 0 < g w}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt continuous_const hg)
  have hU0 : z ∈ U := by
    refine ⟨hz, ?_⟩
    change 0 < ℓ (T.fullBoundedValue orbit z)
    rw [hℓ]
    exact zero_lt_one
  obtain ⟨β, hβU, hβc, hβ, hβrange, hβz⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hU0)
  let m : ℝ := ∫ w, β w * g w
  have hβnn (w : Point) : 0 ≤ β w := (hβrange (mem_range_self w)).1
  have hm : 0 < m := by
    refine (hβ.continuous.mul hg).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (continuous_compact_mul β hβc g) (x := z) ?_ ?_
    · intro w
      by_cases hw : w ∈ tsupport β
      · exact mul_nonneg (hβnn w) (hβU hw).2.le
      · change 0 ≤ β w * g w
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    · change β z * ℓ (T.fullBoundedValue orbit z) ≠ 0
      rw [hβz, hℓ, one_mul]
      exact one_ne_zero
  refine ⟨β, hβ, hβc, m⁻¹ • ℓ, hβU.trans inter_subset_left, hβnn, ?_⟩
  change averagedValueFunctional β hβ.continuous hβc (m⁻¹ • ℓ) (T.fullBoundedValue orbit) = 1
  rw [averagedValueFunctional_apply]
  simp only [smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (β _) (m⁻¹)]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hm.ne'

end JainFirst.NativeInterface.V2.SpatialStripTube

