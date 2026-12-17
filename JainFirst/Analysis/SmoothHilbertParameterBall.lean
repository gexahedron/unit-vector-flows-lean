module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth bounded Hilbert parameters with all coordinate directions

The exponentially decaying diagonal takes square-summable sequences to
absolutely summable sequences, retaining every finitely supported coordinate
direction. A smooth global ball parametrization permits a uniformly small
compatible Cayley coefficient while keeping every differential direction.
-/

public noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff ENNReal

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The parameter is a complete separable Hilbert sequence space. -/
abbrev HilbertParameters := lp (fun _ : ℕ ↦ ℝ) 2

local notation "L1" => lp (fun _ : ℕ ↦ ℝ) 1

private theorem summable_halfWeight : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem summable_weightedParameterNorm (a : HilbertParameters) :
    Summable (fun n : ℕ ↦ ‖(1 / 2 : ℝ) ^ n * a n‖) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_ (summable_halfWeight.mul_right ‖a‖)
  intro i
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ i)]
  gcongr
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) a i

/-- A decaying diagonal into the actual sequence carrier of the existing
weighted synthesis. -/
def hilbertParameterDiagonal : HilbertParameters →L[ℝ] L1 := by
  let L : HilbertParameters →ₗ[ℝ] L1 :=
    { toFun := fun a ↦ ⟨fun n ↦ (1 / 2 : ℝ) ^ n * a n, by
        apply (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).2
        simpa only [ENNReal.toReal_one, Real.rpow_one] using summable_weightedParameterNorm a⟩
      map_add' := by
        intro a b
        apply lp.ext
        funext n
        change (1 / 2 : ℝ) ^ n * (a n + b n) = _ + _
        exact mul_add ..
      map_smul' := by
        intro r a
        apply lp.ext
        funext n
        change (1 / 2 : ℝ) ^ n * (r * a n) = r * ((1 / 2 : ℝ) ^ n * a n)
        ring }
  refine L.mkContinuous (∑' n : ℕ, (1 / 2 : ℝ) ^ n) (fun a ↦ ?_)
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, one_div, inv_one, Real.rpow_one]
  rw [← tsum_mul_right]
  have he (n : ℕ) : (L a) n = (1 / 2 : ℝ) ^ n * a n := rfl
  simp_rw [he, ← one_div]
  apply Summable.tsum_le_tsum _ (summable_weightedParameterNorm a) (summable_halfWeight.mul_right ‖a‖)
  intro n
  change ‖(1 / 2 : ℝ) ^ n * a n‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) ^ n)]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) a n) (by positivity)

@[simp] theorem hilbertParameterDiagonal_apply (a : HilbertParameters) (n : ℕ) :
    hilbertParameterDiagonal a n = (1 / 2 : ℝ) ^ n * a n := by
  unfold hilbertParameterDiagonal
  rw [LinearMap.mkContinuous_apply]
  rfl

/-- No coordinate direction of the original sequence space is lost. -/
theorem hilbertParameterDiagonal_single (n : ℕ) (r : ℝ) :
    hilbertParameterDiagonal (lp.single 2 n (((1 / 2 : ℝ) ^ n)⁻¹ * r)) = lp.single 1 n r := by
  apply lp.ext
  funext i
  rw [hilbertParameterDiagonal_apply]
  by_cases h : i = n
  · subst i
    rw [lp.single_apply_self, lp.single_apply_self, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero]

section Ball

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- The smooth parametrization of the small open Hilbert ball loses no
parameter direction at any point. -/
theorem surjective_fderiv_univBall {r : ℝ} (hr : 0 < r) (a : P) :
    Surjective (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : P) r) a) := by
  let e := OpenPartialHomeomorph.univBall (0 : P) r
  have hSource : e.source = univ := OpenPartialHomeomorph.univBall_source ..
  have hTarget : e.target = ball (0 : P) r := OpenPartialHomeomorph.univBall_target _ hr
  have ha : a ∈ e.source := by rw [hSource]; exact mem_univ _
  have he := e.map_source ha
  have hSmooth : ContDiff ℝ 1 e := OpenPartialHomeomorph.contDiff_univBall
  have hD₁ : DifferentiableAt ℝ e (e.symm (e a)) := (hSmooth.contDiffAt).differentiableAt one_ne_zero
  have hD₂ : DifferentiableAt ℝ e.symm (e a) :=
    ((OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : P)) (r := r) (n := 1)).contDiffAt
      ((by rw [← hTarget]; exact e.open_target.mem_nhds he) : ball (0 : P) r ∈ 𝓝 (e a))).differentiableAt one_ne_zero
  have hc : e ∘ e.symm =ᶠ[𝓝 (e a)] id :=
    eventually_of_mem (e.open_target.mem_nhds he) (fun _ h ↦ e.right_inv h)
  have h := hD₁.hasFDerivAt.comp (e a) hD₂.hasFDerivAt
  rw [e.left_inv ha] at h
  have hOp := h.unique ((hasFDerivAt_id (e a)).congr_of_eventuallyEq hc)
  intro y
  exact ⟨fderiv ℝ e.symm (e a) y, DFunLike.congr_fun hOp y⟩

end Ball

end JainFirst.Analysis
