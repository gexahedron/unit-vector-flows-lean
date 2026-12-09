module

public import TauCeti.Analysis.Calculus.Hadamard
import all TauCeti.Analysis.Calculus.Hadamard
public import Mathlib.Analysis.Calculus.ParametricIntegral
import all Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Basic

/-!
# Local smooth factorization of the nonlinear zeroth-order term

Tau Ceti's averaged derivative gives the coefficient of a displacement.
Here its parameter dependence is proved on an actual open product domain,
so the geometric coefficients need no smooth extension away from the tube.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {Z V Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The maintained Hadamard factor in the displacement variable. -/
def fiberHadamardFactor (F : Z × V → Y) (av : Z × V) : V →L[ℝ] Y :=
  hadamardFactor (fun v ↦ F (av.1, v)) 0 av.2

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Y] in
theorem fiberHadamardFactor_eq_integral (F : Z × V → Y) (av : Z × V) :
    fiberHadamardFactor F av =
      ∫ t in Icc (0 : ℝ) 1, fderiv ℝ (fun v ↦ F (av.1, v)) (t • av.2) := by
  rw [fiberHadamardFactor, hadamardFactor_eq_integral_Icc]
  simp only [sub_zero, zero_add]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
@[simp]
theorem fiberHadamardFactor_zero (F : Z × V → Y) (a : Z) :
    fiberHadamardFactor F (a, 0) = fderiv ℝ (fun v ↦ F (a, v)) 0 := by
  exact hadamardFactor_self _ _

omit [CompleteSpace Y] in
/-- Smoothness on the genuine open domain, using mathlib's local parametric integral. -/
theorem contDiffOn_fiberHadamardFactor {F : Z × V → Y} {U : Set Z} {W : Set V}
    (hU : IsOpen U) (hW : IsOpen W) (hc : Convex ℝ W) (h0 : (0 : V) ∈ W)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ W)) :
    ContDiffOn ℝ ∞ (fiberHadamardFactor F) (U ×ˢ W) := by
  have huncurry : (Function.uncurry fun a v ↦ F (a, v)) = F := by
    funext av
    rcases av with ⟨a, v⟩
    rfl
  have hD : ContDiffOn ℝ ∞ (fun av : Z × V ↦ fderiv ℝ (fun v ↦ F (av.1, v)) av.2)
      (U ×ˢ W) := ContDiffOn.fderiv_right (𝕜 := ℝ) (n := ∞)
        (f := fun a v ↦ F (a, v)) (s := U) hW (by simpa only [huncurry, ENat.coe_top_add_one] using hF)
  have hshape : ContDiff ℝ ∞ (fun q : (Z × V) × ℝ ↦ (q.1.1, q.2 • q.1.2)) := by
    fun_prop
  have hI : ContDiffOn ℝ ∞
      (fun q : (Z × V) × ℝ ↦ fderiv ℝ (fun v ↦ F (q.1.1, v)) (q.2 • q.1.2))
      ((U ×ˢ W) ×ˢ Icc (0 : ℝ) 1) :=
    hD.comp hshape.contDiffOn (fun _ hq ↦ ⟨hq.1.1, hc.smul_mem_of_zero_mem h0 hq.1.2 hq.2⟩)
  have h := ContDiffOn.parametric_integral (𝕜 := ℝ) (n := (⊤ : ℕ∞))
    (f := fun av : Z × V ↦ fun t : ℝ ↦ fderiv ℝ (fun v ↦ F (av.1, v)) (t • av.2))
    (μ := (volume : Measure ℝ))
    (hU.prod hW) isCompact_Icc (Subset.rfl : Icc (0 : ℝ) 1 ⊆ Icc 0 1) hI (by simp)
  exact h.congr (fun av _ ↦ fiberHadamardFactor_eq_integral F av)

/-- Exact local factorization; the base value need not vanish. -/
theorem sub_eq_fiberHadamardFactor_apply {F : Z × V → Y} {U : Set Z} {W : Set V}
    (hW : IsOpen W) (hc : Convex ℝ W) (h0 : (0 : V) ∈ W)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ W)) {a : Z} (ha : a ∈ U) {v : V} (hv : v ∈ W) :
    F (a, v) - F (a, 0) = fiberHadamardFactor F (a, v) v := by
  have hf : ContDiffOn ℝ ∞ (fun w : V ↦ F (a, w)) W :=
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hw ↦ ⟨ha, hw⟩)
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (n := 0) (f := fun w : V ↦ F (a, w)) (x := (0 : V)) (y := v)
    (fun t ht ↦ (hf.contDiffAt (hW.mem_nhds
      (by simpa using hc.smul_mem_of_zero_mem h0 hv ht))).of_le (by simp))
  have hD : ContinuousOn (fun w : V ↦ fderiv ℝ (fun v ↦ F (a, v)) w) W :=
    (hf.fderiv_of_isOpen (m := 0) hW (by simp)).continuousOn
  have hInt : IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ (fun w ↦ F (a, w)) (t • v))
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact hD.comp (by fun_prop) (fun _ ht ↦ hc.smul_mem_of_zero_mem h0 hv
      (by simpa only [uIcc_of_le zero_le_one] using ht))
  rw [fiberHadamardFactor, hadamardFactor, segmentAverage]
  simp only [sub_zero, zero_add, one_smul]
  rw [ContinuousLinearMap.intervalIntegral_apply hInt v]
  simpa [sub_eq_iff_eq_add, add_comm] using hTaylor

/-- A vanishing nonlinear residual is exactly a smooth matrix times the displacement. -/
theorem eq_fiberHadamardFactor_apply {F : Z × V → Y} {U : Set Z} {W : Set V}
    (hW : IsOpen W) (hc : Convex ℝ W) (h0 : (0 : V) ∈ W)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ W)) {a : Z} (ha : a ∈ U) {v : V} (hv : v ∈ W)
    (hzero : F (a, 0) = 0) : F (a, v) = fiberHadamardFactor F (a, v) v := by
  simpa only [hzero, sub_zero] using sub_eq_fiberHadamardFactor_apply hW hc h0 hF ha hv

end JainFirst.Analysis
