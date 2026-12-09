module

public import JainFirst.Native.NativeDiscFacePreglueCutoff
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two physical clocks of the original disc insertion, observed at a
fixed physical point of the base insertion. No target chart is chosen. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace JainFirst.NativeDiscFacePreglue

set_option autoImplicit false

/-- Sign of the node-change column: upper +1, lower -1. -/
def discClockNodeSign (upper : Bool) : ℝ := if upper then 1 else -1

/-- Hold the physical sampling point of the base insertion fixed. -/
theorem sideCoordinate_rescaledPoint_clock
    (upper : Bool) (node ε α : ℝ) (q : ℂ) :
    sideCoordinate upper (node + ε * α) (rescaledPoint upper node ε q) =
      (ε : ℂ) * (q + ((discClockNodeSign upper * α : ℝ) : ℂ)) := by
  apply Complex.ext <;> cases upper <;>
    simp [sideCoordinate, rescaledPoint, discClockNodeSign, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- On the original cutoff-one region, change the node by `ε * α` and the
scale by `exp β`, without moving the base physical sampling point. -/
theorem discCoordinate_rescaledPoint_clock
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (q : ℂ) (α β : ℝ)
    (hcore : ‖sideCoordinate upper (node + ε * α) (rescaledPoint upper node ε q)‖ ≤ 1 / 8) :
    discCoordinate upper (node + ε * α) (ε * Real.exp β) (rescaledPoint upper node ε q) =
      standardCayley ((Real.exp (-β) : ℂ) *
        (q + ((discClockNodeSign upper * α : ℝ) : ℂ))) := by
  let w : ℂ := (Real.exp (-β) : ℂ) * (q + ((discClockNodeSign upper * α : ℝ) : ℂ))
  have he : (((ε * Real.exp β : ℝ) : ℂ) * (Real.exp (-β) : ℂ)) = (ε : ℂ) := by
    rw [← Complex.ofReal_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hscaled :
      sideCoordinate upper (node + ε * α) (rescaledPoint upper node ε q) =
        ((ε * Real.exp β : ℝ) : ℂ) * w := by
    rw [sideCoordinate_rescaledPoint_clock]
    change (ε : ℂ) * _ = _ * ((Real.exp (-β) : ℂ) * _)
    rw [← mul_assoc, he]
  change cutoffCayley insertionCutoff (ε * Real.exp β) _ = standardCayley w
  rw [hscaled]
  exact cutoffCayley_rescale_core insertionCutoff (mul_pos hε (Real.exp_pos β)) w
    (insertionCutoff_one (by rw [← hscaled]; exact hcore))

private def clockNodeColumn (upper : Bool) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (discClockNodeSign upper : ℂ)

private theorem clockNodeColumn_apply (upper : Bool) (u : ℝ × ℝ) :
    clockNodeColumn upper u = ((discClockNodeSign upper * u.1 : ℝ) : ℂ) := by
  simp [clockNodeColumn, Complex.real_smul, mul_comm]

private def clockScaleColumn (q : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight q

private def clockInput (upper : Bool) (q : ℂ) (u : ℝ × ℝ) : ℂ :=
  Real.exp (-u.2) • (q + clockNodeColumn upper u)

set_option backward.isDefEq.respectTransparency false in
private theorem hasFDerivAt_clockInput (upper : Bool) (q : ℂ) :
    HasFDerivAt (clockInput upper q) (clockNodeColumn upper - clockScaleColumn q) 0 := by
  let C : (ℝ × ℝ) →L[ℝ] ℝ := -ContinuousLinearMap.snd ℝ ℝ ℝ
  have hexp : HasFDerivAt (fun u : ℝ × ℝ ↦ Real.exp (C u)) C 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp 0).comp_hasFDerivAt_of_eq (0 : ℝ × ℝ)
        C.hasFDerivAt (by simp : (0 : ℝ) = C 0)
  have hshift : HasFDerivAt (fun u : ℝ × ℝ ↦ q + clockNodeColumn upper u)
      (clockNodeColumn upper) 0 :=
    (clockNodeColumn upper).hasFDerivAt.const_add q
  have hD : Real.exp (C 0) • clockNodeColumn upper +
      C.smulRight (q + clockNodeColumn upper 0) =
        clockNodeColumn upper - clockScaleColumn q := by
    apply ContinuousLinearMap.ext
    intro u
    simp [C, clockScaleColumn, sub_eq_add_neg]
  have h := hexp.smul hshift
  rw [hD] at h
  change HasFDerivAt ((fun u : ℝ × ℝ ↦ Real.exp (C u)) •
    (fun u : ℝ × ℝ ↦ q + clockNodeColumn upper u))
      (clockNodeColumn upper - clockScaleColumn q) 0
  exact h

private theorem clockCayleyDenom_ne_zero {q : ℂ} (hq : 0 < q.im) : q + Complex.I ≠ 0 := by
  intro h
  have hi : q.im + 1 = 0 := by
    simpa only [Complex.add_im, Complex.I_im, Complex.zero_im] using congrArg Complex.im h
  linarith

set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_clockCayley {q : ℂ} (hq : 0 < q.im) :
    HasDerivAt standardCayley ((2 * Complex.I) / (q + Complex.I) ^ 2) q := by
  have hn : HasDerivAt (fun z : ℂ ↦ z - Complex.I) 1 q := by
    exact (hasDerivAt_id' q).sub_const Complex.I
  have hd : HasDerivAt (fun z : ℂ ↦ z + Complex.I) 1 q := by
    exact (hasDerivAt_id' q).add_const Complex.I
  have hnum : (1 : ℂ) * (q + Complex.I) - (q - Complex.I) * 1 = 2 * Complex.I := by ring
  have h := hn.fun_div hd (clockCayleyDenom_ne_zero hq)
  rw [hnum] at h
  change HasDerivAt (fun z : ℂ ↦ (z - Complex.I) / (z + Complex.I))
    ((2 * Complex.I) / (q + Complex.I) ^ 2) q
  exact h

/-- The real differential of the original disc coordinate with respect to the
dimensionless node and logarithmic-scale clocks, at the base clocks. -/
def discClockSlopes (upper : Bool) (q : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (((2 * Complex.I) / (q + Complex.I) ^ 2) • (1 : ℂ →L[ℝ] ℂ)).comp
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (discClockNodeSign upper : ℂ)) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight q)

theorem discClockSlopes_apply (upper : Bool) (q : ℂ) (u : ℝ × ℝ) :
    discClockSlopes upper q u =
      ((2 * Complex.I) / (q + Complex.I) ^ 2) *
        (((discClockNodeSign upper * u.1 : ℝ) : ℂ) - (u.2 : ℂ) * q) := by
  change (((2 * Complex.I) / (q + Complex.I) ^ 2) • (1 : ℂ →L[ℝ] ℂ))
      ((clockNodeColumn upper - clockScaleColumn q) u) = _
  simp [clockNodeColumn_apply, clockScaleColumn, Complex.real_smul, smul_eq_mul]

/-- Joint real differentiability of the literal cutoff coordinate. Both
clocks vary, but the original physical observation point is fixed. -/
theorem hasFDerivAt_discCoordinate_rescaledPoint_clock
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (q : ℂ) (hq : 0 < q.im)
    (hcore : ‖(ε : ℂ) * q‖ < 1 / 8) :
    HasFDerivAt (fun u : ℝ × ℝ ↦ discCoordinate upper (node + ε * u.1)
      (ε * Real.exp u.2) (rescaledPoint upper node ε q)) (discClockSlopes upper q) 0 := by
  have hc : Continuous (fun u : ℝ × ℝ ↦ ‖(ε : ℂ) * (q + clockNodeColumn upper u)‖) :=
    (continuous_const.mul (continuous_const.add (clockNodeColumn upper).continuous)).norm
  have hlt : ‖(ε : ℂ) * (q + clockNodeColumn upper 0)‖ < 1 / 8 := by simpa using hcore
  have he : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ‖(ε : ℂ) * (q + clockNodeColumn upper u)‖ < 1 / 8 :=
    hc.continuousAt.eventually_lt continuousAt_const hlt
  have heq : (fun u : ℝ × ℝ ↦ discCoordinate upper (node + ε * u.1) (ε * Real.exp u.2)
      (rescaledPoint upper node ε q)) =ᶠ[𝓝 (0 : ℝ × ℝ)] standardCayley ∘ clockInput upper q := by
    refine he.mono ?_
    intro u hu
    have hu' : ‖sideCoordinate upper (node + ε * u.1) (rescaledPoint upper node ε q)‖ ≤ 1 / 8 := by
      rw [sideCoordinate_rescaledPoint_clock, ← clockNodeColumn_apply]
      exact hu.le
    simpa only [Function.comp_apply, clockInput, clockNodeColumn_apply, Complex.real_smul] using
      discCoordinate_rescaledPoint_clock upper node hε q u.1 u.2 hu'
  have hout : HasFDerivAt standardCayley
      (((2 * Complex.I) / (q + Complex.I) ^ 2) • (1 : ℂ →L[ℝ] ℂ)) (clockInput upper q 0) := by
    simpa [clockInput] using (hasDerivAt_clockCayley hq).complexToReal_fderiv
  have hcomp : HasFDerivAt (standardCayley ∘ clockInput upper q) (discClockSlopes upper q) 0 :=
    hout.comp (0 : ℝ × ℝ) (hasFDerivAt_clockInput upper q)
  exact hcomp.congr_of_eventuallyEq heq

/-- The two columns of the literal derivative are independent over ℝ on the
strict upper half-plane. This is a domain rank statement, not a Floer rank. -/
theorem discClockSlopes_injective (upper : Bool) {q : ℂ} (hq : 0 < q.im) :
    Function.Injective (discClockSlopes upper q) := by
  have hn : ((2 * Complex.I) / (q + Complex.I) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero _ (clockCayleyDenom_ne_zero hq))
  have hk (u : ℝ × ℝ) (hu : discClockSlopes upper q u = 0) : u = 0 := by
    rw [discClockSlopes_apply] at hu
    have hz := (mul_eq_zero.mp hu).resolve_left hn
    have hi : -(u.2 * q.im) = 0 := by
      simpa [Complex.sub_im, Complex.mul_im] using congrArg Complex.im hz
    have hu₂ : u.2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hi)).resolve_right (ne_of_gt hq)
    have hr : discClockNodeSign upper * u.1 = 0 := by
      simpa [hu₂] using congrArg Complex.re hz
    have hs : discClockNodeSign upper ≠ 0 := by cases upper <;> norm_num [discClockNodeSign]
    exact Prod.ext ((mul_eq_zero.mp hr).resolve_left hs) hu₂
  intro u v huv
  apply sub_eq_zero.mp
  apply hk
  rw [map_sub, huv, sub_self]

/-- The observation point is genuinely inside the old strip, not at a
clamped transverse time. Both original sides use the same test. -/
theorem rescaledPoint_mem_openStrip_of_clockCore
    (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (q : ℂ) (hq : 0 < q.im)
    (hcore : ‖(ε : ℂ) * q‖ < 1 / 8) :
    rescaledPoint upper node ε q ∈ Floer.openStrip := by
  have hp := mul_pos hε hq
  have hi : ε * q.im ≤ ‖(ε : ℂ) * q‖ := by
    simpa [Complex.mul_im, abs_of_pos hp] using Complex.abs_im_le_norm ((ε : ℂ) * q)
  have hu : ε * q.im < 1 := by linarith [hi.trans_lt hcore]
  cases upper
  · exact ⟨hp, hu⟩
  · change 0 < 1 - ε * q.im ∧ 1 - ε * q.im < 1
    exact ⟨sub_pos.mpr hu, sub_lt_self _ hp⟩

end JainFirst.NativeDiscFacePreglue

/-- info: 'JainFirst.NativeDiscFacePreglue.hasFDerivAt_discCoordinate_rescaledPoint_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeDiscFacePreglue.hasFDerivAt_discCoordinate_rescaledPoint_clock
