module

public import JainFirst.Analysis.LocalHadamardFactor
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Exact differentiation of the local displacement factor at nonzero states. -/

public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {Z V Y : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The two displacement-factor terms are precisely the derivative of the
original geometric residual. Its value at the reference state may be nonzero. -/
theorem fiberHadamardFactor_fderiv_apply
    {F : Z × V → Y} {U : Set Z} {W : Set V}
    (hU : IsOpen U) (hW : IsOpen W) (hc : Convex ℝ W) (h0 : (0 : V) ∈ W)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ W))
    {a : Z} (ha : a ∈ U) {x : V} (hx : x ∈ W) (v : V) :
    fiberHadamardFactor F (a, x) v +
      fderiv ℝ (fiberHadamardFactor F) (a, x) (0, v) x =
        fderiv ℝ (fun y ↦ F (a, y)) x v := by
  have hi : HasFDerivAt (fun y : V ↦ (a, y)) (ContinuousLinearMap.inr ℝ Z V) x := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
      (ContinuousLinearMap.inr ℝ Z V).hasFDerivAt.const_add (a, 0)
  have hB : DifferentiableAt ℝ (fiberHadamardFactor F) (a, x) :=
    ((contDiffOn_fiberHadamardFactor hU hW hc h0 hF).contDiffAt
      ((hU.prod hW).mem_nhds ⟨ha, hx⟩)).differentiableAt (by simp)
  have hD := hB.hasFDerivAt.comp x hi
  have hp := hD.clm_apply (hasFDerivAt_id x)
  have he : (fun y : V ↦ F (a, y) - F (a, 0)) =ᶠ[𝓝 x]
      (fun y : V ↦ fiberHadamardFactor F (a, y) y) := by
    filter_upwards [hW.mem_nhds hx] with y hy
    exact sub_eq_fiberHadamardFactor_apply hW hc h0 hF ha hy
  have hF' : DifferentiableAt ℝ (fun y : V ↦ F (a, y)) x :=
    ((hF.contDiffAt ((hU.prod hW).mem_nhds ⟨ha, hx⟩)).differentiableAt
      (by simp)).comp x hi.differentiableAt
  have hEq := (hp.congr_of_eventuallyEq he).unique (hF'.hasFDerivAt.sub_const (F (a, 0)))
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.inr_apply, Function.comp_apply, id_eq] using
    DFunLike.congr_fun hEq v

end JainFirst.Analysis
