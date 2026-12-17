module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

@[expose] public section

open Set Filter
open scoped Topology

namespace JainFirst.Pairwise

theorem second_deriv_mul_at {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    deriv (deriv (fun y => f y * g y)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x +
      f x * deriv (deriv g) x := by
  have hf1 := hf.differentiableAt (by norm_num)
  have hg1 := hg.differentiableAt (by norm_num)
  have hf2 := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 := (hg.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : deriv (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => deriv f y * g y + f y * deriv g y := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with y hfy hgy
    exact deriv_mul (hfy.differentiableAt (by norm_num))
      (hgy.differentiableAt (by norm_num))
  rw [heq.deriv_eq]
  have h := (hf2.hasDerivAt.mul hg1.hasDerivAt).add
    (hf1.hasDerivAt.mul hg2.hasDerivAt)
  convert h.deriv using 1
  ring

end JainFirst.Pairwise
