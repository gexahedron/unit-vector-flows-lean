module

public import Mathlib.Analysis.Complex.Basic

/-! The literal same-edge boundary attachment lies on the real source
edge. This follows from the retained signed affine charts, independently
of any target marked-value matching lemma. -/

@[expose] public noncomputable section

open Complex Filter Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem native_same_edge_attachment_is_real {c d : ℕ → ℂ} {r : ℕ → ℝ} {top : Bool} {z : ℂ}
    (hc : ∀ᶠ n in atTop, (c n).im = if top then 1 else 0)
    (hd : ∀ᶠ n in atTop, (d n).im = if top then 1 else 0)
    (hZ : Tendsto (fun n ↦ (c n - d n) / (r n : ℂ)) atTop (𝓝 z)) : z.im = 0 := by
  have hLim : Tendsto (fun n ↦ ((c n - d n) / (r n : ℂ)).im) atTop (𝓝 z.im) :=
    (Complex.continuous_im.tendsto z).comp hZ
  have hZero : ∀ᶠ n in atTop, ((c n - d n) / (r n : ℂ)).im = (0 : ℝ) := by
    filter_upwards [hc,hd] with n hcn hdn
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_add,Complex.sub_im,hcn,hdn,sub_self,zero_mul]
  exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' (hZero.mono fun _ h ↦ h.symm))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_same_edge_attachment_is_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_same_edge_attachment_is_real
