module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! A true interior lens inside a disc parent has rescaled clearance
from both physical strip boundaries even when its absolute frozen root
is on one boundary. Its smaller Hofer spheres keep that clearance. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "OpenC" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "aff" => (fun (c : ℂ) (d : ℝ) (z : ℂ) ↦ c + d • z)

/-- Eventual physical openness on every fixed compact lens test
forces both actual boundary gaps to diverge in that lens scale. -/
theorem native_lens_clearance_of_open_compacts
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hOpen : ∀ T : Set ℂ, IsCompact T →
      ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T OpenC) :
    Tendsto (fun n ↦ (c n).im/d n) atTop atTop ∧
      Tendsto (fun n ↦ (1-(c n).im)/d n) atTop atTop := by
  constructor
  · apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [hOpen {-(B : ℂ)*Complex.I} isCompact_singleton] with n hn
    have hz : 0 < (aff (c n) (d n) (-(B : ℂ)*Complex.I)).im :=
      (hn (mem_singleton _)).1
    have hZ : (aff (c n) (d n) (-(B : ℂ)*Complex.I)).im = (c n).im - d n*B := by
      simp only [Complex.real_smul,Complex.add_im,
        Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,neg_zero,add_zero,sub_eq_add_neg,mul_neg]
    rw [hZ] at hz
    exact (le_div_iff₀ (hd n)).2 (by linarith)
  · apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [hOpen {(B : ℂ)*Complex.I} isCompact_singleton] with n hn
    have hz : (aff (c n) (d n) ((B : ℂ)*Complex.I)).im < 1 :=
      (hn (mem_singleton _)).2
    have hZ : (aff (c n) (d n) ((B : ℂ)*Complex.I)).im = (c n).im + d n*B := by
      simp only [Complex.real_smul,Complex.add_im,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,add_zero]
    rw [hZ] at hz
    exact (le_div_iff₀ (hd n)).2 (by linarith)

/-- True smaller normalized sphere clearance. A bounded finite lens
offset moves the two gaps by only a bounded amount at the lens scale;
the new smaller scale therefore still sees the entire plane. -/
theorem native_smaller_plane_clearance_from_lens
    {c b : ℕ → ℂ} {d ε : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hε : ∀ n, 0 < ε n)
    (hb : Tendsto (fun n ↦ (b n).im/d n) atTop atTop)
    (ht : Tendsto (fun n ↦ (1-(b n).im)/d n) atTop atTop)
    {q : ℂ} (hPoint : Tendsto (fun n ↦ (c n-b n)/(d n : ℂ)) atTop (𝓝 q))
    (hSmall : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (c n).im/ε n) atTop atTop ∧
      Tendsto (fun n ↦ (1-(c n).im)/ε n) atTop atTop := by
  have hDelta : Tendsto (fun n ↦ ((c n).im-(b n).im)/d n) atTop (𝓝 q.im) := by
    have h := (Complex.continuous_im.tendsto q).comp hPoint
    exact h.congr fun n ↦ by
      simp only [Function.comp_apply,Complex.div_ofReal_im,Complex.sub_im]
  have hBound : ∀ᶠ n in atTop, |((c n).im-(b n).im)/d n| < |q.im|+1 :=
    hDelta.abs.eventually (Iio_mem_nhds (lt_add_one _))
  have hRatio : ∀ᶠ n in atTop, ε n ≤ d n := by
    filter_upwards [hSmall.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    simpa only [one_mul] using ((div_lt_iff₀ (hd n)).1 hn).le
  constructor
  · apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [hBound,hRatio,hb.eventually_ge_atTop (max 0 B + (|q.im|+1))]
      with n hB hR hB'
    have hLower : max 0 B ≤ (c n).im/d n := by
      have hh := (abs_lt.1 hB).1
      rw [sub_div] at hh
      linarith
    have hNon : 0 ≤ (c n).im := by
      simpa only [zero_mul] using (le_div_iff₀ (hd n)).1 ((le_max_left _ _).trans hLower)
    exact (le_max_right _ _).trans (hLower.trans (div_le_div_of_nonneg_left hNon (hε n) hR))
  · apply Filter.tendsto_atTop.2
    intro B
    filter_upwards [hBound,hRatio,ht.eventually_ge_atTop (max 0 B + (|q.im|+1))]
      with n hB hR hB'
    have hLower : max 0 B ≤ (1-(c n).im)/d n := by
      have hh := (abs_lt.1 hB).2
      rw [sub_div] at hh hB' ⊢
      linarith
    have hNon : 0 ≤ 1 - (c n).im := by
      simpa only [zero_mul] using (le_div_iff₀ (hd n)).1 ((le_max_left _ _).trans hLower)
    exact (le_max_right _ _).trans (hLower.trans (div_le_div_of_nonneg_left hNon (hε n) hR))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_lens_clearance_of_open_compacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_lens_clearance_of_open_compacts

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_smaller_plane_clearance_from_lens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_smaller_plane_clearance_from_lens
