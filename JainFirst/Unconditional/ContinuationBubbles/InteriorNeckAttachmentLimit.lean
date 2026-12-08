module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! The two ordered cut limits in an actual annular neck. Taking the
original sequence limit first avoids an uncontrolled exchange of limits. -/

@[expose] public noncomputable section

open Filter Set Topology
open scoped Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Any verified annular estimate with decaying inner/outer collar factors
identifies the two limits. The sampled pair is compared on each fixed pair
of cuts before either normalized cut goes to the attaching point. -/
theorem interior_attachment_of_power_decay_neck
    {V : Type*} [MetricSpace V] {parent child : ℝ → V} {p q : V}
    {out inn : ℝ → ℕ → V} {a b C γ : ℝ} (hb : 0 < b) (hγ : 0 < γ)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p))
    (hChild : Tendsto child atTop (𝓝 q))
    (hOut : ∀ t ∈ Ioo 0 (2*b/3), Tendsto (out t) atTop (𝓝 (parent t)))
    (hIn : ∀ R ≥ 2*a, Tendsto (inn R) atTop (𝓝 (child R)))
    (hCompare : ∀ R ≥ 2*a, ∀ t ∈ Ioo 0 (2*b/3), ∀ᶠ n in atTop,
      dist (out t n) (inn R n) ≤ C * ((2*a/R)^γ + (3*t/(2*b))^γ)) : p = q := by
  have hPoint (R : ℝ) (hR : 2*a ≤ R) (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) :
      dist (parent t) (child R) ≤ C * ((2*a/R)^γ + (3*t/(2*b))^γ) :=
    le_of_tendsto ((hOut t ht).dist (hIn R hR)) (hCompare R hR t ht)
  have hU (R : ℝ) (hR : 2*a ≤ R) : dist p (child R) ≤ C * (2*a/R)^γ := by
    have ht0 : Tendsto (fun t : ℝ ↦ 3*t/(2*b)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hh : Continuous (fun t : ℝ ↦ 3*t/(2*b)) := by fun_prop
      simpa only [mul_zero,zero_div] using (hh.tendsto 0).mono_left nhdsWithin_le_nhds
    have htγ : Tendsto (fun t : ℝ ↦ (3*t/(2*b))^γ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Function.comp_def,Real.zero_rpow hγ.ne'] using
        (Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).tendsto.comp ht0
    have hRhs : Tendsto (fun t : ℝ ↦ C * ((2*a/R)^γ + (3*t/(2*b))^γ))
        (𝓝[>] (0 : ℝ)) (𝓝 (C * (2*a/R)^γ)) := by
      simpa only [add_zero] using (tendsto_const_nhds.add htγ).const_mul C
    refine le_of_tendsto_of_tendsto (hParent.dist tendsto_const_nhds) hRhs ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 2*b/3)] with t ht
    exact hPoint R hR t ht
  have hR0 : Tendsto (fun R : ℝ ↦ 2*a/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hRγ : Tendsto (fun R : ℝ ↦ (2*a/R)^γ) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.zero_rpow hγ.ne'] using
      (Real.continuousAt_rpow_const 0 γ (.inr hγ.le)).tendsto.comp hR0
  have hRhs : Tendsto (fun R : ℝ ↦ C * (2*a/R)^γ) atTop (𝓝 0) := by
    simpa only [mul_zero] using hRγ.const_mul C
  have hZero : dist p q ≤ 0 :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hChild) hRhs
      ((eventually_ge_atTop (2*a)).mono hU)
  exact dist_le_zero.mp hZero

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interior_attachment_of_power_decay_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interior_attachment_of_power_decay_neck
