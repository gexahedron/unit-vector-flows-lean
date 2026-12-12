module

public import JainFirst.Floer.FixedTransitionLimit
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationSelection

/-! A varying measurable set that eventually misses almost every point carries vanishing mass when nonnegative densities converge almost everywhere with their total integrals. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationFiniteness

open JainFirst.Floer
open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


theorem moving_mass_vanishes {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ) (g : X → ℝ)
    (hi : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hn : ∀ n, 0 ≤ᵐ[μ] f n)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hE : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)))
    (S : ℕ → Set X) (hm : ∀ n, MeasurableSet (S n))
    (hoff : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ S n) :
    Tendsto (fun n ↦ ∫ x in S n, f n x ∂μ) atTop (𝓝 0) := by
  let k := fun n ↦ (S n)ᶜ.indicator (f n ⊓ g)
  have hk (n) : Integrable (k n) μ := ((hi n).inf hg).indicator (hm n).compl
  have hgn : 0 ≤ᵐ[μ] g := by
    filter_upwards [hlim,ae_all_iff.mpr hn] with x hx h
    exact ge_of_tendsto hx (Eventually.of_forall h)
  have hd : Tendsto (fun n ↦ ∫ x, k n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n ↦ (hk n).aestronglyMeasurable) hg (fun n ↦ ?_) ?_
    · filter_upwards [hn n,hgn] with x hx hx'
      change 0 ≤ f n x at hx
      change 0 ≤ g x at hx'
      by_cases h : x ∈ (S n)ᶜ
      · simp only [k,indicator_of_mem h,Pi.inf_apply,Real.norm_of_nonneg (le_inf hx hx')]
        exact inf_le_right
      · simpa only [k,indicator_of_notMem h,norm_zero] using hx'
    · filter_upwards [hlim,hoff] with x hx h
      have hh := hx.min (tendsto_const_nhds (x := g x))
      rw [min_self] at hh
      refine hh.congr' ?_
      filter_upwards [h] with n hn'
      exact (indicator_of_mem (show x ∈ (S n)ᶜ from hn') (f n ⊓ g)).symm
  have ht := hE.sub hd
  rw [sub_self] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro n
    exact setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae (hn n))
  · intro n
    change (∫ x in S n, f n x ∂μ) ≤ (∫ x, f n x ∂μ) - ∫ x, k n x ∂μ
    rw [← integral_indicator (hm n), ← integral_sub (hi n) (hk n)]
    apply integral_mono_ae ((hi n).indicator (hm n)) ((hi n).sub (hk n))
    filter_upwards with x
    by_cases h : x ∈ S n
    · simp [k,h]
    · simp [k,h,sub_nonneg.mpr (show f n x ⊓ g x ≤ f n x from inf_le_left)]

end JainFirst.Unconditional.FixedContinuationFiniteness
