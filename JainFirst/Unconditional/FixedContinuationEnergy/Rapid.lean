module

public import JainFirst.Unconditional.ContinuationEndJets.Interfaces

/-! Rapid decay of all derivatives on either entire closed end. The
estimates also apply to derivatives in the transverse coordinate. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ × ℝ → E} {σ : ℝ} {θ : ℝ → ℝ}

theorem unique_strip : UniqueDiffOn ℝ S := by
  rw [show S = (univ : Set ℝ) ×ˢ Icc 0 1 by ext p; simp]
  apply uniqueDiffOn_convex (convex_univ.prod (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1))
  refine ⟨(0, 1 / 2), ?_⟩
  rw [interior_prod_eq, interior_univ, interior_Icc]
  exact ⟨mem_univ _, by norm_num⟩

def Rapid (σ : ℝ) (f : Point → E) : Prop :=
  ContDiffOn ℝ ∞ f S ∧ ∀ j k : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, ∀ t ∈ Width,
    s ^ k * ‖iteratedFDerivWithin ℝ j f S (σ*s,t)‖ ≤ ε

theorem Rapid.derivative (h : Rapid σ f) :
    Rapid σ (fderivWithin ℝ f S) := by
  refine ⟨(contDiffOn_infty_iff_fderivWithin unique_strip).mp h.1 |>.2,?_⟩
  intro j k ε hε
  filter_upwards [h.2 (j+1) k ε hε] with s hs
  intro t ht
  rw [norm_iteratedFDerivWithin_fderivWithin unique_strip (show (σ*s,t) ∈ S from ht)]
  exact hs t ht

theorem Rapid.of_exp (hf : ContDiffOn ℝ ∞ f S) {r : ℝ} (hr : 0 < r)
    (h : ∀ j, ∃ C : ℝ, ∀ᶠ s in atTop, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ j f S (σ*s,t)‖ ≤ C * Real.exp (-r*s)) : Rapid σ f := by
  refine ⟨hf,?_⟩
  intro j k ε hε
  obtain ⟨C,hC⟩ := h j
  have htend : Tendsto (fun s : ℝ ↦ C * (s ^ k * Real.exp (-r*s))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) r hr).const_mul C
  filter_upwards [hC,htend.eventually (gt_mem_nhds hε),eventually_ge_atTop (0 : ℝ)]
    with s hs hu hpos
  intro t ht
  refine (mul_le_mul_of_nonneg_left (hs t ht) (pow_nonneg hpos k)).trans ?_
  rw [mul_left_comm]
  exact le_of_lt hu

end JainFirst.Unconditional.FixedContinuationEnergy
