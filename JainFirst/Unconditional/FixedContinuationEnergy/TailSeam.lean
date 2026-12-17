module

public import JainFirst.Unconditional.FixedContinuationEnergy.Rapid

/-! Put the end at x = 0 by the change s = σ / x. Any polynomial
weight in the old coordinate still gives zero derivative on the seam. -/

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

def tailJet (σ : ℝ) (θ : ℝ → ℝ) (f : Point → E) (k : ℕ) (z : Point) : E :=
  if 0 < z.1 then (z.1⁻¹)^k • f (σ*z.1⁻¹,θ z.2) else 0

theorem tailJet_nonpos (k : ℕ) (z : Point) (hz : z.1 ≤ 0) : tailJet σ θ f k z = 0 :=
  ite_eq_right (not_lt.mpr hz)

theorem tailJet_zero_derivative (hf : Rapid σ f) (hθ : ∀ t, θ t ∈ Width)
    (k : ℕ) (z : Point) (hz : z.1 ≤ 0) :
    HasFDerivAt (tailJet σ θ f k) (0 : Point →L[ℝ] E) z := by
  apply HasFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hf.2 0 (k+1) ε hε)
  let r := max R 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have he : ∀ᶠ p : Point in 𝓝 z, p.1 < r⁻¹ :=
    continuousAt_fst.eventually (gt_mem_nhds (hz.trans_lt (inv_pos.mpr hr)))
  filter_upwards [he] with p hp
  simp only [tailJet_nonpos k z hz, _root_.zero_apply, sub_zero]
  by_cases hx : 0 < p.1
  · have hs : R ≤ p.1⁻¹ :=
      (le_max_left R 1).trans ((lt_inv_comm₀ hx hr).mp hp).le
    have hu := hR _ hs (θ p.2) (hθ p.2)
    rw [norm_iteratedFDerivWithin_zero,pow_succ,mul_right_comm] at hu
    have hdist : p.1 ≤ ‖p-z‖ := calc
      p.1 ≤ p.1 - z.1 := by linarith
      _ ≤ ‖p.1-z.1‖ := Real.le_norm_self _
      _ ≤ ‖p-z‖ := norm_fst_le (p-z)
    rw [tailJet,ite_eq_left hx,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (by simpa only [mul_assoc,inv_mul_cancel₀ hx.ne',mul_one] using
      mul_le_mul_of_nonneg_right hu hx.le :
        (p.1⁻¹)^k * ‖f (σ*p.1⁻¹,θ p.2)‖ ≤ ε * p.1).trans
          (mul_le_mul_of_nonneg_left hdist hε.le)
  rw [tailJet_nonpos k p (le_of_not_gt hx),norm_zero]
  positivity

end JainFirst.Unconditional.FixedContinuationEnergy
