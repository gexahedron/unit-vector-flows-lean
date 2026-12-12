module

public import JainFirst.Unconditional.FixedContinuationEnergy.TailSeam

/-! Differentiation of the compactified end keeps the same class of functions, with at most two more powers of the longitudinal coordinate. -/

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

local notation "π₁" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "π₂" => ContinuousLinearMap.snd ℝ ℝ ℝ

def tailD (σ : ℝ) (θ : ℝ → ℝ) (f : Point → E) (k : ℕ) (z : Point) : Point →L[ℝ] E :=
  let g := fderivWithin ℝ f S
  (π₁).smulRight ((-σ) • (tailJet σ θ g (k+2) z (1,0)) +
    (-(k : ℝ)) • tailJet σ θ f (k+1) z) +
  (π₂).smulRight (deriv θ z.2 • (tailJet σ θ g k z (0,1)))

private theorem split_apply (g : Point →L[ℝ] E) (a b : ℝ) :
    g (a,b) = a • g (1,0) + b • g (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

theorem hasFDerivAt_tailJet (hf : Rapid σ f) (ht : ContDiff ℝ ∞ θ)
    (hθ : ∀ t, θ t ∈ Width) (k : ℕ) (z : Point) :
    HasFDerivAt (tailJet σ θ f k) (tailD σ θ f k z) z := by
  by_cases hx : 0 < z.1
  · have hi : HasFDerivAt (fun p : Point ↦ p.1⁻¹) ((-(z.1 ^ 2)⁻¹) • π₁) z :=
      (hasDerivAt_inv hx.ne').comp_hasFDerivAt z hasFDerivAt_fst
    have hu : HasFDerivAt (fun p : Point ↦ θ p.2) (deriv θ z.2 • π₂) z :=
      ((ht.differentiable (by simp)) z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd
    let a (p : Point) := (σ*p.1⁻¹,θ p.2)
    have hfa := (hf.1.differentiableOn (by simp) (a z) (hθ z.2)).hasFDerivWithinAt
    have hcomp := hfa.comp_hasFDerivAt (f := a) z ((hi.const_mul σ).prodMk hu)
      (Eventually.of_forall fun p ↦ hθ p.2)
    have he : tailJet σ θ f k =ᶠ[𝓝 z] (fun p : Point ↦ (p.1⁻¹)^k) • (f ∘ a) := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hx)] with p hp
      exact ite_eq_left hp
    apply HasFDerivAt.congr_of_eventuallyEq _ he
    apply ((hi.pow k).smul hcomp).congr_fderiv
    apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    let g := fderivWithin ℝ f S (a z)
    simp only [tailD, tailJet, ite_eq_left hx]
    change (z.1⁻¹)^k • g (σ * (-(z.1 ^ 2)⁻¹ * x), deriv θ z.2 * y) +
      ((k • (z.1⁻¹)^(k - 1)) * (-(z.1 ^ 2)⁻¹ * x)) • f (a z) =
      x • ((-σ) • ((z.1⁻¹)^(k+2) • g (1,0)) +
        (-(k : ℝ)) • ((z.1⁻¹)^(k+1) • f (a z))) +
      y • (deriv θ z.2 • ((z.1⁻¹)^k • g (0,1)))
    rw [split_apply,nsmul_eq_mul,← inv_pow]
    cases k <;> simp only [Nat.succ_sub_one, pow_succ] <;> module
  have hn := le_of_not_gt hx
  have he : tailD σ θ f k z = 0 := by
    simp [tailD,tailJet_nonpos _ _ hn]
  rw [he]
  exact tailJet_zero_derivative hf hθ k z hn

end JainFirst.Unconditional.FixedContinuationEnergy
