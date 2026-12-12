module

public import JainFirst.Unconditional.FixedContinuationEnergy.TailDerivative

/-! An end with uniform exponential bounds on its full jets becomes smooth across the compactifying edge after subtraction of the entire limiting path. -/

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

theorem contDiff_tailJet (ht : ContDiff ℝ ∞ θ) (hθ : ∀ t, θ t ∈ Width)
    (hf : Rapid σ f) (k : ℕ) : ContDiff ℝ ∞ (tailJet σ θ f k) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing E k with
  | zero =>
      rw [Nat.cast_zero,contDiff_zero]
      exact (show Differentiable ℝ (tailJet σ θ f k) from
        fun z ↦ (hasFDerivAt_tailJet hf ht hθ k z).differentiableAt).continuous
  | succ n ih =>
      rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
      refine ⟨fun z ↦ (hasFDerivAt_tailJet hf ht hθ k z).differentiableAt,
        fun h ↦ False.elim (by simp at h),?_⟩
      have hd : fderiv ℝ (tailJet σ θ f k) = tailD σ θ f k :=
        funext fun z ↦ (hasFDerivAt_tailJet hf ht hθ k z).fderiv
      rw [hd]
      have hdt : ContDiff ℝ n (fun p : Point ↦ deriv θ p.2) :=
        ((contDiff_infty_iff_deriv.mp ht).2.of_le (by simp)).comp contDiff_snd
      exact (contDiff_const.smulRight
        ((contDiff_const.smul ((ih hf.derivative (k+2)).clm_apply contDiff_const)).add
          (contDiff_const.smul (ih hf (k+1))))).add
        (contDiff_const.smulRight (hdt.smul ((ih hf.derivative k).clm_apply contDiff_const)))

end JainFirst.Unconditional.FixedContinuationEnergy
