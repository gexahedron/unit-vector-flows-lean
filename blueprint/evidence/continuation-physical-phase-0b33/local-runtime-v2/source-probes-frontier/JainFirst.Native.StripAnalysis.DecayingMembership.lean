module

public import JainFirst.Native.StripAnalysis.SmoothMembership
public import JainFirst.Analysis.StripExponentialLp
import all JainFirst.Native.StripAnalysis.SmoothMembership
import all JainFirst.NativeInterface.V2.Strips

/-!
# Decaying geometric fields in the growing weighted completion

Decay of the unweighted value and both first derivatives at any rate larger
than the selected weight gives an actual element of the native completion.
The curved boundary planes and raw jet remain unchanged.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- Decay of the genuine unweighted first jet absorbs exactly one growing
weight. Only the two tails need estimates. -/
theorem memLp_stripJet_of_exp_decay {δ rate C R : ℝ} (hrate : δ < rate)
    (ξ : Point → V) (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (hdec : ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
        fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤
          C * Real.exp (-(rate * |z.1|))) (p : ℝ≥0∞) :
    MemLp (stripJet δ ξ) p μ := by
  apply memLp_strip_of_exp_decay (stripJet_continuousOn hξ δ) (sub_pos.mpr hrate)
    (C := C) (R := R) ?_ p
  intro z hz hR
  calc
    ‖stripJet δ ξ z‖ = Real.exp (δ * |z.1|) *
        ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
          fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ := by
      rw [stripJet, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ Real.exp (δ * |z.1|) * (C * Real.exp (-(rate * |z.1|))) :=
      mul_le_mul_of_nonneg_left (hdec z hz hR) (Real.exp_pos _).le
    _ = C * Real.exp (-((rate - δ) * |z.1|)) := by
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring

/-- A smooth geometrically decaying field with the actual curved boundary
condition is represented by an element of the literal growing weighted space. -/
theorem exists_stripW1p_of_exp_decay {δ rate C R : ℝ} (hrate : δ < rate)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (ξ : Point → V) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s)
    (hdec : ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
        fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤
          C * Real.exp (-(rate * |z.1|))) :
    ∃ v : StripW1p δ planes p, (v.val : Point → V × V × V) =ᵐ[μ] stripJet δ ξ := by
  have hLp := memLp_stripJet_of_exp_decay hrate ξ (hξ.of_le (by simp)) hdec p
  exact ⟨⟨hLp.toLp (stripJet δ ξ), mem_stripW1p_of_smooth δ planes p hp ξ hξ hplanes hLp⟩,
    hLp.coeFn_toLp⟩

end JainFirst.Native.StripAnalysis
