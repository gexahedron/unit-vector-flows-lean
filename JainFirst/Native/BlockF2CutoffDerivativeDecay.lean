module

public import JainFirst.NativeInterface.V2.Strips
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Normalized strip cutoffs that are constant on the tails

A smooth scalar cutoff that is constant on each far tail has an exponentially
decaying first derivative in the cylindrical coordinate.
-/

public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => (ℝ × ℝ)

/-- Being constant on the two open tails confines the derivative to a bounded
longitudinal window, where compactness bounds the actual operator norm. -/
theorem exists_expDecay_fderiv_of_constant_strip_tails
    (χ : Point → ℝ) (hχ : ContDiff ℝ 1 χ)
    {R κ cLeft cRight : ℝ} (hκ : 0 < κ)
    (hminus : ∀ z ∈ Floer.openStrip, z.1 < -R → χ z = cLeft)
    (hplus : ∀ z ∈ Floer.openStrip, R < z.1 → χ z = cRight) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ C * Real.exp (-κ * |z.1|) := by
  let K : Set Point := Icc (-R) R ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hd := hχ.continuous_fderiv one_ne_zero
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  let C := max B 0 * Real.exp (κ * R)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  by_cases hwin : |z.1| ≤ R
  · have hzK : z ∈ K := ⟨abs_le.mp hwin, Ioo_subset_Icc_self hz⟩
    have hB' : ‖fderiv ℝ χ z‖ ≤ max B 0 := (hB z hzK).trans (le_max_left _ _)
    have hexp : 1 ≤ Real.exp (κ * R + -κ * |z.1|) :=
      Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hwin hκ.le])
    calc ‖fderiv ℝ χ z‖ ≤ max B 0 := hB'
      _ ≤ C * Real.exp (-κ * |z.1|) := by
        unfold C
        rw [mul_assoc, ← Real.exp_add]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (le_max_right B 0)
  · have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
    have hside : z.1 < -R ∨ R < z.1 := by
      rcases lt_or_ge z.1 0 with hneg | hpos
      · rw [abs_of_neg hneg] at hwin
        left
        linarith [lt_of_not_ge hwin]
      · rw [abs_of_nonneg hpos] at hwin
        exact Or.inr (lt_of_not_ge hwin)
    have hzero : fderiv ℝ χ z = 0 := by
      rcases hside with hneg | hpos
      · have hn : ∀ᶠ w in 𝓝 z, w.1 < -R :=
          (isOpen_lt continuous_fst continuous_const).mem_nhds hneg
        have heq : χ =ᶠ[𝓝 z] fun _ ↦ cLeft := by
          filter_upwards [ho.mem_nhds hz, hn] with w hw hn
          exact hminus w hw hn
        exact ((hasFDerivAt_const cLeft z).congr_of_eventuallyEq heq).fderiv
      · have hp : ∀ᶠ w in 𝓝 z, R < w.1 :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds hpos
        have heq : χ =ᶠ[𝓝 z] fun _ ↦ cRight := by
          filter_upwards [ho.mem_nhds hz, hp] with w hw hp
          exact hplus w hw hp
        exact ((hasFDerivAt_const cRight z).congr_of_eventuallyEq heq).fderiv
    rw [hzero, ContinuousLinearMap.opNorm_zero]
    positivity

end JainFirst.Native.Slice.Block
