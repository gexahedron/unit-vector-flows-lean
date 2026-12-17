module

public import JainFirst.NativeInterface.V2.Strips

/-!
# Exponential bounds from two actual strip tails

Continuity up to the two edges supplies the bound on the intervening compact
rectangle. The actual first coordinate is retained in the global exponential.
-/

public noncomputable section

open Filter Set

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V]

local notation "Point" => (ℝ × ℝ)

/-- Two tail bounds and continuity on the closed strip give one global
exponential bound, including along the two boundary lines. -/
theorem exists_global_strip_expDecay_of_tailBounds
    (S : Point → V) (hS : ContinuousOn S Floer.closedStrip)
    {κ R C₀ C₁ : ℝ} (hκ : 0 ≤ κ)
    (hleft : ∀ z ∈ Floer.closedStrip, z.1 < -R → ‖S z‖ ≤ C₀ * Real.exp (-κ * |z.1|))
    (hright : ∀ z ∈ Floer.closedStrip, R < z.1 → ‖S z‖ ≤ C₁ * Real.exp (-κ * |z.1|)) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|) := by
  let K : Set Point := Icc (-R) R ×ˢ Icc 0 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hS.mono fun _ hz ↦ hz.2)
  let E := max B 0 * Real.exp (κ * R)
  let C := max E (max C₀ C₁)
  have hC : 0 ≤ C := (mul_nonneg (le_max_right B 0) (Real.exp_nonneg _)).trans (le_max_left _ _)
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  by_cases hcore : |z.1| ≤ R
  · have hzK : z ∈ K := ⟨abs_le.mp hcore, hz⟩
    have hexp : 1 ≤ Real.exp (κ * R) * Real.exp (-κ * |z.1|) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hcore hκ])
    calc
      ‖S z‖ ≤ max B 0 := (hB z hzK).trans (le_max_left _ _)
      _ ≤ E * Real.exp (-κ * |z.1|) := by
        unfold E
        rw [mul_assoc]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp (le_max_right B 0)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · have hs : z.1 < -R ∨ R < z.1 := by
      rcases lt_or_ge z.1 0 with hneg | hpos
      · left
        rw [abs_of_neg hneg] at hcore
        linarith [lt_of_not_ge hcore]
      · right
        rw [abs_of_nonneg hpos] at hcore
        exact lt_of_not_ge hcore
    rcases hs with hs | hs
    · exact (hleft z hz hs).trans (mul_le_mul_of_nonneg_right
        ((le_max_left C₀ C₁).trans (le_max_right E _)) (Real.exp_pos _).le)
    · exact (hright z hz hs).trans (mul_le_mul_of_nonneg_right
        ((le_max_right C₀ C₁).trans (le_max_right E _)) (Real.exp_pos _).le)

end JainFirst.Native.StripAnalysis
