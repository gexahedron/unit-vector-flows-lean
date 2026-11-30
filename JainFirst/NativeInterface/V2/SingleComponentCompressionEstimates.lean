module

public import JainFirst.Floer.AffineHarmonicEndRadii

/-! The signed compression uses the relative edge dilation measured
against the finite body gaps. The ratios are strong enough for a
one-component limit even when the other bodies drift. -/

open Filter Finset Function Metric Set Topology
open scoped Topology BigOperators

public noncomputable section

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private theorem tendsto_zero_mul_bounded {x y : ℕ → ℝ}
    (hX : Tendsto x atTop (𝓝 0))
    (hY : ∃ C : ℝ, ∀ᶠ k in atTop, |y k| ≤ C) :
    Tendsto (fun k ↦ x k * y k) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hY
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hX (ε/B) (div_pos hε hB), hC] with k hx hy
  rw [Real.dist_0_eq_abs] at hx ⊢
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hy.trans (le_max_right _ _)) (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hB).mp hx)

/-- For the actual homogeneous compression, the normalized recovered scale
tends to zero whenever its dilation and the two required gap ratios do. -/
theorem recoveredScale_div_homogeneousCompression_tendsto {δ g W ρ : ℕ → ℝ}
    (hg : ∀ k, 0 < g k) (hρ : ∀ k, 0 < ρ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hδg : Tendsto (fun k ↦ δ k / g k) atTop (𝓝 0))
    (hδρ : Tendsto (fun k ↦ δ k / ρ k) atTop (𝓝 0))
    (hG : ∃ C : ℝ, ∀ᶠ k in atTop, |g k| ≤ C)
    (hW : ∃ C : ℝ, ∀ᶠ k in atTop, |W k| ≤ C) :
    Tendsto (fun k ↦ (δ k * (g k + W k) / (2 * g k)) / (ρ k / (ρ k+2*g k))) atTop (𝓝 0) := by
  have hGW : ∃ C : ℝ, ∀ᶠ k in atTop, |g k + W k| ≤ C := by
    obtain ⟨C,hC⟩ := hG
    obtain ⟨D,hD⟩ := hW
    refine ⟨C+D,?_⟩
    filter_upwards [hC,hD] with k hc hd
    exact (abs_add_le (g k) (W k)).trans (add_le_add hc hd)
  have A := (hδ.div_const 2).add ((tendsto_zero_mul_bounded hδg hW).div_const 2)
  have B := tendsto_zero_mul_bounded hδρ hGW
  have H : Tendsto (fun k ↦ δ k / 2 + (δ k / g k * W k) / 2 + δ k / ρ k * (g k + W k))
      atTop (𝓝 0) := by
    simpa only [zero_div,zero_add] using A.add B
  apply H.congr
  intro k
  have hgk := (hg k).ne'
  have hρk := (hρ k).ne'
  have ha := (add_pos (hρ k) (mul_pos two_pos (hg k))).ne'
  field_simp [hgk,hρk,ha]

end JainFirst.NativeInterface.V2
