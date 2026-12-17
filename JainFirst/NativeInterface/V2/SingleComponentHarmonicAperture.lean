module

public import JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.Floer.AffineHarmonicEndRadii
import all JainFirst.NativeInterface.V2.MarkedAffineSplice

/-! Relative dilation vanishes against the actual harmonic radius when
it vanishes against each finite incident gap. -/

open Filter Metric Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

theorem tendsto_div_harmonicAffineEndRadius {n : ℕ} (hn : 2 ≤ n)
    (d : ℕ → Domain n) (i : Fin n) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hGap : ∀ j : Fin n, j ≠ i →
      Tendsto (fun k ↦ δ k / (finiteCoordinate (d k) i - finiteCoordinate (d k) j)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ δ k / (harmonicAffineEndRadii (d k) hn).input i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let t := ε/32
  have ht : 0 < t := div_pos hε (by norm_num)
  have hE (j : Fin n) : ∀ᶠ k in atTop, j ≠ i →
      δ k/t ≤ |finiteCoordinate (d k) i - finiteCoordinate (d k) j| := by
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h ↦ (h hj).elim
    filter_upwards [Metric.tendsto_nhds.1 (hGap j hj) t ht] with k hk _
    let g := finiteCoordinate (d k) i - finiteCoordinate (d k) j
    have hg : 0 < |g| := abs_pos.mpr (sub_ne_zero.mpr ((coordinate_strictMono _).injective.ne (fun h ↦ hj h.symm)))
    change dist (δ k / g) 0 < t at hk
    rw [Real.dist_0_eq_abs,abs_div,abs_of_pos (hδ k)] at hk
    exact (div_le_iff₀ ht).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hg).mp hk |>.le)
  filter_upwards [eventually_all.2 hE] with k hk
  let ρ := (harmonicAffineEndRadii (d k) hn).input i
  have hρ : 0 < ρ := (harmonicAffineEndRadii (d k) hn).input_pos i
  have hA : (δ k/t)/16 ≤ ρ :=
    le_harmonicAffineEndRadii_input (d k) hn i (div_pos (hδ k) ht) (fun j hj ↦ hk j hj)
  have hB : δ k ≤ (ρ*16)*t :=
    (div_le_iff₀ ht).mp ((div_le_iff₀ (by norm_num : (0:ℝ) < 16)).mp hA)
  have hMul : (ρ*16)*t = (ε/2)*ρ := by dsimp only [t]; ring
  have hBound : δ k/ρ ≤ ε/2 := (div_le_iff₀ hρ).mpr (hMul ▸ hB)
  change dist (δ k / ρ) 0 < ε
  rw [Real.dist_0_eq_abs,abs_of_pos (div_pos (hδ k) hρ)]
  exact hBound.trans_lt (half_lt_self hε)

end JainFirst.NativeInterface.V2
