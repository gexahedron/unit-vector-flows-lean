module

public import JainFirst.Native.StripAnalysis.StripRelativeMaslovIndex
public import JainFirst.Native.StripAnalysis.StripVanishingPotentialIndex

/-!
# Relative integer strip index with vanishing zeroth-order coefficients

For two Cauchy--Riemann operators with common end frames, the endpoint mode
counts cancel. Uniformly vanishing zeroth-order terms leave their full
integer index difference equal to the Maslov index of the actual relative
boundary-frame loop.
-/

public noncomputable section

open Filter Matrix Matrix.UnitaryGroup MeasureTheory TauCeti
open scoped ContDiff ENNReal NNReal Matrix.Norms.Elementwise Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Vec" n:max => (Fin n → ℂ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The full relative integer index for actual weighted strip differentials.
Only the common principal part, actual boundary frames, and uniformly
vanishing zeroth-order terms enter the formula. -/
theorem fredholm_index_difference_eq_relativeFrameMaslov_of_vanishing_potentials
    {n : ℕ} (A B : ℝ → U (n + 1))
    (hA : ContDiff ℝ ∞ (fun s ↦ (A s : Mat (n + 1))))
    (hB : ContDiff ℝ ∞ (fun s ↦ (B s : Mat (n + 1))))
    (l r : Fin (n + 1) → ℝ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hAL : ∀ s ≤ -R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hAR : ∀ s ≥ R, A s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i)))
    (hBL : ∀ s ≤ -R, B s = unitaryTorusHom _ (fun i ↦ Circle.exp (-l i)))
    (hBR : ∀ s ≥ R, B s = unitaryTorusHom _ (fun i ↦ Circle.exp (-r i)))
    (hLeftGap : ∀ (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + l i|)
    (hRightGap : ∀ (i : Fin (n + 1)) (k : ℤ), δ < |scalarStripModeRate k + r i|)
    (MA MB : Lp (Vec (n + 1) × Vec (n + 1) × Vec (n + 1) →L[ℝ]
      Vec (n + 1)) ∞ μStrip)
    (SA SB : Lp (Vec (n + 1) →L[ℝ] Vec (n + 1)) ∞ μStrip)
    (hCoeffA : ∀ᵐ z ∂μStrip, ∀ q : Vec (n + 1) × Vec (n + 1) × Vec (n + 1),
      MA z q = q.2.1 + scalarStripDiagonalPrincipal q.2.2 + SA z q.1)
    (hCoeffB : ∀ᵐ z ∂μStrip, ∀ q : Vec (n + 1) × Vec (n + 1) × Vec (n + 1),
      MB z q = q.2.1 + scalarStripDiagonalPrincipal q.2.2 + SB z q.1)
    (εA εB : ℕ → ℝ) (hεA : ∀ j, 0 ≤ εA j) (hεB : ∀ j, 0 ≤ εB j)
    (hlimA : Tendsto εA atTop (𝓝 0)) (hlimB : Tendsto εB atTop (𝓝 0))
    (hTailA : ∀ j : ℕ, ∀ᵐ z ∂μStrip, (j : ℝ) < |z.1| → ‖SA z‖ ≤ εA j)
    (hTailB : ∀ j : ℕ, ∀ᵐ z ∂μStrip, (j : ℝ) < |z.1| → ‖SB z‖ ≤ εB j) :
    (stripJetOperator δ (stripMatrixUpperPlanes fun s ↦ (A s : Mat (n + 1))) 4 MA).IsFredholm ∧
      (stripJetOperator δ (stripMatrixUpperPlanes fun s ↦ (B s : Mat (n + 1))) 4 MB).IsFredholm ∧
      (stripJetOperator δ (stripMatrixUpperPlanes fun s ↦ (A s : Mat (n + 1))) 4 MA).index -
          (stripJetOperator δ (stripMatrixUpperPlanes fun s ↦ (B s : Mat (n + 1))) 4 MB).index =
        (stripRelativeFrameMaslovLoop A B
          (continuous_induced_rng.2 hA.continuous)
          (continuous_induced_rng.2 hB.continuous) R
          ((hAL (-R) le_rfl).trans (hBL (-R) le_rfl).symm)
          ((hAR R le_rfl).trans (hBR R le_rfl).symm)).maslovIndex := by
  obtain ⟨hFA, hFB, hIndex⟩ := fredholm_index_difference_eq_relativeFrameMaslov
    A B hA hB l r hR hδ hAL hAR hBL hBR hLeftGap hRightGap
  have hMA := fredholm_index_stripJetOperator_of_vanishing_potential
    δ hδ (stripMatrixUpperPlanes fun s ↦ (A s : Mat (n + 1)))
    (p := (4 : ℝ≥0)) (by norm_num) scalarStripDiagonalPrincipal MA SA
    hCoeffA εA hεA hlimA hTailA hFA
  have hMB := fredholm_index_stripJetOperator_of_vanishing_potential
    δ hδ (stripMatrixUpperPlanes fun s ↦ (B s : Mat (n + 1)))
    (p := (4 : ℝ≥0)) (by norm_num) scalarStripDiagonalPrincipal MB SB
    hCoeffB εB hεB hlimB hTailB hFB
  simp only [ENNReal.coe_ofNat] at hMA hMB
  refine ⟨hMA.1, hMB.1, ?_⟩
  rw [hMA.2, hMB.2]
  exact hIndex

end JainFirst.Native.StripAnalysis
