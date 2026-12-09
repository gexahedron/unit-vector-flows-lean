module

public import JainFirst.Native.StripAnalysis.StripCommonPlanePairIndex
public import JainFirst.Native.StripAnalysis.StripVanishingPotentialIndex

/-!
# The full relative index with common end planes and vanishing potentials

Both boundary planes may move. Their actual end planes agree, with no
condition on the orientations of the chosen unitary frames. Uniformly
vanishing real-linear zeroth-order coefficients preserve the integer index,
which is the degree of the actual relative determinant-square loop.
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

/-- The actual completed Cauchy--Riemann differentials have integer index
 difference equal to the degree of the relative boundary-plane determinant
 square. Neither absolute endpoint gradings nor matching frame orientations
 are required, and no exponential rate for the zeroth-order terms is assumed. -/
theorem fredholm_index_difference_stripPair_of_vanishing_potentials
    {n : ℕ} (A B : Bool → ℝ → U (n + 1))
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat (n + 1))))
    (hB : ∀ b, ContDiff ℝ ∞ (fun s ↦ (B b s : Mat (n + 1))))
    (W Z : Bool → Bool → U (n + 1)) {R ε δ : ℝ}
    (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hATail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hBTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → B b s = Z b d)
    (hPlanes : ∀ b d, (W b d : Mat (n + 1)).realImage = (Z b d : Mat (n + 1)).realImage)
    (hTrans : ∀ d, Disjoint (realSubspace (Fin (n + 1)))
      (((W false d)⁻¹ * W true d : U (n + 1)) : Mat (n + 1)).realImage)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible)
    (hFredA : (stripUnitaryPairOperator A δ).IsFredholm)
    (hFredB : (stripUnitaryPairOperator B δ).IsFredholm)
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
    (stripJetOperator δ (stripUnitaryPairPlanes A) 4 MA).IsFredholm ∧
      (stripJetOperator δ (stripUnitaryPairPlanes B) 4 MB).IsFredholm ∧
    (stripJetOperator δ (stripUnitaryPairPlanes A) 4 MA).index - (stripJetOperator δ (stripUnitaryPairPlanes B) 4 MB).index =
      Circle.degree (stripRelativeSquaredDeterminantLoop A B
        (fun b ↦ continuous_induced_rng.2 (hA b).continuous)
        (fun b ↦ continuous_induced_rng.2 (hB b).continuous) (max R 1)
        (fun b ↦ by
          rw [hATail b false (-(max R 1)) (neg_le_neg (le_max_left R 1)),
            hBTail b false (-(max R 1)) (neg_le_neg (le_max_left R 1))]
          exact hPlanes b false)
        (fun b ↦ by
          rw [hATail b true (max R 1) (le_max_left R 1),
            hBTail b true (max R 1) (le_max_left R 1)]
          exact hPlanes b true)) := by
  have hIndex := index_difference_stripUnitaryPair_eq_squaredDeterminant_degree_of_commonPlanes
    A B hA hB W Z hδ hδε hATail hBTail hPlanes hTrans hInv hFredA hFredB
  have hMA := fredholm_index_stripJetOperator_of_vanishing_potential
    δ hδ (stripUnitaryPairPlanes A) (p := (4 : ℝ≥0)) (by norm_num)
    scalarStripDiagonalPrincipal MA SA hCoeffA εA hεA hlimA hTailA hFredA
  have hMB := fredholm_index_stripJetOperator_of_vanishing_potential
    δ hδ (stripUnitaryPairPlanes B) (p := (4 : ℝ≥0)) (by norm_num)
    scalarStripDiagonalPrincipal MB SB hCoeffB εB hεB hlimB hTailB hFredB
  simp only [ENNReal.coe_ofNat] at hMA hMB
  refine ⟨hMA.1, hMB.1, ?_⟩
  rw [hMA.2, hMB.2]
  exact hIndex

end JainFirst.Native.StripAnalysis
