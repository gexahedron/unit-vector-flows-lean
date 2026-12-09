module

public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryFrameIndex
import all JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant

/-!
# Integer relative index for actual moving boundary planes

Two completed Euclidean strip operators with the same limiting Lagrangian
planes have relative index equal to the degree of the relative squared
determinant of their frozen boundary frames. The frames and the freezing gauges
are constructed from the moving planes themselves.
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.UnitaryGroup Module Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Pt" => ℝ × ℝ
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The full integer relative index for two actual moving boundary operators.
Only their limiting planes are shared. Their freezing gauges and boundary
frames are constructed independently and their orientations may differ. -/
theorem exists_index_difference_stripEuclidean_of_common_movingBoundary_limits {n : ℕ}
    (σ : SymplecticForm (H (n + 1)))
    (hσ : ∀ x y, (inner ℂ x y).im = σ x y)
    (hCompat : σ.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    (P₀ P₁ : Bool → ℝ → Submodule ℝ (H (n + 1)))
    (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
    (hLag₀ : ∀ b s, σ.IsLagrangian (P₀ b s))
    (hLag₁ : ∀ b s, σ.IsLagrangian (P₁ b s))
    (hQLag : ∀ d b, σ.IsLagrangian (Q d b))
    (hProj₀ : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P₀ b s).starProjection))
    (hProj₁ : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hC₀ : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P₀ b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P₀ b r).starProjection) s‖ ≤ B * Real.exp (-κ₀ * |s|))
    (hC₁ : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P₁ b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P₁ b r).starProjection) s‖ ≤ B * Real.exp (-κ₁ * |s|))
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible)
    (hFred₀ : (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).IsFredholm)
    (hFred₁ : (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).IsFredholm) :
    ∃ (A₀ A₁ : Pt → H (n + 1) →L[ℝ] H (n + 1))
      (F₀ F₁ : Bool → ℝ → U (n + 1)) (W₀ W₁ : Bool → Bool → U (n + 1))
      (R N₀ N₁ : ℝ),
      0 < R ∧ 0 ≤ N₀ ∧ 0 ≤ N₁ ∧ ContDiff ℝ ∞ A₀ ∧ ContDiff ℝ ∞ A₁ ∧
      (∀ z, (A₀ z).IsInvertible) ∧ (∀ z, (A₁ z).IsInvertible) ∧
      (∀ z x, A₀ z (Complex.I • x) = Complex.I • A₀ z x) ∧
      (∀ z x, A₁ z (Complex.I • x) = Complex.I • A₁ z x) ∧
      (∀ (b : Bool) s, ‖A₀ (s, if b then 1 else 0) - 1‖ ≤ N₀ * Real.exp (-κ₀ * |s|)) ∧
      (∀ (b : Bool) s, ‖A₁ (s, if b then 1 else 0) - 1‖ ≤ N₁ * Real.exp (-κ₁ * |s|)) ∧
      (∀ b s, (F₀ b s : Mat (n + 1)).realImage =
        (P₀ b s).map (A₀ (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b s, (F₁ b s : Mat (n + 1)).realImage =
        (P₁ b s).map (A₁ (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b d, (W₀ b d : Mat (n + 1)).realImage = Q d b) ∧
      (∀ b d, (W₁ b d : Mat (n + 1)).realImage = Q d b) ∧
      (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₀ b s = W₀ b d) ∧
      (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₁ b s = W₁ b d) ∧
      ∃ (hF₀ : ∀ b, ContDiff ℝ ∞ (fun s ↦ (F₀ b s : Mat (n + 1))))
        (hF₁ : ∀ b, ContDiff ℝ ∞ (fun s ↦ (F₁ b s : Mat (n + 1))))
        (hLeft : ∀ b, (F₀ b (-(max R 1)) : Mat (n + 1)).realImage =
          (F₁ b (-(max R 1)) : Mat (n + 1)).realImage)
        (hRight : ∀ b, (F₀ b (max R 1) : Mat (n + 1)).realImage =
          (F₁ b (max R 1) : Mat (n + 1)).realImage),
        (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).index -
            (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).index =
          Circle.degree (stripRelativeSquaredDeterminantLoop F₀ F₁
            (fun b ↦ continuous_induced_rng.2 (hF₀ b).continuous)
            (fun b ↦ continuous_induced_rng.2 (hF₁ b).continuous) (max R 1) hLeft hRight) := by
  obtain ⟨A₀, F₀, W₀, R₀, N₀, hR₀, hN₀, hA₀, hIA₀, hAJ₀, hNear₀, hF₀, hFP₀, hW₀, hTail₀,
      hFF₀, hIndex₀⟩ :=
    exists_stripEuclidean_movingBoundary_frame_index σ hσ hCompat P₀ Q hLag₀ hQLag hProj₀
      hκ₀ hC₀ hδ hFred₀
  obtain ⟨A₁, F₁, W₁, R₁, N₁, hR₁, hN₁, hA₁, hIA₁, hAJ₁, hNear₁, hF₁, hFP₁, hW₁, hTail₁,
      hFF₁, hIndex₁⟩ :=
    exists_stripEuclidean_movingBoundary_frame_index σ hσ hCompat P₁ Q hLag₁ hQLag hProj₁
      hκ₁ hC₁ hδ hFred₁
  let R := max R₀ R₁
  have hTail₀' : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₀ b s = W₀ b d := by
    intro b d s hs
    apply hTail₀ b d s
    cases d
    · exact hs.trans (neg_le_neg (le_max_left R₀ R₁))
    · exact (le_max_left R₀ R₁).trans hs
  have hTail₁' : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₁ b s = W₁ b d := by
    intro b d s hs
    apply hTail₁ b d s
    cases d
    · exact hs.trans (neg_le_neg (le_max_right R₀ R₁))
    · exact (le_max_right R₀ R₁).trans hs
  have hPlanes (b d : Bool) : (W₀ b d : Mat (n + 1)).realImage = (W₁ b d : Mat (n + 1)).realImage :=
    (hW₀ b d).trans (hW₁ b d).symm
  have hTrans' (d : Bool) : Disjoint (realSubspace (Fin (n + 1)))
      (((W₀ false d)⁻¹ * W₀ true d : U (n + 1)) : Mat (n + 1)).realImage :=
    stripUnitaryPair_end_transverse_of_boundaryFrames (Q d) (fun b ↦ W₀ b d)
      (fun b ↦ hW₀ b d) (hTrans d)
  have hInv' (d : Bool) (η : ℝ) (hη : |η| < ε) :
      (stripUnitaryPairOperator (fun b _ ↦ W₀ b d) η).IsInvertible :=
    (stripUnitaryPairOperator_properties_of_boundaryFrames (fun b _ ↦ Q d b)
      (fun b _ ↦ W₀ b d) (fun b _ ↦ hW₀ b d) η).2.2.mp (hInv d η hη)
  have hLeft (b : Bool) : (F₀ b (-(max R 1)) : Mat (n + 1)).realImage =
      (F₁ b (-(max R 1)) : Mat (n + 1)).realImage := by
    rw [hTail₀' b false (-(max R 1)) (neg_le_neg (le_max_left R 1)),
      hTail₁' b false (-(max R 1)) (neg_le_neg (le_max_left R 1))]
    exact hPlanes b false
  have hRight (b : Bool) : (F₀ b (max R 1) : Mat (n + 1)).realImage =
      (F₁ b (max R 1) : Mat (n + 1)).realImage := by
    rw [hTail₀' b true (max R 1) (le_max_left R 1), hTail₁' b true (max R 1) (le_max_left R 1)]
    exact hPlanes b true
  refine ⟨A₀, A₁, F₀, F₁, W₀, W₁, R, N₀, N₁, hR₀.trans_le (le_max_left _ _),
    hN₀, hN₁, hA₀, hA₁, hIA₀, hIA₁, hAJ₀, hAJ₁, hNear₀, hNear₁, hFP₀, hFP₁, hW₀, hW₁,
    hTail₀', hTail₁', hF₀, hF₁, hLeft, hRight, ?_⟩
  rw [← hIndex₀, ← hIndex₁]
  exact index_difference_stripUnitaryPair_eq_squaredDeterminant_degree_of_commonPlanes
    F₀ F₁ hF₀ hF₁ W₀ W₁ hδ hδε hTail₀' hTail₁' hPlanes hTrans' hInv' hFF₀ hFF₁

end JainFirst.Native.StripAnalysis
