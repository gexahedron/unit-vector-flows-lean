module

public import JainFirst.Native.StripAnalysis.StripUnitaryPairAxialIndex
public import JainFirst.Native.StripAnalysis.StripUnitaryEndNormalization
public import JainFirst.Native.StripAnalysis.StripEuclideanUniformGaugeFrameIndex
import all JainFirst.Native.StripAnalysis.StripRelativeSquaredDeterminant

/-!
# Relative index with unitarily identified limiting planes

The two actual moving boundary fields are frozen independently. Their already
constant ends are then aligned by a single axial unitary gauge. Consequently no
projector estimates have to be transported through that gauge. Its determinant
cancels between the two edges, so the resulting loop is the original relative
squared determinant of the independently frozen frames.
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.UnitaryGroup Module Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Pt" => ℝ × ℝ
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The actual weighted moving-plane index difference is the winding of the
actual frozen boundary phase whenever each limiting pair is identified by one
unitary map. The two freezing gauges, the axial alignment, and the circle loop
are all constructed; no index or degree identity is a hypothesis. -/
theorem exists_index_difference_stripEuclidean_of_unitary_endComparison {n : ℕ}
    (σ₀ σ₁ : SymplecticForm (H (n + 1)))
    (hσ₀ : ∀ x y, (inner ℂ x y).im = σ₀ x y)
    (hσ₁ : ∀ x y, (inner ℂ x y).im = σ₁ x y)
    (hCompat₀ : σ₀.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    (hCompat₁ : σ₁.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    (P₀ P₁ : Bool → ℝ → Submodule ℝ (H (n + 1)))
    (Q₀ Q₁ : Bool → Bool → Submodule ℝ (H (n + 1)))
    (hLag₀ : ∀ b s, σ₀.IsLagrangian (P₀ b s))
    (hLag₁ : ∀ b s, σ₁.IsLagrangian (P₁ b s))
    (hQLag₀ : ∀ d b, σ₀.IsLagrangian (Q₀ d b))
    (hQLag₁ : ∀ d b, σ₁.IsLagrangian (Q₁ d b))
    (hProj₀ : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P₀ b s).starProjection))
    (hProj₁ : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection))
    (hTrans₁ : ∀ d, Disjoint (Q₁ d false) (Q₁ d true))
    {κ₀ κ₁ : ℝ} (hκ₀ : 0 < κ₀) (hκ₁ : 0 < κ₁)
    (hC₀ : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P₀ b s).starProjection - (Q₀ d b).starProjection‖ +
        ‖deriv (fun r ↦ (P₀ b r).starProjection) s‖ ≤ B * Real.exp (-κ₀ * |s|))
    (hC₁ : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P₁ b s).starProjection - (Q₁ d b).starProjection‖ +
        ‖deriv (fun r ↦ (P₁ b r).starProjection) s‖ ≤ B * Real.exp (-κ₁ * |s|))
    (V : Bool → U (n + 1))
    (hV : ∀ d b, (Q₀ d b).map
      ((UnitaryGroup.toLinearIsometryEquiv (V d)).toLinearEquiv.restrictScalars ℝ).toLinearMap = Q₁ d b)
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hInv₁ : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q₁ d b) 4).IsInvertible)
    (hFred₀ : (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).IsFredholm)
    (hFred₁ : (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).IsFredholm) :
    ∃ (A₀ A₁ : Pt → H (n + 1) →L[ℝ] H (n + 1))
      (F₀ F₁ : Bool → ℝ → U (n + 1)) (W₀ W₁ : Bool → Bool → U (n + 1))
      (C : ℝ → U (n + 1)) (R N₀ N₁ : ℝ) (Γ : Path (1 : Circle) 1),
      0 < R ∧ 0 ≤ N₀ ∧ 0 ≤ N₁ ∧ ContDiff ℝ ∞ A₀ ∧ ContDiff ℝ ∞ A₁ ∧
      (∀ z, (A₀ z).IsInvertible) ∧ (∀ z, (A₁ z).IsInvertible) ∧
      (∀ z x, A₀ z (Complex.I • x) = Complex.I • A₀ z x) ∧
      (∀ z x, A₁ z (Complex.I • x) = Complex.I • A₁ z x) ∧
      (∀ z ∈ Floer.closedStrip, ‖A₀ z - 1‖ ≤ N₀ * Real.exp (-κ₀ * |z.1|)) ∧
      (∀ z ∈ Floer.closedStrip, ‖A₁ z - 1‖ ≤ N₁ * Real.exp (-κ₁ * |z.1|)) ∧
      (∀ (b : Bool) s, ‖A₀ (s, if b then 1 else 0) - 1‖ ≤ N₀ * Real.exp (-κ₀ * |s|)) ∧
      (∀ (b : Bool) s, ‖A₁ (s, if b then 1 else 0) - 1‖ ≤ N₁ * Real.exp (-κ₁ * |s|)) ∧
      (∀ b, ContDiff ℝ ∞ (fun s ↦ (F₀ b s : Mat (n + 1)))) ∧
      (∀ b, ContDiff ℝ ∞ (fun s ↦ (F₁ b s : Mat (n + 1)))) ∧
      (∀ b s, (F₀ b s : Mat (n + 1)).realImage =
        (P₀ b s).map (A₀ (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b s, (F₁ b s : Mat (n + 1)).realImage =
        (P₁ b s).map (A₁ (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b d, (W₀ b d : Mat (n + 1)).realImage = Q₀ d b) ∧
      (∀ b d, (W₁ b d : Mat (n + 1)).realImage = Q₁ d b) ∧
      (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₀ b s = W₀ b d) ∧
      (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₁ b s = W₁ b d) ∧
      ContDiff ℝ ∞ (fun s ↦ (C s : Mat (n + 1))) ∧
      (∀ (d : Bool) s, (if d then R ≤ s else s ≤ -R) → C s = V d) ∧
      (∀ t, Γ t = stripPairSquaredDeterminant F₀ F₁ (stripFrameTime R t)) ∧
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).index -
          (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).index = Circle.degree Γ := by
  obtain ⟨A₀, F₀, W₀, R₀, N₀, hR₀, hN₀, hA₀, hIA₀, hAJ₀, hUniform₀, hF₀, hFP₀, hW₀, hTail₀,
      hFF₀, hIndex₀⟩ :=
    exists_stripEuclidean_movingBoundary_frame_index_with_uniformGauge σ₀ hσ₀ hCompat₀ P₀ Q₀ hLag₀ hQLag₀ hProj₀
      hκ₀ hC₀ hδ hFred₀
  obtain ⟨A₁, F₁, W₁, R₁, N₁, hR₁, hN₁, hA₁, hIA₁, hAJ₁, hUniform₁, hF₁, hFP₁, hW₁, hTail₁,
      hFF₁, hIndex₁⟩ :=
    exists_stripEuclidean_movingBoundary_frame_index_with_uniformGauge σ₁ hσ₁ hCompat₁ P₁ Q₁ hLag₁ hQLag₁ hProj₁
      hκ₁ hC₁ hδ hFred₁
  have hNear₀ (b : Bool) (s : ℝ) :
      ‖A₀ (s, if b then 1 else 0) - 1‖ ≤ N₀ * Real.exp (-κ₀ * |s|) :=
    hUniform₀ (s, if b then 1 else 0) (by cases b <;> norm_num [Floer.closedStrip])
  have hNear₁ (b : Bool) (s : ℝ) :
      ‖A₁ (s, if b then 1 else 0) - 1‖ ≤ N₁ * Real.exp (-κ₁ * |s|) :=
    hUniform₁ (s, if b then 1 else 0) (by cases b <;> norm_num [Floer.closedStrip])
  obtain ⟨C, hC, hCL, hCR⟩ := exists_smooth_stripUnitary_plateau (V false) (V true)
  let R := max (max R₀ R₁) 1
  have hR₀' : R₀ ≤ R := (le_max_left R₀ R₁).trans (le_max_left _ _)
  have hR₁' : R₁ ≤ R := (le_max_right R₀ R₁).trans (le_max_left _ _)
  have hOne : 1 ≤ R := le_max_right _ _
  have hMax : max R 1 = R := max_eq_left hOne
  have hTail₀' : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₀ b s = W₀ b d := by
    intro b d s hs
    apply hTail₀ b d s
    cases d
    · exact hs.trans (neg_le_neg hR₀')
    · exact hR₀'.trans hs
  have hTail₁' : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → F₁ b s = W₁ b d := by
    intro b d s hs
    apply hTail₁ b d s
    cases d
    · exact hs.trans (neg_le_neg hR₁')
    · exact hR₁'.trans hs
  have hCTail : ∀ (d : Bool) s, (if d then R ≤ s else s ≤ -R) → C s = V d := by
    intro d s hs
    cases d
    · exact hCL s (hs.trans (neg_le_neg hOne))
    · exact hCR s (hOne.trans hs)
  let F (b : Bool) (s : ℝ) := C s * F₀ b s
  let W (b d : Bool) := V d * W₀ b d
  have hF (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (F b s : Mat (n + 1))) := by
    change ContDiff ℝ ∞ (fun s ↦ (C s : Mat (n + 1)) * (F₀ b s : Mat (n + 1)))
    exact hC.matrix_mul (hF₀ b)
  have hFTail (b d : Bool) (s : ℝ) (hs : if d then R ≤ s else s ≤ -R) : F b s = W b d := by
    simp only [F, W, hCTail d s hs, hTail₀' b d s hs]
  have hWQ (b d : Bool) : (W b d : Mat (n + 1)).realImage = Q₁ d b := by
    rw [show W b d = V d * W₀ b d from rfl, realImage_unitary_mul, hW₀]
    exact hV d b
  have hPlanes (b d : Bool) : (W b d : Mat (n + 1)).realImage = (W₁ b d : Mat (n + 1)).realImage :=
    (hWQ b d).trans (hW₁ b d).symm
  have hTrans (d : Bool) : Disjoint (realSubspace (Fin (n + 1)))
      (((W false d)⁻¹ * W true d : U (n + 1)) : Mat (n + 1)).realImage :=
    stripUnitaryPair_end_transverse_of_boundaryFrames (Q₁ d) (fun b ↦ W b d)
      (fun b ↦ hWQ b d) (hTrans₁ d)
  have hInv (d : Bool) (η : ℝ) (hη : |η| < ε) :
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible :=
    (stripUnitaryPairOperator_properties_of_boundaryFrames (fun b _ ↦ Q₁ d b)
      (fun b _ ↦ W b d) (fun b _ ↦ hWQ b d) η).2.2.mp (hInv₁ d η hη)
  obtain ⟨hFF, hFI⟩ := fredholm_index_stripUnitaryPair_of_axialUnitary F₀ C hC V hδ hCTail hFF₀
  have hLeft (b : Bool) : (F b (-R) : Mat (n + 1)).realImage =
      (F₁ b (-R) : Mat (n + 1)).realImage := by
    rw [hFTail b false (-R) le_rfl, hTail₁' b false (-R) le_rfl]
    exact hPlanes b false
  have hRight (b : Bool) : (F b R : Mat (n + 1)).realImage =
      (F₁ b R : Mat (n + 1)).realImage := by
    rw [hFTail b true R le_rfl, hTail₁' b true R le_rfl]
    exact hPlanes b true
  let Γ := stripRelativeSquaredDeterminantLoop F F₁
    (fun b ↦ continuous_induced_rng.2 (hF b).continuous)
    (fun b ↦ continuous_induced_rng.2 (hF₁ b).continuous) R hLeft hRight
  refine ⟨A₀, A₁, F₀, F₁, W₀, W₁, C, R, N₀, N₁, Γ,
    zero_lt_one.trans_le hOne, hN₀, hN₁, hA₀, hA₁, hIA₀, hIA₁, hAJ₀, hAJ₁,
    hUniform₀, hUniform₁, hNear₀, hNear₁, hF₀, hF₁, hFP₀, hFP₁, hW₀, hW₁, hTail₀', hTail₁', hC, hCTail, ?_, ?_⟩
  · intro t
    exact congrFun (stripPairSquaredDeterminant_left_axialUnitary F₀ F₁ C) (stripFrameTime R t)
  · rw [← hIndex₀, ← hIndex₁, ← hFI]
    have h := index_difference_stripUnitaryPair_eq_squaredDeterminant_degree_of_commonPlanes
      F F₁ hF hF₁ W W₁ hδ hδε hFTail hTail₁' hPlanes hTrans hInv hFF hFF₁
    simpa only [hMax] using h

end JainFirst.Native.StripAnalysis
