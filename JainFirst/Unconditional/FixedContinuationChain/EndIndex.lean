module

public import JainFirst.Unconditional.CrossBlock.Energy.PrescribedEndIndex
import all JainFirst.Native.StripAnalysis.StripCommonPlaneEndFactor
import all JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
import all JainFirst.Native.StripAnalysis.StripUnitaryPairNormalization
import all JainFirst.Native.StripAnalysis.StripDeterminantPhaseIndex
import all JainFirst.Native.StripAnalysis.StripRelativeFrameMaslov

/-! Read back both endpoint planes in the absolute index calculation.
This is the prescribed-angle argument of CrossBlock.Energy.PrescribedEndIndex
with the two endpoint equations from unfreezing retained explicitly. -/

@[expose] public noncomputable section

open Complex Filter Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped BigOperators ContDiff ENNReal Matrix.Norms.Elementwise unitInterval

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
open JainFirst.Pairwise.TrineThomChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "MatR" n:max => Matrix (Fin n) (Fin n) ℝ
local notation "edge" b:max => (if b then (1 : I) else 0)
local instance heldEndIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

theorem prescribed_frames {n : ℕ}
    {Ω : SymplecticForm (H (n + 1))} (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (hCompat : Ω.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    {δ : ℝ} {P : Bool → ℝ → Submodule ℝ (H (n + 1))} {Q : Bool → Bool → Submodule ℝ (H (n + 1))}
    (M : StripEuclideanEndModel Ω δ P Q)
    (hQLag : ∀ d b, Ω.IsLagrangian (Q d b))
    {κ : ℝ} (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible)
    (Z : Bool → Bool → U (n + 1)) (L K : Bool → O (n + 1)) (q : Bool → Fin (n + 1) → ℝ)
    (hZ : ∀ b d, (Z b d : Mat (n + 1)).realImage = Q d b)
    (hFactor : ∀ d, (Z false d)⁻¹ * Z true d = stripOrthogonalComplexification (L d) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-q d i)) * stripOrthogonalComplexification (K d)) :
    ∃ (E : Bool → I → H (n + 1) ≃L[ℂ] H (n + 1))
      (hE : ∀ b, Continuous fun t ↦ (E b t : H (n + 1) →L[ℂ] H (n + 1))),
      (∀ b s, (realSubspace (Fin (n + 1))).map
        ((E b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = P b s) ∧
      (∀ d b, (realSubspace (Fin (n + 1))).map
        ((E b (edge d)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Q d b) ∧
      ((stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).index : ℝ) * (2 * Real.pi) =
        ((∑ i, (⌊-q false i / Real.pi⌋ - ⌊-q true i / Real.pi⌋) : ℤ) : ℝ) * (2 * Real.pi) +
          complexBoundaryAngle E hE - 2 * (∑ i, q true i) + 2 * ∑ i, q false i := by
  obtain ⟨A, V, W, r, N, hr, _, hA, hAi, hAJ, hNear, hV, hVP, hW, hPlateau, hFV, hIV⟩ :=
    exists_stripEuclidean_movingBoundary_frame_index_with_uniformGauge Ω hΩ hCompat P Q
      M.lagrangian hQLag M.smoothProjection M.rate_pos M.decay hδ M.fredholm
  have hPlanes (b d : Bool) :
      (Z b d : Mat (n + 1)).realImage = (W b d : Mat (n + 1)).realImage :=
    (hZ b d).trans (hW b d).symm
  have hInvW (d : Bool) (η : ℝ) (hη : |η| < κ) :
      (stripUnitaryPairOperator (fun b _ ↦ W b d) η).IsInvertible :=
    (stripUnitaryPairOperator_properties_of_boundaryFrames (fun b _ ↦ Q d b)
      (fun b _ ↦ W b d) (fun b _ ↦ hW b d) η).2.2.mp (hInv d η hη)
  have hPhase := prescribedPhaseIndexRealization_of_prescribedEnds
    V hV W Z L K q hPlanes hFactor hδ hδκ hPlateau hInvW hFV
  rw [hIV] at hPhase
  obtain ⟨G, B, F, hG, _, hGL, hGR, hBs, hBL, hBR, hF, hFc, hFP, hFL, hFR⟩ :=
    exists_unfrozen_stripBoundaryFrames P A hA.continuous hAi hAJ M.rate_pos hNear
      V (fun b ↦ continuous_induced_rng.2 (hV b).continuous) hVP W r hPlateau
  have hTail' (b d : Bool) (s : ℝ)
      (hs : if d then max r 1 ≤ s else s ≤ -(max r 1)) : V b s = W b d := by
    apply hPlateau b d s
    cases d
    · exact hs.trans (neg_le_neg (le_max_left r 1))
    · exact (le_max_left r 1).trans hs
  have hAngle := hPhase.compact_boundaryAngle B hBs hBL hBR hTail'
  let Bc (b : Bool) (t : I) := stripUnitaryComplexFrame (B b t)
  have hBc (b : Bool) : Continuous fun t ↦ (Bc b t : H (n + 1) →L[ℂ] H (n + 1)) :=
    UnitaryGroup.continuous_toLinearIsometryEquiv.comp (B b).continuous
  have hComp (b : Bool) (t : I) : Bc b t = (F b t).trans (G (t, edge b)) := by
    rw [hF]
    symm
    apply ContinuousLinearEquiv.ext
    funext x
    exact (G (t, edge b)).apply_symm_apply _
  have hUnfreeze := complexBoundaryAngle_eq_of_square F Bc G hFc hBc hG hGL hGR hComp
  change complexBoundaryAngle (fun b t ↦ stripUnitaryComplexFrame (B b t)) _ =
    complexBoundaryAngle F hFc at hUnfreeze
  rw [hUnfreeze] at hAngle
  refine ⟨F, hFc, hFP, ?_, hAngle⟩
  rintro (_|_) b
  · change (realSubspace (Fin (n+1))).map ((F b 0).toLinearEquiv.toLinearMap.restrictScalars ℝ) = _
    rw [hFL, realSubspace_map_stripUnitaryComplexFrame]
    exact hW b false
  · change (realSubspace (Fin (n+1))).map ((F b 1).toLinearEquiv.toLinearMap.restrictScalars ℝ) = _
    rw [hFR, realSubspace_map_stripUnitaryComplexFrame]
    exact hW b true

end JainFirst.Unconditional.FixedContinuationChain
