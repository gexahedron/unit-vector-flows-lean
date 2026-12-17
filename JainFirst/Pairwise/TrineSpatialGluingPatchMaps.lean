module

public import JainFirst.Pairwise.TrineSpatialGluingPatchFeatures
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames

/-!+# Trace-preserving maps in the actual moving central frame

The two exterior changes of frame are constant. The central changes of
frame are the actual finite-splice Jacobian and its inverse. The compact
estimates therefore give genuine bounded Sobolev patch maps with the
exact partition identity, even when the stationary frame varies in time.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.TrineGluing

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis JainFirst.StripGluing

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "time" side => (if side = true then (1 : ℝ) else 0)

omit [FiniteDimensional ℝ E] in
/-- The four local frame estimates used by the fixed-weight inverse
come directly from the actual middle bounds and the two fixed end
changes of frame. -/
theorem spatialSplice_threeFrame_norms_of_middle_bounds
    (eL eR : E ≃L[ℝ] E) (J : Point → E →L[ℝ] E) (R : ℝ)
    {C D : ℝ} (hD : 0 ≤ D)
    (hBounds : ∀ z ∈ spatialSpliceFramePatch R 1 ∩ openStrip,
      ‖J z‖ ≤ C ∧ ‖(J z).inverse‖ ≤ C ∧
        ‖fderiv ℝ J z‖ ≤ D ∧ ‖fderiv ℝ (fun w ↦ (J w).inverse) z‖ ≤ D) :
    let M₀ := max ‖eL.symm.toContinuousLinearMap‖ (max C ‖eR.symm.toContinuousLinearMap‖)
    let M₂ := max ‖eL.toContinuousLinearMap‖ (max C ‖eR.toContinuousLinearMap‖)
    ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖spatialSpliceToWholeFrame eL eR J i z‖ ≤ M₀ ∧
      ‖fderiv ℝ (spatialSpliceToWholeFrame eL eR J i) z‖ ≤ D ∧
      ‖spatialSpliceFromWholeFrame eL eR J i z‖ ≤ M₂ ∧
      ‖fderiv ℝ (spatialSpliceFromWholeFrame eL eR J i) z‖ ≤ D := by
  intro M₀ M₂ i z hz
  fin_cases i
  · refine ⟨le_max_left _ _,?_,le_max_left _ _,?_⟩
    · change ‖fderiv ℝ (fun _ : Point ↦ eL.symm.toContinuousLinearMap) z‖ ≤ D
      simpa only [fderiv_const_apply,ContinuousLinearMap.opNorm_zero] using hD
    · change ‖fderiv ℝ (fun _ : Point ↦ eL.toContinuousLinearMap) z‖ ≤ D
      simpa only [fderiv_const_apply,ContinuousLinearMap.opNorm_zero] using hD
  · exact ⟨(hBounds z hz).2.1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hBounds z hz).2.2.2,
      (hBounds z hz).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hBounds z hz).2.2.1⟩
  · refine ⟨(le_max_right _ _).trans (le_max_right _ _),?_,
      (le_max_right _ _).trans (le_max_right _ _),?_⟩
    · change ‖fderiv ℝ (fun _ : Point ↦ eR.symm.toContinuousLinearMap) z‖ ≤ D
      simpa only [fderiv_const_apply,ContinuousLinearMap.opNorm_zero] using hD
    · change ‖fderiv ℝ (fun _ : Point ↦ eR.toContinuousLinearMap) z‖ ≤ D
      simpa only [fderiv_const_apply,ContinuousLinearMap.opNorm_zero] using hD

/-- Compact bounds for the actual middle frame give all three genuine
patch/cut maps, their literal formulas, their exact partition and their
uniform operator norms. -/
theorem exists_spatialSplice_threeFibreMaps_of_middle_bounds
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) {R : ℝ} (hR : 16 ≤ R)
    (hPlane : ∀ side s, |s| ≤ R/2 →
      chordSplicedPlanes A hσ ψ S T eL eR B R side s =
        (B side).comap (chordSplicedFibreJacobian A hσ ψ S T eL eR R (s,time side)).toLinearMap)
    (hJ : ContDiffOn ℝ ∞ (chordSplicedFibreJacobian A hσ ψ S T eL eR R)
      (spatialSpliceFramePatch R 1 ∩ closedStrip))
    (hInv : ∀ z ∈ spatialSpliceFramePatch R 1 ∩ closedStrip,
      (chordSplicedFibreJacobian A hσ ψ S T eL eR R z).IsInvertible)
    {C D : ℝ} (hD : 0 ≤ D)
    (hBounds : ∀ z ∈ spatialSpliceFramePatch R 1 ∩ openStrip,
      let J := chordSplicedFibreJacobian A hσ ψ S T eL eR R
      ‖J z‖ ≤ C ∧ ‖(J z).inverse‖ ≤ C ∧
        ‖fderiv ℝ J z‖ ≤ D ∧ ‖fderiv ℝ (fun w ↦ (J w).inverse) z‖ ≤ D)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let M₀ := max ‖eL.symm.toContinuousLinearMap‖ (max C ‖eR.symm.toContinuousLinearMap‖)
    let M₂ := max ‖eL.toContinuousLinearMap‖ (max C ‖eR.toContinuousLinearMap‖)
    let J := chordSplicedFibreJacobian A hσ ψ S T eL eR R
    let P' := spatialSpliceModelPlanes P Q B R
    let Q' := chordSplicedPlanes A hσ ψ S T eL eR B R
    ∃ (b : ∀ i, StripFibreMap (P' i) Q') (c : ∀ i, StripFibreMap Q' (P' i)),
      (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight R i z.1 • spatialSpliceToWholeFrame eL eR J i z) ∧
      (∀ i, (c i).toFun = fun z ↦ threeStripTargetWeight R i z.1 • spatialSpliceFromWholeFrame eL eR J i z) ∧
      (∀ᵐ z ∂ν, ∀ v : E, ∑ i, (b i).toFun z ((c i).toFun z v) = v) ∧
      ∀ i, ‖(b i).sourceMap 0 p‖ ≤ M₀+D+(64*cutoffDerivativeBound)*M₀ ∧
        ‖(c i).targetMap p‖ ≤ M₂ := by
  let J := chordSplicedFibreJacobian A hσ ψ S T eL eR R
  let M₀ := max ‖eL.symm.toContinuousLinearMap‖ (max C ‖eR.symm.toContinuousLinearMap‖)
  let M₂ := max ‖eL.toContinuousLinearMap‖ (max C ‖eR.toContinuousLinearMap‖)
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (le_max_left _ _)
  have hM₂ : 0 ≤ M₂ := (norm_nonneg _).trans (le_max_left _ _)
  have hBv (i : Fin 3) (z : Point) (hz : z ∈ spatialSpliceFramePatch R i ∩ openStrip) :
      ‖spatialSpliceToWholeFrame eL eR J i z‖ ≤ M₀ := by
    fin_cases i
    · exact le_max_left _ _
    · exact (hBounds z hz).2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hBd (i : Fin 3) (z : Point) (hz : z ∈ spatialSpliceFramePatch R i ∩ openStrip) :
      ‖fderiv ℝ (spatialSpliceToWholeFrame eL eR J i) z‖ ≤ D := by
    fin_cases i
    · change ‖fderiv ℝ (fun _ : Point ↦ eL.symm.toContinuousLinearMap) z‖ ≤ D
      simpa only [fderiv_const_apply,ContinuousLinearMap.opNorm_zero] using hD
    · exact (hBounds z hz).2.2.2
    · change ‖fderiv ℝ (fun _ : Point ↦ eR.symm.toContinuousLinearMap) z‖ ≤ D
      simpa only [fderiv_const_apply,ContinuousLinearMap.opNorm_zero] using hD
  have hCv (i : Fin 3) (z : Point) (hz : z ∈ spatialSpliceFramePatch R i ∩ openStrip) :
      ‖spatialSpliceFromWholeFrame eL eR J i z‖ ≤ M₂ := by
    fin_cases i
    · exact le_max_left _ _
    · exact (hBounds z hz).1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hCd (i : Fin 3) (z : Point) (hz : z ∈ spatialSpliceFramePatch R i ∩ openStrip) :
      ‖fderiv ℝ (spatialSpliceFromWholeFrame eL eR J i) z‖ ≤ D := by
    fin_cases i
    · change ‖fderiv ℝ (fun _ : Point ↦ eL.toContinuousLinearMap) z‖ ≤ D
      simpa only [fderiv_const_apply,ContinuousLinearMap.opNorm_zero] using hD
    · exact (hBounds z hz).2.2.1
    · change ‖fderiv ℝ (fun _ : Point ↦ eR.toContinuousLinearMap) z‖ ≤ D
      simpa only [fderiv_const_apply,ContinuousLinearMap.opNorm_zero] using hD
  exact exists_spatialSplice_threeFibreMaps A hσ ψ S T eL eR B hR hPlane hJ hInv
    hM₀ hD hM₂ hD hBv hBd hCv hCd p

end JainFirst.Pairwise.TrineAmbient.TrineGluing
