module

public import JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
public import JainFirst.Native.StripAnalysis.StripThreePieceDefect
public import JainFirst.Native.StripAnalysis.StripFixedWeightAsymptoticSplice

/-! The actual finite splice yields a uniformly bounded inverse in the
fixed growing norm when its three physical comparisons are small. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 5900000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Endo" => (E →L[ℝ] E)
local notation "Jet" => (E × E × E)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ E)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν
local notation "time" side => (if side = true then (1 : ℝ) else 0)
local notation "Y" => StripLp (E := E) 4
local notation "patch" => spatialSpliceFramePatch

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)

local notation "J" => chordSplicedFibreJacobian A hσ ψ S T eL eR
local notation "toWhole" => (fun R i ↦ spatialSpliceToWholeFrame eL eR (J R) i)
local notation "fromWhole" => (fun R i ↦ spatialSpliceFromWholeFrame eL eR (J R) i)
local notation "Model" => (![P,(fun side _ ↦ B side),Q] : Fin 3 → PlaneField)
local notation "shift" => (fun R : ℝ ↦ (![R,0,-R] : Fin 3 → ℝ))

omit [FiniteDimensional ℝ E] in
private theorem spatialSpliceModelPlanes_eq_shifted (R : ℝ) (i : Fin 3) :
    spatialSpliceModelPlanes P Q B R i = shiftedStripPlanes (Model i) (shift R i) := by
  fin_cases i
  · rfl
  · rfl
  · rfl

/-- The exact three-longitude construction with both traces retained.
Its local error inputs are pointwise comparisons of the literal
center-strip symbol with each directional or stationary symbol. -/
theorem exists_spatialChordSplice_fixedWeight_rightInverse
    (coeff : ℝ → Symbol) (localCoeff : Fin 3 → Symbol)
    (Q₀ : ∀ i, Y →L[ℝ] StripW1p 0 (Model i) 4)
    (hQ₀ : ∀ i, (stripJetOperator 0 (Model i) 4 (localCoeff i)).comp (Q₀ i) = ContinuousLinearMap.id ℝ Y)
    (hA : ∀ R, ∀ᵐ z ∂ν, ∀ v : E, coeff R z (0,v,0) = v)
    {M₀ M₁ M₂ M₃ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hTrace : ∀ᶠ R : ℝ in atTop, ∀ side s, |s| ≤ R/2 →
      chordSplicedPlanes A hσ ψ S T eL eR B R side s = (B side).comap (J R (s,time side)).toLinearMap)
    (hSmooth : ∀ᶠ R : ℝ in atTop, ContDiffOn ℝ ∞ (J R) (patch R 1 ∩ closedStrip) ∧
      ∀ z ∈ patch R 1 ∩ closedStrip, (J R z).IsInvertible)
    (hNorm : ∀ᶠ R : ℝ in atTop, ∀ i, ∀ z ∈ patch R i ∩ openStrip,
      ‖toWhole R i z‖ ≤ M₀ ∧ ‖fderiv ℝ (toWhole R i) z‖ ≤ M₁ ∧
      ‖fromWhole R i z‖ ≤ M₂ ∧ ‖fderiv ℝ (fromWhole R i) z‖ ≤ M₃)
    (hCompare : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ i, ∀ᵐ z ∂ν, z ∈ patch R i →
      ‖(stripSmoothWeightSpliceSymbol (coeff R) δ z).comp (stripFibreJetField (toWhole R i) z) -
        (toWhole R i z).comp (localCoeff i (z+(shift R i,0)))‖ ≤ ε) :
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      let P' := chordSplicedPlanes A hσ ψ S T eL eR B R
      ∃ Q₁ : Y →L[ℝ] StripW1p δ P' 4,
        (stripJetOperator δ P' 4 (coeff R)).comp Q₁ = ContinuousLinearMap.id ℝ Y ∧ ‖Q₁‖ ≤ M := by
  let P' := chordSplicedPlanes A hσ ψ S T eL eR B
  let C := 64*cutoffDerivativeBound
  have hC : 0 ≤ C := mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg
  apply exists_uniform_fixedWeight_nativeSplice_rightInverse 4 δ Model P' shift coeff localCoeff Q₀ hQ₀ hA
    (M₀+M₁+C*M₀) M₂ (by positivity) hM₂
  intro ε hε
  let T₀ := max (16 : ℝ) (2*C*M₀/ε)
  filter_upwards [eventually_ge_atTop T₀,hTrace,hSmooth,hNorm,hCompare (ε/2) (half_pos hε)]
    with R hR hT hS hN hComp
  have h16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : 0 < R := by linarith
  have hSmall : (C/R)*M₀ ≤ ε/2 := by
    have h := (le_max_right (16 : ℝ) (2*C*M₀/ε)).trans hR
    have h' := (div_le_iff₀ hε).1 h
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hR₀).2 (by nlinarith only [h'])
  have hMaps := exists_spatialSplice_threeFibreMaps A hσ ψ S T eL eR B h16 hT
    hS.1 hS.2 hM₀ hM₁ hM₂ hM₃ (fun i z hz ↦ (hN i z hz).1)
    (fun i z hz ↦ (hN i z hz).2.1) (fun i z hz ↦ (hN i z hz).2.2.1)
    (fun i z hz ↦ (hN i z hz).2.2.2) 4
  have hModel : spatialSpliceModelPlanes P Q B R =
      fun i ↦ shiftedStripPlanes (Model i) (shift R i) :=
    funext (spatialSpliceModelPlanes_eq_shifted B R)
  rw [hModel] at hMaps
  obtain ⟨b,c,hb,_,hPart,hB⟩ := hMaps
  have hA' : ∀ᵐ z ∂ν, ∀ v : E,
      stripSmoothWeightSpliceSymbol (coeff R) δ z (0,v,0) = v := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae (coeff R) δ,hA R] with z hz ha v
    rw [hz,ha,smul_zero,sub_zero]
  have hBound (i : Fin 3) : ∀ᵐ z ∂ν,
      ‖(stripSmoothWeightSpliceSymbol (coeff R) δ z).comp (stripFibreJetField (b i).toFun z)-
        ((b i).toFun z).comp (localCoeff i (z+(shift R i,0)))‖ ≤ ε := by
    apply (norm_threeStripSource_cutoff_symbol_defect hR₀ i (b i) (patch R i)
      (isOpen_spatialSpliceFramePatch R i) (toWhole R i) (hb i)
      (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR₀ i) ?_
      (stripSmoothWeightSpliceSymbol (coeff R) δ) (localCoeff i) (shift R i)
      (half_pos hε).le hM₀ (fun z hz ↦ (hN i z hz).1) hA' (hComp i)).mono
    · intro z hz
      exact hz.trans (by dsimp only [C] at hSmall; linarith only [hSmall])
    · fin_cases i
      · exact contDiffOn_const
      · exact hS.1.clm_inverse hS.2
      · exact contDiffOn_const
  exact ⟨b,c,hPart,hB,hBound⟩

end JainFirst.Floer.V4
