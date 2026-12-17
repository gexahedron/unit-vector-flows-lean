module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryThreePatch
public import JainFirst.Native.StripAnalysis.StripFixedWeightAsymptoticSplice

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryThreePatch

/-! The exact noncompact cylindrical three-patch maps give a uniformly
bounded right inverse in the original chosen positive weight, once the
two selected directional and one selected stationary inverses are
supplied. No independent rate or upper weight cap is used. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 5900000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ E)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) ∞ ν)
local notation "Y" => StripLp (E := E) 4
local notation "patch" => spatialSpliceFramePatch

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)

local notation "J" => (DirectSplice.movingFrame ψ S T eL eR)
local notation "toWhole" => (fun R i ↦ spatialSpliceToWholeFrame eL eR (J R) i)
local notation "fromWhole" => (fun R i ↦ spatialSpliceFromWholeFrame eL eR (J R) i)
local notation "Model" => (![P,(fun side _ ↦ B side),Q] : Fin 3 → PlaneField)
local notation "shift" => (fun R : ℝ ↦ (![R,0,-R] : Fin 3 → ℝ))

omit [FiniteDimensional ℝ E] in
omit [CompleteSpace E] in
private theorem cylindricalSpliceModelPlanes_eq_shifted (R : ℝ) (i : Fin 3) :
    spatialSpliceModelPlanes P Q B R i = shiftedStripPlanes (Model i) (shift R i) := by
  fin_cases i
  · rfl
  · rfl
  · rfl

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Actual fixed-weight right inverse on the same noncompact direct
cylindrical tube and original source traces. The directional and smooth
stationary comparisons do not assume any new upper bound on δ. -/
theorem exists_cylindricalSplice_fixedWeight_rightInverse
    (coeff : ℝ → Symbol) (localCoeff : Fin 3 → Symbol)
    (Q₀ : ∀ i, Y →L[ℝ] StripW1p 0 (Model i) 4)
    (hQ₀ : ∀ i, (stripJetOperator 0 (Model i) 4 (localCoeff i)).comp (Q₀ i) = ContinuousLinearMap.id ℝ Y)
    (hA : ∀ R, ∀ᵐ z ∂ν, ∀ v : E, coeff R z (0,v,0) = v)
    {M₀ M₁ M₂ M₃ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hTrace : ∀ᶠ R : ℝ in atTop, ∀ side s, |s| ≤ R/2 →
      DirectSplice.tracePlanes ψ S T eL eR B R side s = (B side).comap (J R (s,(if side then (1 : ℝ) else 0))).toLinearMap)
    (hSmooth : ∀ᶠ R : ℝ in atTop, ContDiffOn ℝ ∞ (J R) (patch R 1 ∩ closedStrip) ∧
      ∀ z ∈ patch R 1 ∩ closedStrip, (J R z).IsInvertible)
    (hNorm : ∀ᶠ R : ℝ in atTop, ∀ i, ∀ z ∈ patch R i ∩ openStrip,
      ‖toWhole R i z‖ ≤ M₀ ∧ ‖fderiv ℝ (toWhole R i) z‖ ≤ M₁ ∧
      ‖fromWhole R i z‖ ≤ M₂ ∧ ‖fderiv ℝ (fromWhole R i) z‖ ≤ M₃)
    (hCompare : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ i, ∀ᵐ z ∂ν, z ∈ patch R i →
      ‖(stripSmoothWeightSpliceSymbol (coeff R) δ z).comp (stripFibreJetField (toWhole R i) z) -
        (toWhole R i z).comp (localCoeff i (z+(shift R i,0)))‖ ≤ ε) :
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      let P' := DirectSplice.tracePlanes ψ S T eL eR B R
      ∃ Q₁ : Y →L[ℝ] StripW1p δ P' 4,
        (stripJetOperator δ P' 4 (coeff R)).comp Q₁ = ContinuousLinearMap.id ℝ Y ∧ ‖Q₁‖ ≤ M := by
  let P' := DirectSplice.tracePlanes ψ S T eL eR B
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
  have hMaps := exists_cylindricalSplice_threeFibreMaps ψ S T eL eR B h16 hT
    hS.1 hS.2 hM₀ hM₁ hM₂ hM₃ (fun i z hz ↦ (hN i z hz).1)
    (fun i z hz ↦ (hN i z hz).2.1) (fun i z hz ↦ (hN i z hz).2.2.1)
    (fun i z hz ↦ (hN i z hz).2.2.2) 4
  have hModel : spatialSpliceModelPlanes P Q B R =
      fun i ↦ shiftedStripPlanes (Model i) (shift R i) :=
    funext (cylindricalSpliceModelPlanes_eq_shifted B R)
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


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The actual outer slope estimates and the actual timed middle
comparison give the uniform local defect needed by the fixed-weight
right inverse. All three are expressed against the literal original
splice coefficient; the middle symbol includes the full smooth slope. -/
theorem cylindricalSplice_uniformLocalComparison
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hδ : 0 ≤ δ) (Λ : Z × E → E) (J₀ : ℝ × E → (E →L[ℝ] E))
    (q : ℝ → Point → ℝ × (Z × (Point →L[ℝ] Z)))
    (coeff : ℝ → Symbol) (left right mid : Symbol)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ∀ᶠ R : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ patch R 0 →
      (coeff R z).comp (stripFibreJetField (fun _ : Point ↦ eL.symm.toContinuousLinearMap) z) =
        eL.symm.toContinuousLinearMap.comp (left (z+(R,0))))
    (hR : ∀ᶠ R : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ patch R 2 →
      (coeff R z).comp (stripFibreJetField (fun _ : Point ↦ eR.symm.toContinuousLinearMap) z) =
        eR.symm.toContinuousLinearMap.comp (right (z+(-R,0))))
    (hRawMiddle : ∀ᶠ R : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ patch R 1 → ∀ j : Jet,
      coeff R z j = j.2.1 + (TimedCoefficients.timedCentreModel Λ J₀ (q R z)).1 j.2.2 +
        (TimedCoefficients.timedCentreModel Λ J₀ (q R z)).2.1 j.1)
    (hMid : ∀ᵐ z ∂ν, ∀ j : Jet, mid z j = j.2.1 + J₀ (z.2,0) j.2.2 -
      stripWeightLogDerivative δ z.1 • j.1)
    (hCloseMiddle : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ z ∈ patch R 1, z ∈ openStrip →
        let m := TimedCoefficients.timedCentreModel Λ J₀ (q R z)
        dist m (J₀ (z.2,0),0,1,0) ≤ ε ∧
          (J R z).inverse = m.2.2.1 ∧ fderiv ℝ (fun w : Point ↦ (J R w).inverse) z = m.2.2.2 ∧
          ‖J₀ (z.2,0)‖ ≤ C) :
    let localCoeff : Fin 3 → Symbol := ![stripDirectionalSymbol left (-δ),mid,stripDirectionalSymbol right δ]
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ i, ∀ᵐ z ∂ν, z ∈ patch R i →
      ‖(stripSmoothWeightSpliceSymbol (coeff R) δ z).comp (stripFibreJetField (toWhole R i) z) -
        (toWhole R i z).comp (localCoeff i (z+(shift R i,0)))‖ ≤ ε := by
  intro localCoeff ε hε
  let L := ‖eL.symm.toContinuousLinearMap‖+‖eR.symm.toContinuousLinearMap‖
  let τ := min 1 (ε/(6+3*C))
  have hτ : 0 < τ := lt_min zero_lt_one (div_pos hε (by positivity))
  let R₀ := 16*(1+δ*L/ε)
  filter_upwards [hL,hR,hRawMiddle,hCloseMiddle τ hτ,eventually_ge_atTop R₀]
    with R hLeft hRight hRaw hClose hLen
  have hL₀ : 0 ≤ L := by dsimp [L]; positivity
  have hScale : 1+δ*L/ε ≤ R/16 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
    (by simpa only [R₀,mul_comm] using hLen)
  have hLen₁ : 1 ≤ R/16 := (le_add_of_nonneg_right (div_nonneg (mul_nonneg hδ hL₀) hε.le)).trans hScale
  have hPos : 0 < R := by linarith
  have hLarge : δ*L ≤ ε*(R/16) := by
    have hh := (div_le_iff₀ hε).1 (show δ*L/ε ≤ R/16 by linarith)
    simpa only [mul_comm (R/16) ε] using hh
  have hSquare : R/16 ≤ (R/16)^2 := by
    simpa only [one_mul,pow_two] using mul_le_mul_of_nonneg_right hLen₁ (zero_le_one.trans hLen₁)
  have hExt (n : ℝ) (hn : n ≤ L) : (δ/(R/16)^2)*n ≤ ε := by
    have hSq : 0 < (R/16)^2 := by positivity
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hSq).2
      ((mul_le_mul_of_nonneg_left hn hδ).trans (hLarge.trans (mul_le_mul_of_nonneg_left hSquare hε.le)))
  have hMidε : (6+3*C)*τ ≤ ε := by
    have h := (le_div_iff₀ (show 0 < 6+3*C by positivity)).1
      (show τ ≤ ε/(6+3*C) from min_le_right _ _)
    simpa only [mul_comm τ (6+3*C)] using h
  have hd := cylindricalSplice_threeLocalSymbolDefects hPos hδ eL eR (J R) Λ J₀ (q R)
    (coeff R) left right mid hτ.le (min_le_left _ _) hC hLeft hRight hRaw hMid hClose
  intro i
  filter_upwards [hd i] with z hDz hz
  apply (hDz hz).trans
  fin_cases i
  · exact hExt _ (le_add_of_nonneg_right (norm_nonneg _))
  · exact hMidε
  · exact hExt _ (le_add_of_nonneg_left (norm_nonneg _))


omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The uniform norm hypotheses of the real three-patch maps are obtained
from the actual compact timed-jet capture, with exact corresponding
frame germs in the middle and genuine constant alignments outside. -/
theorem exists_cylindricalSplice_patchFrameNorms
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (Λ : Z × E → E) (q : ℝ → Point → Z)
    (K : Set (ℝ × (Z × (Point →L[ℝ] Z)))) (hK : IsCompact K)
    (hF : ∀ p ∈ K,
      ContDiffAt ℝ ∞ Λ (p.2.1,0) ∧ (fiberDerivative Λ (p.2.1,0)).IsInvertible)
    (hCapture : ∀ᶠ R : ℝ in atTop, ∀ z ∈ patch R 1 ∩ openStrip,
      (z.2,q R z,fderiv ℝ (q R) z) ∈ K ∧ DifferentiableAt ℝ (q R) z ∧
        J R =ᶠ[𝓝 z] (fun v : Z ↦ fiberDerivative Λ (v,0)) ∘ q R) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ i, ∀ z ∈ patch R i ∩ openStrip,
      ‖toWhole R i z‖ ≤ C ∧ ‖fderiv ℝ (toWhole R i) z‖ ≤ C ∧
      ‖fromWhole R i z‖ ≤ C ∧ ‖fderiv ℝ (fromWhole R i) z‖ ≤ C := by
  obtain ⟨C,hC,hBd⟩ := TimedCoefficients.exists_timedFrameJets_normBound Λ K hK hF
  let L := max ‖eL.toContinuousLinearMap‖ ‖eL.symm.toContinuousLinearMap‖
  let R' := max ‖eR.toContinuousLinearMap‖ ‖eR.symm.toContinuousLinearMap‖
  let C' := max C (max L R')
  have hC' : 0 ≤ C' := hC.trans (le_max_left _ _)
  have hL : L ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hR : R' ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C',hC',?_⟩
  filter_upwards [hCapture] with R hCap i z hz
  fin_cases i
  · have h₀ : ‖eL.symm.toContinuousLinearMap‖ ≤ C' := (le_max_right _ _).trans hL
    have h₁ : ‖eL.toContinuousLinearMap‖ ≤ C' := (le_max_left _ _).trans hL
    have h₂ : ‖fderiv ℝ (fun _ : Point ↦ eL.toContinuousLinearMap) z‖ ≤ C' := by
      rw [fderiv_const_apply,@norm_zero (Point →L[ℝ] (E →L[ℝ] E)) _]
      exact hC'
    have h₃ : ‖fderiv ℝ (fun _ : Point ↦ eL.symm.toContinuousLinearMap) z‖ ≤ C' := by
      rw [fderiv_const_apply,@norm_zero (Point →L[ℝ] (E →L[ℝ] E)) _]
      exact hC'
    exact ⟨h₀,h₃,h₁,h₂⟩
  · obtain ⟨hp,hq,hJ⟩ := hCap z (by exact hz)
    have h := hBd _ hp
    rw [TimedCoefficients.timedFrameJets_eq_physicalGerm Λ (J R) (q R) z hJ hq (hF _ hp).1 (hF _ hp).2] at h
    rw [Prod.norm_def,Prod.norm_def,Prod.norm_def] at h
    obtain ⟨h₀,hA⟩ := max_le_iff.mp h
    obtain ⟨h₁,hB⟩ := max_le_iff.mp hA
    obtain ⟨h₂,h₃⟩ := max_le_iff.mp hB
    have hCC : C ≤ C' := le_max_left _ _
    exact ⟨h₂.trans hCC,h₃.trans hCC,h₀.trans hCC,h₁.trans hCC⟩
  · have h₀ : ‖eR.symm.toContinuousLinearMap‖ ≤ C' := (le_max_right _ _).trans hR
    have h₁ : ‖eR.toContinuousLinearMap‖ ≤ C' := (le_max_left _ _).trans hR
    have h₂ : ‖fderiv ℝ (fun _ : Point ↦ eR.toContinuousLinearMap) z‖ ≤ C' := by
      rw [fderiv_const_apply,@norm_zero (Point →L[ℝ] (E →L[ℝ] E)) _]
      exact hC'
    have h₃ : ‖fderiv ℝ (fun _ : Point ↦ eR.symm.toContinuousLinearMap) z‖ ≤ C' := by
      rw [fderiv_const_apply,@norm_zero (Point →L[ℝ] (E →L[ℝ] E)) _]
      exact hC'
    exact ⟨h₀,h₃,h₁,h₂⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_cylindricalSplice_fixedWeight_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_cylindricalSplice_fixedWeight_rightInverse

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_uniformLocalComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_uniformLocalComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_cylindricalSplice_patchFrameNorms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_cylindricalSplice_patchFrameNorms
