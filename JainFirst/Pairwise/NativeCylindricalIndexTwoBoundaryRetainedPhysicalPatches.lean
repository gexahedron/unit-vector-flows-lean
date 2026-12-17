module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhysicalPatches
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
import all JainFirst.GluingSpliceComparison

/-! The inverse's growing-middle chart and three patch comparisons are
constructed from the exact selected compact geometric witnesses and the
literal raw derivative of the retained equation at every neck. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.StripGluing
open JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 90000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local instance retainedPatchesFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  (h₀ : ∀ t, u₀ (t,chordStart) ∈ range j₀) (h₁ : ∀ t, u₀ (t,chordFinish) ∈ range j₁)
  (k₀ : ∀ t, v₀ (t,chordStart) ∈ range j₀) (k₁ : ∀ t, v₀ (t,chordFinish) ∈ range j₁)
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr₀.frame h₀ h₁))
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ (cobordismFixedBoundaryTracePlanes j₀ j₁ v₀ Fr₁.frame k₀ k₁))
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)
  (B : Bool → Submodule ℝ E)

local notation "featureL" => (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
local notation "featureR" => (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ)
local notation "Φ" ℓ:max => (DirectSplice.coordinate ψ C₀.S C₁.S eL eR ℓ)
local notation "Γ" ℓ:max => (DirectSplice.movingFrame ψ C₀.S C₁.S eL eR ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)

local notation "Symbol" => (Lp (E × E × E →L[ℝ] E) ∞ ν)
local notation "patch" => (spatialSpliceFramePatch)
local notation "ζ" ℓ:max => (spatialSpliceMiddleFeature left right ℓ)

/-- On one exact retained packet, the physical splice comparisons and
cutoffs have uniform constants at the original selected weight. The
middle interface is the true timed symbol with the very same full
logarithmic weight as the outer/spliced operators. -/
theorem exists_retained_neck_physicalPatches
    {F₀ F₁ : Feat × E → E} {U₀ : Set (Feat × E)} {U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall featureL featureR F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0 : E) T₀.radius → F₀ (featureL q,x) = ψ (T₀.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0 : E) T₁.radius → F₁ (featureR q,x) = ψ (T₁.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0 : E) T₀.radius → (featureL q,x) ∈ U₀ → T₀.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0 : E) T₁.radius → (featureR q,x) ∈ U₁ → T₁.tube (q,x) ∈ ψ.source)
    (hChart : ball (0 : E) rChart ⊆ ψ.target) (hZero : (0 : E) ∈ ψ.target)
    (hFlat : ∀ d, ψ.toOpenPartialHomeomorph.IsImage (if d then range j₁ else range j₀) (B d))
    (hδ : 0 ≤ δ) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 C₀.S.radius ∩ ball 0 T₀.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 C₁.S.radius ∩ ball 0 T₁.radius))
    (K : Set TimedJet) (trim : ℝ) (hK : IsCompact K) (hKF : ∀ y ∈ K, y.2.1 ∈ N.features)
    (hKmem : ∀ ℓ z, z ∈ closedStrip → |z.1| ≤ ℓ-trim →
      GrowingJets.actualTimedJet left right ℓ z ∈ K)
    (hTimedClose : ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ ℓ z, z ∈ openStrip → |z.1| ≤ ℓ-T →
      dist (TimedCoefficients.timedCentreModel (compactChordSplice F₀ F₁ eL eR)
        (cobordismFixedBoundary_endComplex A ψ) (GrowingJets.actualTimedJet left right ℓ z))
        (cobordismFixedBoundary_endComplex A ψ (z.2,0),0,1,0) < ε)
    (m : ℝ → Point →ᵇ TimedJet) (off : ℝ → Target) (coeff : ℝ → Symbol)
    (hA : ∀ ℓ, ∀ᵐ z ∂ν, ∀ x : E, coeff ℓ z (0,x,0) = x)
    (hPack : ∀ᶠ ℓ in atTop, ∃ (U : SpatialStripTube I (M := M) δ (P ℓ))
        (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target),
      RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U (m ℓ) (off ℓ) E₀ D (coeff ℓ))
    (mid : Symbol)
    (hMid : ∀ᵐ z ∂ν, ∀ j : E × E × E, mid z j = j.2.1 +
      cobordismFixedBoundary_endComplex A ψ (z.2,0) j.2.2 - stripWeightLogDerivative δ z.1 • j.1) :
    let localCoeff := (![stripDirectionalSymbol C₀.centreSymbol (-δ),mid,stripDirectionalSymbol C₁.centreSymbol δ] :
      Fin 3 → Symbol)
    ∃ B₀ ≥ (0 : ℝ), ∃ B₁ ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
      CylindricalPhysicalPatchesAt ψ C₀.S C₁.S eL eR B (coeff ℓ) localCoeff ℓ B₀ B₁ ε := by
  intro localCoeff
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let Λ := compactChordSplice F₀ F₁ eL eR
  let Jc := cobordismFixedBoundary_endComplex A ψ
  let Q : ℝ → Point → PairFeature := fun ℓ ↦ ζ ℓ
  let jet : ℝ → Point → TimedJet := GrowingJets.actualTimedJet left right
  have htube₀ (w : Point) (v : E) :
      C₀.S.tube (w,v) = T₀.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← (C₀.S).compactTube_pullback,C₀.compactTube_eq]
  have htube₁ (w : Point) (v : E) :
      C₁.S.tube (w,v) = T₁.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← (C₁.S).compactTube_pullback,C₁.compactTube_eq]
  have hReadL (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₀.radius) :
      F₀ (left w,v) = (C₀.S).coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₀]
    exact hRead₀ _ _ hw
  have hReadR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius) :
      F₁ (right w,v) = (C₁.S).coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₁]
    exact hRead₁ _ _ hw
  have hSourceL (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₀.radius)
      (hm : (left w,v) ∈ U₀) : C₀.S.tube (w,v) ∈ ψ.source := by rw [htube₀]; exact hSource₀ _ _ hw hm
  have hSourceR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius)
      (hm : (right w,v) ∈ U₁) : C₁.S.tube (w,v) ∈ ψ.source := by rw [htube₁]; exact hSource₁ _ _ hw hm
  have hLc := contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr₀ hu
  have hRc := contDiffOn_cobordismFixedBoundary_physicalFeatures i v₀ Fr₁ hv
  obtain ⟨G,_,hGeometry⟩ := exists_retained_neckTube_geometry ψ C₀.S C₁.S featureL featureR N hU₀ hU₁ hF₀ hF₁ hLc hRc
    T₀.radius_pos T₁.radius_pos hReadL hReadR hSourceL hSourceR hChart
  have hG ℓ (hℓ : 2*G ≤ ℓ) := hGeometry ℓ (ℓ/2) (by linarith)
  have hNhood (ℓ : ℝ) (z : Point) (hz : z ∈ patch ℓ 1 ∩ openStrip) :
      Ioo (-(ℓ/2)) (ℓ/2) ×ˢ Ioo (0 : ℝ) 1 ∈ 𝓝 z := by
    have hh : |z.1| < 7*ℓ/16 := hz.1
    have hp : 0 ≤ |z.1| := abs_nonneg _
    apply (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    exact ⟨abs_lt.mp (hh.trans (by linarith)),hz.2⟩
  have hPatchMid (ℓ : ℝ) {z : Point} (hz : z ∈ patch ℓ 1) : z.1 ∈ Ioo (-(ℓ/2)) (ℓ/2) := by
    have hh : |z.1| < 7*ℓ/16 := hz
    have hp : 0 ≤ |z.1| := abs_nonneg _
    exact abs_lt.mp (hh.trans (by linarith))
  have hSmoothQ (ℓ : ℝ) (z : Point) (hz : z ∈ openStrip) : DifferentiableAt ℝ (Q ℓ) z := by
    have hn := (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
    exact (((contDiffOn_spatialSpliceMiddleFeature left right ℓ hLc hRc) z
      (Ioo_subset_Icc_self hz)).contDiffAt (mem_of_superset hn
      (fun _ hw ↦ Ioo_subset_Icc_self hw))).differentiableAt (by simp)
  have hCenterN : ∀ y ∈ K, ContDiffAt ℝ ∞ Λ (y.2.1,0) ∧ (fiberDerivative Λ (y.2.1,0)).IsInvertible := by
    intro y hy
    have hf := hKF y hy
    have h0 := mem_ball_self (x := (0 : E)) N.radius_pos
    exact ⟨(N.smooth _ ⟨hf,h0⟩).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds ⟨hf,h0⟩),
      (N.displaced y.2.1 hf 0 h0).2.2.2.2.2⟩
  have hFrameGerm (ℓ : ℝ) (hℓ : 2*G ≤ ℓ) (z : Point) (hz : z ∈ patch ℓ 1 ∩ openStrip) :
      Γ ℓ =ᶠ[𝓝 z] (fun v : PairFeature ↦ fiberDerivative Λ (v,0)) ∘ Q ℓ := by
    obtain ⟨_,_,_,hf,_,_,_,_,_⟩ := hG ℓ hℓ
    filter_upwards [hNhood ℓ z hz] with w hw
    exact hf w ⟨Ioo_subset_Icc_self hw.1,Ioo_subset_Icc_self hw.2⟩
  have hTimedEq (ℓ : ℝ) (z : Point) (hz : z ∈ openStrip) :
      jet ℓ z = (z.2,Q ℓ z,fderiv ℝ (Q ℓ) z) := by
    have hc : closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
        (fun _ hw ↦ Ioo_subset_Icc_self hw)
    change GrowingJets.actualTimedJet left right ℓ z = _
    rw [GrowingJets.actualTimedJet,fderivWithin_of_mem_nhds hc]
  have hCapture (ℓ : ℝ) (hℓ : 2*trim ≤ ℓ) (z : Point) (hz : z ∈ patch ℓ 1 ∩ openStrip) :
      jet ℓ z ∈ K := by
    have hh := abs_lt.mpr (hPatchMid ℓ hz.1)
    exact hKmem ℓ z (Ioo_subset_Icc_self hz.2) (by linarith)
  obtain ⟨C,hC,hNorm⟩ := exists_cylindricalSplice_patchFrameNorms ψ C₀.S C₁.S eL eR
    Λ Q K hK hCenterN (by
      filter_upwards [eventually_ge_atTop (2*G),eventually_ge_atTop (2*trim)]
        with ℓ hℓ ht z hz
      exact ⟨by rw [← hTimedEq ℓ z hz.2]; exact hCapture ℓ ht z hz,
        hSmoothQ ℓ z hz.2,hFrameGerm ℓ hℓ z hz⟩)
  have hLocal : ∀ n : Fin 3, ∀ᵐ z ∂ν, ∀ v : E, localCoeff n z (0,v,0) = v := by
    intro n
    fin_cases n
    · filter_upwards [stripDirectionalSymbol_ae C₀.centreSymbol (-δ),C₀.centreSymbol_ae] with z hD hC v
      change stripDirectionalSymbol C₀.centreSymbol (-δ) z (0,v,0) = v
      rw [hD,hC]
      simp
    · filter_upwards [hMid] with z hz v
      change mid z (0,v,0) = v
      rw [hz]
      simp
    · filter_upwards [stripDirectionalSymbol_ae C₁.centreSymbol δ,C₁.centreSymbol_ae] with z hD hC v
      change stripDirectionalSymbol C₁.centreSymbol δ z (0,v,0) = v
      rw [hD,hC]
      simp
  have hTrace : ∀ᶠ ℓ in atTop, ∀ d s, |s| ≤ ℓ/2 →
      (P ℓ) d s = (B d).comap ((Γ ℓ) (s,if d then 1 else 0)).toLinearMap := by
    filter_upwards [eventually_ge_atTop (2*G)] with ℓ hℓ
    obtain ⟨hG₀,_,_,_,_,_,_,_,_⟩ := hG ℓ hℓ
    exact cylindricalSplice_growingTrace_eq_common_comap h₀ h₁ k₀ k₁ C₀ C₁
      ψ eL eR B ℓ (ℓ/2) hFlat hG₀
  have hSmooth : ∀ᶠ ℓ in atTop, ContDiffOn ℝ ∞ (Γ ℓ) (patch ℓ 1 ∩ closedStrip) ∧
      ∀ z ∈ patch ℓ 1 ∩ closedStrip, ((Γ ℓ) z).IsInvertible := by
    filter_upwards [eventually_ge_atTop (2*G)] with ℓ hℓ
    obtain ⟨hG₀,_,hSm,_,_,hTarget,_,_,_⟩ := hG ℓ hℓ
    refine ⟨hSm.mono (fun z hz ↦ ⟨hPatchMid ℓ hz.1,hz.2⟩),?_⟩
    intro z hz
    have hz' : z ∈ Icc (-(ℓ/2)) (ℓ/2) ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self (hPatchMid ℓ hz.1),hz.2⟩
    have hEq : (Γ ℓ) z = fderiv ℝ ((Φ ℓ) z) 0 :=
      (DirectSplice.hasFDerivAt_coordinate_zero ψ C₀.S C₁.S eL eR ℓ hz.2
        (hG₀ z hz').1 (hG₀ z hz').2).fderiv.symm
    rw [hEq]
    exact (hTarget z hz' 0 (mem_ball_self (x := (0 : E)) N.radius_pos)).2
  have hOutside : ∀ᶠ ℓ in atTop,
      (∀ᵐ z ∂ν, z ∈ patch ℓ 0 →
        (coeff ℓ z).comp (stripFibreJetField (fun _ : Point ↦ eL.symm.toContinuousLinearMap) z) =
          eL.symm.toContinuousLinearMap.comp (C₀.centreSymbol (z+(ℓ,0)))) ∧
      (∀ᵐ z ∂ν, z ∈ patch ℓ 2 →
        (coeff ℓ z).comp (stripFibreJetField (fun _ : Point ↦ eR.symm.toContinuousLinearMap) z) =
          eR.symm.toContinuousLinearMap.comp (C₁.centreSymbol (z+(-ℓ,0)))) := by
    filter_upwards [hPack,eventually_ge_atTop (16 : ℝ)] with ℓ hP hℓ
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hRaw,_⟩ := hP
    obtain ⟨hL,hR⟩ := literalAssembly_exteriorCentreSymbols_exact C₀ C₁ eL eR ℓ (coeff ℓ)
      (m ℓ) (TimedCoefficients.principal Λ Jc) (TimedCoefficients.zeroth Λ Jc) hRaw
    exact ⟨hL.mono (fun z hz hPatch ↦ hz (by change z.1 < -ℓ/16 at hPatch; linarith)),
      hR.mono (fun z hz hPatch ↦ hz (by change ℓ/16 < z.1 at hPatch; linarith))⟩
  have hRawMiddle : ∀ᶠ ℓ in atTop, ∀ᵐ z ∂ν, z ∈ patch ℓ 1 → ∀ j : E × E × E,
      coeff ℓ z j = j.2.1 + (TimedCoefficients.timedCentreModel Λ Jc (jet ℓ z)).1 j.2.2 +
        (TimedCoefficients.timedCentreModel Λ Jc (jet ℓ z)).2.1 j.1 := by
    filter_upwards [hPack,eventually_ge_atTop (2*G),eventually_ge_atTop (2*trim)]
      with ℓ hP hℓ htm
    obtain ⟨_,_,_,_,_,hM,_,_,_,_,_,_,_,_,hRaw,_⟩ := hP
    obtain ⟨_,hΦ,_,_,hCoord,hTarget,_,hL,hR⟩ := hG ℓ hℓ
    have hClosed : ∀ z ∈ Ioo (-(ℓ/2)) (ℓ/2) ×ˢ Ioo (0 : ℝ) 1,
        z ∈ Icc (-(ℓ/2)) (ℓ/2) ×ˢ Icc (0 : ℝ) 1 :=
      fun z hz ↦ ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩
    have hF (z : Point) (hz : z ∈ Ioo (-(ℓ/2)) (ℓ/2) ×ˢ Ioo (0 : ℝ) 1) : Q ℓ z ∈ N.features :=
      hKF _ (hKmem ℓ z (Ioo_subset_Icc_self hz.2) (by
        have h := abs_lt.mpr hz.1
        linarith))
    have hMid' := certifiedNeck_rawCentreSymbol_eq_timed C₀ C₁ ψ eL eR ℓ featureL featureR N ρ (ℓ/2)
      hρ hr hRad₀ hRad₁ hu hv left right hLc hRc (m ℓ) hM hF
      (hΦ.mono (fun z hz ↦ ⟨⟨hz.1.1,Ioo_subset_Icc_self hz.1.2⟩,hz.2⟩))
      (fun z hz v hx ↦ ⟨hCoord z (hClosed z hz) v hx,hTarget z (hClosed z hz) v hx⟩)
      (fun z hz ↦ hL z (hClosed z hz)) (fun z hz ↦ hR z (hClosed z hz)) (coeff ℓ) hRaw
    filter_upwards [hMid',openStrip_ae] with z hMz hz hPatch
    exact hMz ⟨hPatchMid ℓ hPatch,hz⟩
  have hJc : ContinuousOn (fun t : ℝ ↦ Jc (t,0)) (Icc 0 1) :=
    (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn.comp
      ((continuous_id.prodMk continuous_const).continuousOn) (fun _ _ ↦ ⟨mem_univ _,hZero⟩)
  obtain ⟨CJ,hCJ⟩ := isCompact_Icc.bddAbove_image hJc.norm
  let C' : ℝ := max CJ 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hClose : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop, ∀ z ∈ patch ℓ 1, z ∈ openStrip →
      let m := TimedCoefficients.timedCentreModel Λ Jc (jet ℓ z)
      dist m (Jc (z.2,0),0,1,0) ≤ ε ∧ ((Γ ℓ) z).inverse = m.2.2.1 ∧
        fderiv ℝ (fun y : Point ↦ ((Γ ℓ) y).inverse) z = m.2.2.2 ∧ ‖Jc (z.2,0)‖ ≤ C' := by
    intro ε hε
    obtain ⟨T,_,ht⟩ := hTimedClose ε hε
    filter_upwards [eventually_ge_atTop (2*G),eventually_ge_atTop (2*trim),eventually_ge_atTop (2*T)]
      with ℓ hℓ hm hT z hz ho
    have h := abs_lt.mpr (hPatchMid ℓ hz)
    have hT' : |z.1| ≤ ℓ-T := by linarith
    have hj := hCapture ℓ hm z ⟨hz,ho⟩
    obtain ⟨hD,hInv⟩ := hCenterN _ hj
    have ⟨hFr₀,hFr₁⟩ := inverseMovingFrame_eq_timedCentreJet C₀ C₁ ψ eL eR ℓ Λ Jc (Q ℓ)
      z (hFrameGerm ℓ hℓ z ⟨hz,ho⟩) hD hInv (hSmoothQ ℓ z ho)
    rw [← hTimedEq ℓ z ho] at hFr₀ hFr₁
    exact ⟨(ht ℓ z ho hT').le,hFr₀,hFr₁,(hCJ ⟨z.2,Ioo_subset_Icc_self ho,rfl⟩).trans
      (le_max_left _ _)⟩
  have hCmp := cylindricalSplice_uniformLocalComparison ψ C₀.S C₁.S eL eR hδ Λ Jc jet coeff
    C₀.centreSymbol C₁.centreSymbol mid hC' (hOutside.mono fun _ h ↦ h.1) (hOutside.mono fun _ h ↦ h.2)
    hRawMiddle hMid hClose
  have hCut : 0 ≤ cutoffDerivativeBound := cutoffDerivativeBound_nonneg
  refine ⟨C+C+(64*cutoffDerivativeBound)*C,by positivity,C,hC,?_⟩
  exact exists_eventually_cylindricalSplice_physicalPatches ψ C₀.S C₁.S eL eR B coeff localCoeff hA hLocal
    hC hC hC hC hTrace hSmooth hNorm hCmp

omit [I.Boundaryless] in
/-- The actual displaced compact neck ball preserves both genuine curved
side supports on the whole spliced strip. The displacements used in the
middle are the original nonlinear relative-frame displacements from N;
they are not merely the centre-frame linear boundary conditions. -/
theorem retained_neckTube_mem_actual_trace
    {F₀ F₁ : Feat × E → E} {U₀ : Set (Feat × E)} {U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall featureL featureR F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0 : E) T₀.radius → F₀ (featureL q,x) = ψ (T₀.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0 : E) T₁.radius → F₁ (featureR q,x) = ψ (T₁.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0 : E) T₀.radius → (featureL q,x) ∈ U₀ → T₀.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0 : E) T₁.radius → (featureR q,x) ∈ U₁ → T₁.tube (q,x) ∈ ψ.source)
    (hChart : ball (0 : E) rChart ⊆ ψ.target)
    (hFlat : ∀ d, ψ.toOpenPartialHomeomorph.IsImage (if d then range j₁ else range j₀) (B d))
    {ρ : ℝ} (hρN : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 T₀.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 T₁.radius)) :
    ∀ᶠ ℓ in atTop, ∀ (d : Bool) (s : ℝ) (x : E), x ∈ ball (0 : E) ρ → x ∈ (P ℓ) d s →
      DirectSplice.tube ψ C₀.S C₁.S eL eR ℓ ((s,if d then 1 else 0),x) ∈
        (if d then range j₁ else range j₀) := by
  let L : Bool → Set M := fun d ↦ if d then range j₁ else range j₀
  let t := DirectSplice.traceSpliceTime
  have hEdge (b : Bool) (u : ℝ) :
      (stripParameter u,chordParameter (DirectSplice.traceSpliceTime b)) = traceEdgePoint b u := by
    refine Prod.ext rfl ?_
    cases b <;> apply projIcc_of_mem <;> norm_num
  have htube₀ (w : Point) (v : E) :
      C₀.S.tube (w,v) = T₀.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← (C₀.S).compactTube_pullback,C₀.compactTube_eq]
  have htube₁ (w : Point) (v : E) :
      C₁.S.tube (w,v) = T₁.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← (C₁.S).compactTube_pullback,C₁.compactTube_eq]
  have hReadL (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₀.radius) :
      F₀ (left w,v) = (C₀.S).coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₀]
    exact hRead₀ _ _ hw
  have hReadR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius) :
      F₁ (right w,v) = (C₁.S).coordinateTube ψ (w,v) := by
    rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₁]
    exact hRead₁ _ _ hw
  have hSourceL (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₀.radius)
      (hm : (left w,v) ∈ U₀) : C₀.S.tube (w,v) ∈ ψ.source := by rw [htube₀]; exact hSource₀ _ _ hw hm
  have hSourceR (w : Point) (v : E) (hw : v ∈ ball (0 : E) T₁.radius)
      (hm : (right w,v) ∈ U₁) : C₁.S.tube (w,v) ∈ ψ.source := by rw [htube₁]; exact hSource₁ _ _ hw hm
  obtain ⟨trim,_,hFeat⟩ := N.tail_features
  filter_upwards [eventually_ge_atTop (trim+1)] with ℓ hℓ d s x hx hp
  refine DirectSplice.tube_mem_trace ψ C₀.S C₁.S eL eR B ℓ L hRad₀ hRad₁ ?_ ?_ hFlat d s x hx hp ?_
  · intro b u y hy hball
    rw [htube₀,hEdge]
    cases b <;> exact original_compactTube_mem_trace i j₀ j₁ u₀ Fr₀ T₀ h₀ h₁ _ u y hy hball
  · intro b u y hy hball
    rw [htube₁,hEdge]
    cases b <;> exact original_compactTube_mem_trace i j₀ j₁ v₀ Fr₁ T₁ k₀ k₁ _ u y hy hball
  · intro hs h's
    let z := (s,t d)
    let q := (ζ ℓ) z
    let J := (Γ ℓ) z
    let K := DirectSplice.fibreJacobian ψ C₀.S C₁.S ℓ z
    have hQ : q ∈ N.features := by
      change (featureL (stripParameter ((z+(ℓ,0)).1),chordParameter ((z+(ℓ,0)).2)),
        featureR (stripParameter ((z-(ℓ,0)).1),chordParameter ((z-(ℓ,0)).2)),pregluingCutoff s) ∈ N.features
      have hL₂ : (z+((ℓ,0) : Point)).2 = t d := by change t d + 0 = t d; exact add_zero _
      have hR₂ : (z-((ℓ,0) : Point)).2 = t d := by change t d - 0 = t d; exact sub_zero _
      rw [hL₂,hR₂]
      exact hFeat ℓ s (chordParameter (t d)) (by have h := abs_lt.mpr ⟨hs,h's⟩; linarith)
    have hBase := N.base_domain q hQ
    have hd₀ := ((hF₀ _ hBase.1).contDiffAt (hU₀.mem_nhds hBase.1)).differentiableAt (by simp)
    have hd₁ := ((hF₁ _ hBase.2.1).contDiffAt (hU₁.mem_nhds hBase.2.1)).differentiableAt (by simp)
    have hK : K = (fiberDerivative F₀ (q.1,0),fiberDerivative F₁ (q.2.1,0)) :=
      fibreJacobian_eq_finiteFeature_readback ψ C₀.S C₁.S ℓ left right F₀ F₁ T₀.radius_pos T₁.radius_pos
        hReadL hReadR z hd₀ hd₁
    have hJ : J = compactChordSpliceJacobian F₀ F₁ eL eR q := by
      change DirectSplice.movingFrame ψ C₀.S C₁.S eL eR ℓ z = _
      rw [DirectSplice.movingFrame,show DirectSplice.fibreJacobian ψ C₀.S C₁.S ℓ z = _ from hK,JainFirst.StripGluing.cutoff_neg]
      rfl
    have hL₀ : C₀.S.tube ((s+ℓ,t d),0) ∈ ψ.source := by
      simpa only [z,Prod.mk_add_mk,add_zero] using
        hSourceL (z+(ℓ,0)) 0 (mem_ball_self (x := (0 : E)) T₀.radius_pos) hBase.1
    have hR₀ : C₁.S.tube ((s-ℓ,t d),0) ∈ ψ.source := by
      simpa only [z,Prod.mk_sub_mk,sub_zero] using
        hSourceR (z-(ℓ,0)) 0 (mem_ball_self (x := (0 : E)) T₁.radius_pos) hBase.2.1
    have hPL (y : E) : K.1 y ∈ B d ↔ y ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr₀.frame h₀ h₁ d (s+ℓ) := by
      simpa only [K,DirectSplice.fibreJacobian,z,Prod.mk_add_mk,add_zero,t,DirectSplice.traceSpliceTime] using
        original_weightedTube_chartFibre_mem_flat i j₀ j₁ u₀ Fr₀ T₀ h₀ h₁ C₀ ψ B (fun b ↦ by cases b <;> exact hFlat _) d (s+ℓ) hL₀ y
    have hPR (y : E) : K.2 y ∈ B d ↔ y ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ v₀ Fr₁.frame k₀ k₁ d (s-ℓ) := by
      simpa only [K,DirectSplice.fibreJacobian,z,Prod.mk_sub_mk,sub_zero,t,DirectSplice.traceSpliceTime] using
        original_weightedTube_chartFibre_mem_flat i j₀ j₁ v₀ Fr₁ T₁ k₀ k₁ C₁ ψ B (fun b ↦ by cases b <;> exact hFlat _) d (s-ℓ) hR₀ y
    have hD := N.displaced q hQ x (ball_subset_ball hρN hx)
    have hXL : compactChordSpliceLeft F₀ F₁ eL eR (q,x) = (left (z+(ℓ,0)),K.1.inverse (J x)) := by
      rw [hK,hJ]; rfl
    have hXR : compactChordSpliceRight F₀ F₁ eL eR (q,x) = (right (z-(ℓ,0)),K.2.inverse (J x)) := by
      rw [hK,hJ]; rfl
    have hLx : K.1.inverse (J x) ∈ ball 0 T₀.radius := by simpa only [hXL] using hD.2.2.1
    have hRx : K.2.inverse (J x) ∈ ball 0 T₁.radius := by simpa only [hXR] using hD.2.2.2.1
    refine ⟨by change K.1.IsInvertible; rw [hK]; exact hBase.2.2.1,
      by change K.2.IsInvertible; rw [hK]; exact hBase.2.2.2,hPL,hPR,hLx,hRx,?_,?_,?_⟩
    · simpa only [z,Prod.mk_add_mk,add_zero] using hSourceL _ _ hLx (by simpa only [hXL,z,t,Prod.mk_add_mk,add_zero] using hD.1)
    · simpa only [z,Prod.mk_sub_mk,sub_zero] using hSourceR _ _ hRx (by simpa only [hXR,z,t,Prod.mk_sub_mk,sub_zero] using hD.2.1)
    · have hEq := coordinate_eq_finiteFeature_readback ψ C₀.S C₁.S eL eR ℓ left right F₀ F₁
        T₀.radius_pos T₁.radius_pos hReadL hReadR z x hd₀ hd₁ hD.2.2.1 hD.2.2.2.1
      change DirectSplice.coordinate ψ C₀.S C₁.S eL eR ℓ z x ∈ ψ.target
      rw [hEq]
      exact hChart hD.2.2.2.2.1

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neck_physicalPatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_neck_physicalPatches

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.retained_neckTube_mem_actual_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.retained_neckTube_mem_actual_trace
