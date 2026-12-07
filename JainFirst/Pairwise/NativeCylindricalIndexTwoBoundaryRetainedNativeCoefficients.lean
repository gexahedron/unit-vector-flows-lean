module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNativeCoefficients

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
import all JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates

/-! The exact clipped finite readouts equal the original native pair
coefficients on the complete open strip; the preserved chart covers both seams. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local instance retainedCoefficientFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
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

/-- The stitched coefficients of the actual retained weak equation agree
with the native pair coefficients at every displaced value of the
unchanged preglue tube. No equality to just the linearized operator
or only to the zero-section value is used. -/
theorem eventually_retained_neckTube_exact_pairCoefficients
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
    (hChart : ball (0 : E) rChart ⊆ ψ.target) (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    {ρ : ℝ} (hρN : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 C₀.S.radius ∩ ball 0 T₀.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 C₁.S.radius ∩ ball 0 T₁.radius)) :
    ∀ᶠ ℓ in atTop, ∀ (U : SpatialStripTube I (M := M) δ (P ℓ)) (m : Point →ᵇ TimedJet)
      (offset : Target) (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target) (M₀ : Symbol),
      RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U m offset E₀ D M₀ →
      let Jc := cobordismFixedBoundary_endComplex A ψ
      let Λ := compactChordSplice F₀ F₁ eL eR
      let β := stitchedCoefficientBackground (shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₀.background ℓ) m
        (shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₁.background (-ℓ))
      let J := stitchedCoefficient (exteriorPrincipal eL C₀.principal) (TimedCoefficients.principal Λ Jc)
        (exteriorPrincipal eR C₁.principal)
      let Z := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) (TimedCoefficients.zeroth Λ Jc)
        (exteriorZeroth eR C₁.zerothResidual)
      ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) U.radius,
        J (β z,x) = U.pairPrincipalInFrame A z x ∧ Z (β z,x) = U.pairZerothResidualInFrame A z x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace TimedJet := FiniteDimensional.proper ℝ TimedJet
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
  obtain ⟨G',hData⟩ := exists_retainedMiddleCoefficientData A ψ C₀.S C₁.S featureL featureR N hU₀ hU₁ hF₀ hF₁ hLc hRc
    T₀.radius_pos T₁.radius_pos hReadL hReadR hChart
  filter_upwards [eventually_ge_atTop (G+2),eventually_ge_atTop G'] with ℓ hℓ hℓ' U m offset E₀ D M₀ h
  obtain ⟨hρ,hTube,hm,_,_,_,_,_,_,_,_,_,hStitch⟩ := h
  intro Jc Λ β J Z z hz x hx
  let l := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₀.background ℓ
  let r := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₁.background (-ℓ)
  let G₀ := exteriorPrincipal eL C₀.principal
  let G₁ := TimedCoefficients.principal Λ Jc
  let G₂ := exteriorPrincipal eR C₁.principal
  let F₀' := exteriorZeroth eL C₀.zerothResidual
  let F₁' := TimedCoefficients.zeroth Λ Jc
  let F₂' := exteriorZeroth eR C₁.zerothResidual
  have hxρ : x ∈ ball (0 : E) ρ := by simpa only [hρ] using hx
  obtain ⟨hCentre,_,_,_,_,hTarget,_,hLeft,hRight⟩ := hGeometry ℓ 2 hℓ
  obtain ⟨O,m',_,_,_,_,hm',_,hMiddle⟩ := hData ℓ hℓ'
  obtain ⟨hS₀,hS₁⟩ := hStitch z hz x hx
  have hJLit : J (β z,x) = literalPiecewiseCoefficient l m r G₀ G₁ G₂ z x := hS₀
  have hZLit : Z (β z,x) = literalPiecewiseCoefficient l m r F₀' F₁' F₂' z x := hS₁
  rw [hJLit,hZLit]
  by_cases hs : z.1 < -1
  · have hShift : z+(ℓ,0) ∈ openStrip := by
      change z.2 + 0 ∈ Ioo (0 : ℝ) 1
      rwa [add_zero]
    have hGerm : U.tube =ᶠ[𝓝 (z,x)] fun p ↦ C₀.S.tube (p.1+(ℓ,0),eL p.2) := by
      filter_upwards [prod_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Iio (-1 : ℝ) from hs)) (Filter.univ_mem : (univ : Set E) ∈ 𝓝 x)]
        with p hp
      rw [hTube,DirectSplice.tube_left ψ C₀.S C₁.S eL eR ℓ _ hp.1.le]
    have hCov := (C₀.S).pairCoefficients_horizontalShift U eL ℓ A hz hx (hRad₀ hxρ).1 hGerm
    have hOrig := originalCylindricalComponent_coefficients_eq_pair C₀ hu hZero hShift
      (hRad₀ hxρ).1 (hRad₀ hxρ).2
    simpa only [literalPiecewiseCoefficient,ite_eq_left hs,G₀,F₀',l,exteriorPrincipal,exteriorZeroth,
      shiftedCoefficientBackground_apply,hOrig.1,hOrig.2] using And.intro hCov.1.symm hCov.2.symm
  by_cases ht : 1 < z.1
  · have hShift : z+(-ℓ,0) ∈ openStrip := by
      change z.2 + 0 ∈ Ioo (0 : ℝ) 1
      rwa [add_zero]
    have hGerm : U.tube =ᶠ[𝓝 (z,x)] fun p ↦ C₁.S.tube (p.1+(-ℓ,0),eR p.2) := by
      filter_upwards [prod_mem_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Ioi (1 : ℝ) from ht)) (Filter.univ_mem : (univ : Set E) ∈ 𝓝 x)]
        with p hp
      rw [hTube,DirectSplice.tube_right ψ C₀.S C₁.S eL eR ℓ _ hp.1.le,
        show p.1-(ℓ,0) = p.1+(-ℓ,0) by rw [sub_eq_add_neg,Prod.neg_mk,neg_zero]]
    have hCov := (C₁.S).pairCoefficients_horizontalShift U eR (-ℓ) A hz hx (hRad₁ hxρ).1 hGerm
    have hOrig := originalCylindricalComponent_coefficients_eq_pair C₁ hv hZero hShift
      (hRad₁ hxρ).1 (hRad₁ hxρ).2
    simpa only [literalPiecewiseCoefficient,ite_eq_right hs,ite_eq_left ht,G₂,F₂',r,exteriorPrincipal,exteriorZeroth,
      shiftedCoefficientBackground_apply,hOrig.1,hOrig.2] using And.intro hCov.1.symm hCov.2.symm
  have hmid : z.1 ∈ Icc (-(7/4) : ℝ) (7/4) :=
    ⟨by linarith [le_of_not_gt hs],by linarith [le_of_not_gt ht]⟩
  have hzB : z ∈ Icc (-(7/4) : ℝ) (7/4) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨hmid,Ioo_subset_Icc_self hz⟩
  have hM : m z = m' z := (hm hzB).trans (hm' hzB).symm
  have hxN := ball_subset_ball hρN hxρ
  have hWide : z.1 ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hmid.1],by linarith [hmid.2]⟩
  have hChartGerm : U.coordinateTube ψ =ᶠ[𝓝 (z,x)] fun p ↦ (Φ ℓ) p.1 p.2 := by
    have hn := prod_mem_nhds ((isOpen_Ioo.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Ioo (-2 : ℝ) 2 from hWide))
      (isOpen_ball.mem_nhds hxN)
    have hStrip := prod_mem_nhds (stripClosed_mem_nhds hz) (Filter.univ_mem : (univ : Set E) ∈ 𝓝 x)
    filter_upwards [hn,hStrip] with p hp hClosed
    have hw : p.1 ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 := ⟨Ioo_subset_Icc_self hp.1,hClosed.1⟩
    change ψ (U.tube p) = _
    rw [hTube,DirectSplice.tube_eq_buffered_chartCoordinate ψ C₀.S C₁.S eL eR ℓ _ _
      (hLeft p.1 hw p.2 hp.2) (hRight p.1 hw p.2 hp.2)]
    change ψ.toPartialEquiv (ψ.toPartialEquiv.symm _) = _
    exact ψ.toPartialEquiv.right_inv (hTarget p.1 hw p.2 hp.2).1
  have hY : U.tube (z,x) ∈ ψ.source := by
    have hw : z ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1 := ⟨Ioo_subset_Icc_self hWide,Ioo_subset_Icc_self hz⟩
    rw [hTube,DirectSplice.tube_eq_buffered_chartCoordinate ψ C₀.S C₁.S eL eR ℓ z x (hLeft z hw x hxN)
      (hRight z hw x hxN)]
    exact ψ.map_target (hTarget z hw x hxN).1
  have hφ := hChartGerm.self_of_nhds
  have hFibre : chartFibreFDeriv (U.coordinateTube ψ) z x = chartFibreFDeriv (fun p ↦ (Φ ℓ) p.1 p.2) z x :=
    (hChartGerm.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt.tendsto).fderiv_eq
  have hBase : chartBaseFDeriv (U.coordinateTube ψ) z x = chartBaseFDeriv (fun p ↦ (Φ ℓ) p.1 p.2) z x :=
    (hChartGerm.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto).fderiv_eq
  have hActual := zeroHamiltonian_pairCoefficients_eq_coordinateTube U A hZero ψ hz hx hY
  have hFinite := hMiddle z hz hmid x hxN
  simp only [literalPiecewiseCoefficient,ite_eq_right hs,ite_eq_right ht,hM]
  refine ⟨hFinite.2.2.1.trans ?_,hFinite.2.2.2.trans ?_⟩
  · simpa only [hFibre,hφ] using hActual.1.symm
  · simpa only [hFibre,hφ,spatialChartCRResidual,hBase] using hActual.2.symm

omit [BoundarylessManifold I M] in
/-- The stitched original formulas are smooth on the open strip. On the
active interior of the clipping band the backgrounds are the literal
smooth physical first jets. At or beyond either clip boundary the
stitched formula agrees locally with its genuine exterior formula,
so the auxiliary clipping creates no loss of coefficient smoothness. -/
theorem eventually_retained_neckTube_pairCoefficients_smooth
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
    (hChart : ball (0 : E) rChart ⊆ ψ.target)
    {ρ : ℝ} (hρN : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 C₀.S.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 C₁.S.radius)) :
    ∀ᶠ ℓ in atTop, ∀ (U : SpatialStripTube I (M := M) δ (P ℓ)) (m : Point →ᵇ TimedJet)
      (offset : Target) (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target) (M₀ : Symbol),
      RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U m offset E₀ D M₀ →
      let Jc := cobordismFixedBoundary_endComplex A ψ
      let Λ := compactChordSplice F₀ F₁ eL eR
      let β := stitchedCoefficientBackground (shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₀.background ℓ) m
        (shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₁.background (-ℓ))
      let J := stitchedCoefficient (exteriorPrincipal eL C₀.principal) (TimedCoefficients.principal Λ Jc)
        (exteriorPrincipal eR C₁.principal)
      let Z := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) (TimedCoefficients.zeroth Λ Jc)
        (exteriorZeroth eR C₁.zerothResidual)
      ContDiffOn ℝ ∞ (fun w : Point × E ↦ J (β w.1,w.2)) (openStrip ×ˢ ball (0 : E) ρ) ∧
        ContDiffOn ℝ ∞ (fun w : Point × E ↦ Z (β w.1,w.2)) (openStrip ×ˢ ball (0 : E) ρ) := by
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace TimedJet := FiniteDimensional.proper ℝ TimedJet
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
  obtain ⟨G',hData⟩ := exists_retainedMiddleCoefficientData A ψ C₀.S C₁.S featureL featureR N hU₀ hU₁ hF₀ hF₁ hLc hRc
    T₀.radius_pos T₁.radius_pos hReadL hReadR hChart
  filter_upwards [eventually_ge_atTop G'] with ℓ hℓ U m offset E₀ D M₀ h
  obtain ⟨hρ,_,hm,hClip,_,_,_,_,_,_,_,_,hStitch⟩ := h
  intro Jc Λ β J Z
  let l := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₀.background ℓ
  let r := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₁.background (-ℓ)
  let G₀ := exteriorPrincipal eL C₀.principal
  let G₁ := TimedCoefficients.principal Λ Jc
  let G₂ := exteriorPrincipal eR C₁.principal
  let F₀' := exteriorZeroth eL C₀.zerothResidual
  let F₁' := TimedCoefficients.zeroth Λ Jc
  let F₂' := exteriorZeroth eR C₁.zerothResidual
  obtain ⟨O,m',hO,hmO,hG₁,hF₁,hm',hmClip',_⟩ := hData ℓ hℓ
  have he : m = m' := by
    apply BoundedContinuousFunction.ext
    intro z
    exact (hClip z).trans (hmClip' z).symm
  have hMo : m ∈ boundedCompositionDomain O := by rw [he]; exact hmO
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hDom : IsOpen (openStrip ×ˢ ball (0 : E) ρ) := ho.prod isOpen_ball
  have hBg₀ : ContDiffOn ℝ ∞ C₀.background openStrip := by
    have hh : ContDiffOn ℝ ∞ (cobordismFixedBoundary_spatialJetAt i u₀ Fr₀.matrix) closedStrip :=
      hLc.prodMk (hLc.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp))
    exact (hh.congr (fun z hz ↦ C₀.background_exact z hz)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hBg₁ : ContDiffOn ℝ ∞ C₁.background openStrip := by
    have hh : ContDiffOn ℝ ∞ (cobordismFixedBoundary_spatialJetAt i v₀ Fr₁.matrix) closedStrip :=
      hRc.prodMk (hRc.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp))
    exact (hh.congr (fun z hz ↦ C₁.background_exact z hz)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hl : ContDiffOn ℝ ∞ l openStrip := by
    change ContDiffOn ℝ ∞ (fun w : Point ↦ C₀.background (w+(ℓ,0))) openStrip
    exact hBg₀.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun z hz ↦ by change (z+(ℓ,0)).2 ∈ Ioo (0 : ℝ) 1; simpa using hz)
  have hr : ContDiffOn ℝ ∞ r openStrip := by
    change ContDiffOn ℝ ∞ (fun w : Point ↦ C₁.background (w+(-ℓ,0))) openStrip
    exact hBg₁.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun z hz ↦ by change (z+(-ℓ,0)).2 ∈ Ioo (0 : ℝ) 1; simpa using hz)
  have hmBand : ContDiffOn ℝ ∞ m (Ioo (-(7/4) : ℝ) (7/4) ×ˢ Ioo (0 : ℝ) 1) := by
    have hq := contDiffOn_spatialSpliceMiddleFeature left right ℓ hLc hRc
    have hj : ContDiffOn ℝ ∞ (GrowingJets.actualTimedJet left right ℓ) closedStrip :=
      contDiff_snd.contDiffOn.prodMk (hq.prodMk (hq.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)))
    have hs : (Ioo (-(7/4) : ℝ) (7/4) ×ˢ Ioo (0 : ℝ) 1) ⊆ closedStrip :=
      fun z hz ↦ Ioo_subset_Icc_self hz.2
    exact (hj.mono hs).congr (fun z hz ↦ hm ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩)
  have h₀ := exteriorCoefficients_contDiffOn eL C₀.principal C₀.zerothResidual hRad₀
    C₀.principal_smooth C₀.zerothResidual_smooth
  have h₁ := exteriorCoefficients_contDiffOn eR C₁.principal C₁.zerothResidual hRad₁
    C₁.principal_smooth C₁.zerothResidual_smooth
  have hApp₀ (z : Point) (hz : z ∈ openStrip) (x : E) (hx : x ∈ ball (0 : E) ρ) :
      ContDiffAt ℝ ∞ (fun w : Point × E ↦ G₀ (l w.1,w.2)) (z,x) ∧
        ContDiffAt ℝ ∞ (fun w : Point × E ↦ F₀' (l w.1,w.2)) (z,x) := by
    have hx₀ : (l z,x) ∈ C₀.U ×ˢ ball (0 : E) ρ :=
      ⟨C₀.background_mem (subset_closure (mem_range_self (z+(ℓ,0)))),hx⟩
    have hArg := ((hl z hz).contDiffAt (ho.mem_nhds hz)).comp (z,x) contDiffAt_fst |>.prodMk contDiffAt_snd
    have hG : ContDiffAt ℝ ∞ G₀ (l z,x) :=
      (h₀.1 _ hx₀).contDiffAt ((C₀.U_open.prod isOpen_ball).mem_nhds hx₀)
    have hF : ContDiffAt ℝ ∞ F₀' (l z,x) :=
      (h₀.2 _ hx₀).contDiffAt ((C₀.U_open.prod isOpen_ball).mem_nhds hx₀)
    refine ⟨?_,?_⟩
    · change ContDiffAt ℝ ∞ (G₀ ∘ fun w : Point × E ↦ (l w.1,w.2)) (z,x)
      exact hG.comp (z,x) hArg
    · change ContDiffAt ℝ ∞ (F₀' ∘ fun w : Point × E ↦ (l w.1,w.2)) (z,x)
      exact hF.comp (z,x) hArg
  have hApp₁ (z : Point) (hz : z ∈ openStrip) (x : E) (hx : x ∈ ball (0 : E) ρ) :
      ContDiffAt ℝ ∞ (fun w : Point × E ↦ G₂ (r w.1,w.2)) (z,x) ∧
        ContDiffAt ℝ ∞ (fun w : Point × E ↦ F₂' (r w.1,w.2)) (z,x) := by
    have hx₁ : (r z,x) ∈ C₁.U ×ˢ ball (0 : E) ρ :=
      ⟨C₁.background_mem (subset_closure (mem_range_self (z+(-ℓ,0)))),hx⟩
    have hArg := ((hr z hz).contDiffAt (ho.mem_nhds hz)).comp (z,x) contDiffAt_fst |>.prodMk contDiffAt_snd
    have hG : ContDiffAt ℝ ∞ G₂ (r z,x) :=
      (h₁.1 _ hx₁).contDiffAt ((C₁.U_open.prod isOpen_ball).mem_nhds hx₁)
    have hF : ContDiffAt ℝ ∞ F₂' (r z,x) :=
      (h₁.2 _ hx₁).contDiffAt ((C₁.U_open.prod isOpen_ball).mem_nhds hx₁)
    refine ⟨?_,?_⟩
    · change ContDiffAt ℝ ∞ (G₂ ∘ fun w : Point × E ↦ (r w.1,w.2)) (z,x)
      exact hG.comp (z,x) hArg
    · change ContDiffAt ℝ ∞ (F₂' ∘ fun w : Point × E ↦ (r w.1,w.2)) (z,x)
      exact hF.comp (z,x) hArg
  have hAt (z : Point) (x : E) (hz : z ∈ openStrip) (hx : x ∈ ball (0 : E) ρ) :
      ContDiffAt ℝ ∞ (fun w : Point × E ↦ J (β w.1,w.2)) (z,x) ∧
        ContDiffAt ℝ ∞ (fun w : Point × E ↦ Z (β w.1,w.2)) (z,x) := by
    obtain ⟨hLG,hLF⟩ := hApp₀ z hz x hx
    obtain ⟨hRG,hRF⟩ := hApp₁ z hz x hx
    by_cases hBand : z.1 ∈ Ioo (-(7/4) : ℝ) (7/4)
    · have hM : ContDiffAt ℝ ∞ m z :=
        (hmBand z ⟨hBand,hz⟩).contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hBand,hz⟩)
      have hB : (m z,x) ∈ O ×ˢ ball (0 : E) N.radius :=
        ⟨hMo (subset_closure (mem_range_self z)),ball_subset_ball hρN hx⟩
      have hArg := (hM.comp (z,x) contDiffAt_fst).prodMk contDiffAt_snd
      have hGM : ContDiffAt ℝ ∞ G₁ (m z,x) :=
        (hG₁ _ hB).contDiffAt ((hO.prod isOpen_ball).mem_nhds hB)
      have hFM : ContDiffAt ℝ ∞ F₁' (m z,x) :=
        (hF₁ _ hB).contDiffAt ((hO.prod isOpen_ball).mem_nhds hB)
      have hMG : ContDiffAt ℝ ∞ (G₁ ∘ fun w : Point × E ↦ (m w.1,w.2)) (z,x) :=
        hGM.comp (z,x) hArg
      have hMF : ContDiffAt ℝ ∞ (F₁' ∘ fun w : Point × E ↦ (m w.1,w.2)) (z,x) :=
        hFM.comp (z,x) hArg
      have hLam := (contDiff_leftCoefficientWeight.comp (contDiff_fst.comp contDiff_fst)).contDiffAt (x := (z,x))
      have hTau := (contDiff_rightCoefficientWeight.comp (contDiff_fst.comp contDiff_fst)).contDiffAt (x := (z,x))
      have hM' := ((contDiffAt_const (c := (1 : ℝ))).sub hLam).sub hTau
      exact ⟨((hLam.smul hLG).add (hM'.smul hMG)).add (hTau.smul hRG),
        ((hLam.smul hLF).add (hM'.smul hMF)).add (hTau.smul hRF)⟩
    · have he : z.1 < -1 ∨ 1 < z.1 := by
        by_contra! h
        exact hBand ⟨by linarith [h.1],by linarith [h.2]⟩
      have hn := hDom.mem_nhds (show (z,x) ∈ openStrip ×ˢ ball (0 : E) ρ from ⟨hz,hx⟩)
      rcases he with hL | hR
      · have hNear := prod_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Iio (-1 : ℝ) from hL)) (Filter.univ_mem : (univ : Set E) ∈ 𝓝 x)
        have hBoth : ∀ᶠ w : Point × E in 𝓝 (z,x),
          J (β w.1,w.2) = G₀ (l w.1,w.2) ∧ Z (β w.1,w.2) = F₀' (l w.1,w.2) := by
          filter_upwards [hn,hNear] with w hw h
          have hx' : w.2 ∈ ball (0 : E) U.radius := by simpa only [hρ] using hw.2
          have hs : w.1.1 < -1 := h.1
          simpa only [literalPiecewiseCoefficient,ite_eq_left hs] using hStitch w.1 hw.1 w.2 hx'
        exact ⟨hLG.congr_of_eventuallyEq (hBoth.mono fun _ h ↦ h.1),
          hLF.congr_of_eventuallyEq (hBoth.mono fun _ h ↦ h.2)⟩
      · have hNear := prod_mem_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds (show z ∈ Prod.fst ⁻¹' Ioi (1 : ℝ) from hR)) (Filter.univ_mem : (univ : Set E) ∈ 𝓝 x)
        have hBoth : ∀ᶠ w : Point × E in 𝓝 (z,x),
          J (β w.1,w.2) = G₂ (r w.1,w.2) ∧ Z (β w.1,w.2) = F₂' (r w.1,w.2) := by
          filter_upwards [hn,hNear] with w hw h
          have hx' : w.2 ∈ ball (0 : E) U.radius := by simpa only [hρ] using hw.2
          have hs : 1 < w.1.1 := h.1
          have ht : ¬ w.1.1 < -1 := by linarith
          simpa only [literalPiecewiseCoefficient,ite_eq_right ht,ite_eq_left hs] using hStitch w.1 hw.1 w.2 hx'
        exact ⟨hRG.congr_of_eventuallyEq (hBoth.mono fun _ h ↦ h.1),
          hRF.congr_of_eventuallyEq (hBoth.mono fun _ h ↦ h.2)⟩
  exact ⟨fun w hw ↦ (hAt w.1 w.2 hw.1 hw.2).1.contDiffWithinAt,
    fun w hw ↦ (hAt w.1 w.2 hw.1 hw.2).2.contDiffWithinAt⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retained_neckTube_exact_pairCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retained_neckTube_exact_pairCoefficients

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retained_neckTube_pairCoefficients_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.eventually_retained_neckTube_pairCoefficients_smooth
