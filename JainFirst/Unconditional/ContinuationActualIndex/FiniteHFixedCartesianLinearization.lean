module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedCartesianReadback
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeFrozenDisplacementSlot
public import JainFirst.Native.StripAnalysis.CRCoefficientCore

/-!
The actual fixed finite-H state section and its completed weighted derivative.
The physical chart, its original full-radius coefficient box, and the two
original ends are supplied. The operator is constructed on that same chart;
no joint parameter family or spectral assertion is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E Ambient X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Ambient] [NormedSpace ℝ Ambient] [FiniteDimensional ℝ Ambient]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "FeatureJet" => (X × (Point →L[ℝ] X))
local notation "RawJet" => (E × E × E)
local notation "Endo" => (E →L[ℝ] E)
local instance : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
local instance : ProperSpace FeatureJet := FiniteDimensional.proper ℝ FeatureJet
local instance : ProperSpace E := FiniteDimensional.proper ℝ E

/-- Differentiate the original held state and realize its actual weighted
operator on the literal completed three-slot carrier. On the very same
smooth core the nonlinear section is the original framed residual. -/
theorem finiteH_fixedCartesianLinearization
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
    (c : HilbertParameters × HilbertParameters)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus T c)
      lower upper input output)
    (S : SpatialStripTube I (M := M) δ planes) (hMap : S.map 0 = u.map)
    (hω : form.IsNondegenerate)
    (i : SmoothEmbedding I 𝓘(ℝ, Ambient) ∞ M Ambient)
    (normalize : Ambient → M) {Oa : Set Ambient} (hOa : IsOpen Oa)
    (hN : ContMDiffOn 𝓘(ℝ, Ambient) I ∞ normalize Oa)
    (hiOa : MapsTo i univ Oa) (hleft : LeftInverse normalize i)
    (q : X × E → Ambient) (hq : ContDiff ℝ ∞ q)
    (clock : X → Point) (hCl : ContDiff ℝ ∞ clock)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (hClock : ∀ z ∈ closedStrip, clock (χ z) = (continuationBoundedLength (T+1) z.1, z.2))
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius,
      q (χ z, x) = i (S.tube (z, x)))
    (tag : HilbertParameters)
    (bg : Point →ᵇ FeatureJet) (U : Set FeatureJet) (hU : IsOpen U)
    (hBgJet : ∀ z ∈ closedStrip, bg z = (χ z, fderivWithin ℝ χ closedStrip z))
    (hBg : bg ∈ boundedCompositionDomain U)
    (hDomain : U ×ˢ ball (0 : E) S.radius ⊆
      JainFirst.Pairwise.NativeSelectedContinuationSection.domain q Oa) :
    let D := translatedData Kplus Kminus bplus bminus T c
    let J := continuationSpatialAmbientStructure i normalize D.complexStructure
    let V : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦
      continuationSpatialAmbientHamiltonian (form := form) i normalize
        D.hamiltonian (p.1.2, p.2)
    let G (p : FeatureJet × E) := principal q clock J (tag, p)
    let F (p : FeatureJet × E) := zeroth q clock J V (tag, p)
    ∃ (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : E) S.radius))
      (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) S.radius)),
      let Ψ := S.spatialSection bg U hU G F hG hF
      let C (z : Point) := nativeContinuationJetCoefficientPair q clock J V
        (tag, (χ z, fderivWithin ℝ χ closedStrip z), (0 : E))
      ∃ M₀ : Lp (RawJet →L[ℝ] E) ∞ ν,
        ContDiffOn ℝ ∞ Ψ S.region ∧
        HasFDerivAt Ψ (stripJetOperator δ planes 4 M₀) 0 ∧
        (∀ᵐ z ∂ν, ∀ j : RawJet, M₀ z j = j.2.1 + (C z).1 j.2.2 + (C z).2 j.1) ∧
        (∀ b ∈ S.core, Ψ b =ᵐ[ν] fun z ↦
          Real.exp (δ * |z.1|) • S.frame b z (continuationNativeResidual D (S.map b) z)) := by
  dsimp only
  let D := translatedData Kplus Kminus bplus bminus T c
  let J := continuationSpatialAmbientStructure i normalize D.complexStructure
  let V₀ := continuationSpatialAmbientHamiltonian (form := form) i normalize D.hamiltonian
  let V : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦ V₀ (p.1.2, p.2)
  let G (p : FeatureJet × E) := principal q clock J (tag, p)
  let F (p : FeatureJet × E) := zeroth q clock J V (tag, p)
  let β (z : Point) : FeatureJet := (χ z, fderivWithin ℝ χ closedStrip z)
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ Oa) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize D.complexStructure
      hOa i.contMDiff hN
  have hV : ContDiffOn ℝ ∞ V (univ ×ˢ Oa) := by
    let read : (HilbertParameters × Point) × Ambient → Point × Ambient :=
      fun p ↦ (p.1.2, p.2)
    have hReadSmooth : ContDiff ℝ ∞ read := contDiff_fst.snd.prodMk contDiff_snd
    have hV₀ : ContDiffOn ℝ ∞ V₀ (univ ×ˢ Oa) :=
      contDiffOn_continuationSpatialAmbientHamiltonian i normalize
        hω i.contMDiff hN D.hamiltonian
    exact hV₀.comp hReadSmooth.contDiffOn (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  have hCoeffs := contDiffOn_coefficients q clock hq hCl hJ hV
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : E) S.radius) :=
    (contDiffOn_coeff_freeze tag hCoeffs.1).mono hDomain
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) S.radius) :=
    (contDiffOn_coeff_freeze tag hCoeffs.2).mono hDomain
  have hCartesian := finiteH_fixedCartesianReadback Kplus Kminus bplus bminus hT c
    u S hMap i normalize hOa hN hiOa hleft q hq clock χ hχ hClock hRead tag
  have hOff (z : Point) (hz : z ∈ openStrip) (x : E) (hx : x ∈ ball 0 S.radius) :
      G (bg z, x) = S.continuationPrincipalInFrame D z x ∧
      F (bg z, x) = S.continuationZerothResidualInFrame D z x := by
    rw [hBgJet z (Ioo_subset_Icc_self hz)]
    exact hCartesian.2 z hz x hx
  have hAtZero (z : Point) : (bg z, (0 : E)) ∈ U ×ˢ ball (0 : E) S.radius :=
    ⟨hBg (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
  let J₀ (z : Point) : Endo := G (bg z, 0)
  let B₀ (z : Point) : Endo := fiberHadamardFactor F (bg z, 0)
  have hFactor := S.spatialHadamard_smooth U hU F hF
  have hJ₀ : Continuous J₀ :=
    hG.continuousOn.comp_continuous (bg.continuous.prodMk continuous_const) hAtZero
  have hB₀ : Continuous B₀ :=
    hFactor.continuousOn.comp_continuous (bg.continuous.prodMk continuous_const) hAtZero
  let bg₀ : Point →ᵇ (FeatureJet × E) := fiberFeatureBackground (V := E) bg
  have hBg₀ : closure (range bg₀) ⊆ U ×ˢ ball (0 : E) S.radius :=
    fiberFeatureBackground_mem_domain (V := E) bg hBg S.radius_pos
  obtain ⟨BJ, hBJ⟩ := bg₀.isBounded_range.isCompact_closure.exists_bound_of_continuousOn
    (hG.continuousOn.mono hBg₀)
  obtain ⟨BB, hBB⟩ := bg₀.isBounded_range.isCompact_closure.exists_bound_of_continuousOn
    (hFactor.continuousOn.mono hBg₀)
  obtain ⟨M₀, hM⟩ := exists_stripCRJetCoefficient_lp J₀ B₀
    hJ₀.continuousOn hB₀.continuousOn (B := BJ) (C := BB)
    (fun z _ ↦ hBJ (bg₀ z) (subset_closure (mem_range_self z)))
    (fun z _ ↦ hBB (bg₀ z) (subset_closure (mem_range_self z)))
  have hL : stripJetOperator δ planes 4 M₀ = S.spatialLinearization bg U hU G F hG hF := by
    apply ContinuousLinearMap.ext
    intro b
    apply Lp.ext
    filter_upwards [stripJetOperator_ae δ planes 4 M₀ b, hM,
      S.spatialLinearization_ae bg U hU G F hG hF hBg b] with z hJet hSymbol hNative
    have hBz : B₀ z = fderiv ℝ (fun x : E ↦ F (bg z, x)) 0 :=
      fiberHadamardFactor_zero F (bg z)
    exact hJet.trans ((hSymbol (b.val z)).trans (by rw [hBz]; exact hNative.symm))
  have hPair (z : Point) (hz : z ∈ closedStrip) :
      let C := nativeContinuationJetCoefficientPair q clock J V (tag, β z, (0 : E))
      C.1 = J₀ z ∧ C.2 = B₀ z := by
    dsimp only
    constructor
    · change principal q clock J (tag, β z, 0) = principal q clock J (tag, bg z, 0)
      rw [show bg z = β z from hBgJet z hz]
    · have hβ : (β z, (0 : E)) ∈
          JainFirst.Pairwise.NativeSelectedContinuationSection.domain q Oa := by
        rw [← show bg z = β z from hBgJet z hz]
        exact hDomain (hAtZero z)
      rw [nativeContinuationJetCoefficientPair_frozenDisplacementDerivative
        q clock hq hCl hOa J V hJ hV tag (β z) hβ]
      change fderiv ℝ (fun x : E ↦ zeroth q clock J V (tag, β z, x)) 0 =
        fiberHadamardFactor F (bg z, 0)
      rw [fiberHadamardFactor_zero, show bg z = β z from hBgJet z hz]
  have hZeroOpen : EqOn (fun z ↦ F (bg z, 0)) (fun _ ↦ (0 : E)) openStrip := by
    intro z hz
    change F (bg z, 0) = 0
    have hRes : continuationNativeResidual D (S.map 0) z = 0 := by
      rw [hMap]
      exact u.equation z hz
    rw [(hOff z hz 0 (mem_ball_self S.radius_pos)).2,
      S.continuationZerothResidualInFrame_eq_framed_origin D hz, hRes, _root_.map_zero]
  have hFC : Continuous (fun z : Point ↦ F (bg z, 0)) :=
    hF.continuousOn.comp_continuous (bg.continuous.prodMk continuous_const) hAtZero
  have hClosure : closedStrip ⊆ closure openStrip := by
    have ho : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [openStrip]
    have hc : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [closedStrip]
    rw [ho, closure_prod_eq, closure_univ, closure_Ioo zero_ne_one, hc]
  have hZero : ∀ z ∈ closedStrip, F (bg z, 0) = 0 :=
    hZeroOpen.of_subset_closure hFC.continuousOn continuousOn_const
      (fun _ hz ↦ Ioo_subset_Icc_self hz) hClosure
  refine ⟨hG, hF, M₀, S.spatialSection_smooth bg U hU G F hG hF hBg, ?_, ?_, ?_⟩
  · rw [hL]
    exact S.spatialSection_hasFDerivAt_zero bg U hU G F hG hF hBg
  · filter_upwards [hM, openStrip_ae] with z hSymbol hz
    intro j
    have h := hPair z (Ioo_subset_Icc_self hz)
    rw [h.1, h.2]
    exact hSymbol j
  · intro b hb
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hb
    have hAE := S.spatialSection_smoothCore bg U hU G F hG hF hBg hZero ξ b
      (S.core_subset_region hb) hξ hjet
    filter_upwards [hAE, openStrip_ae] with z hFormula hz
    let w : ClosedStripDomain := ⟨z, Ioo_subset_Icc_self hz⟩
    have hx : ξ z ∈ ball 0 S.radius :=
      S.value_smooth ξ b hξ hjet w ▸ S.value_ball (S.core_subset_region hb) w
    have hNative := S.frame_continuationResidual_eq_coefficients D hb ξ hξ hjet hz
    rw [← (hOff z hz (ξ z) hx).1, ← (hOff z hz (ξ z) hx).2] at hNative
    exact hFormula.trans (congrArg (fun x : E ↦ Real.exp (δ * |z.1|) • x) hNative.symm)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_fixedCartesianLinearization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedCartesianLinearization

end JainFirst.Unconditional.ContinuationActualIndex
