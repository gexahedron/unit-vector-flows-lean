module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedCartesianLinearization
public import JainFirst.Unconditional.ContinuationActualIndex.StripSameLpPrincipalReadback
public import JainFirst.Unconditional.ContinuationActualIndex.FixedNativePotentialContinuity

/-! The exact finite-H weighted derivative supplies the same measured
operator and a bounded continuous native potential for the Fredholm input. -/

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

/-- Package the already constructed original held derivative with its
actual pointwise principal and potential. No replacement of `M₀`, radius
or boundary planes is made, and no spectral or end-rate input is needed. -/
theorem finiteH_fixedCartesian_sameIndexData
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
    (hBg : bg ∈ boundedCompositionDomain U) (Jp : Point → Endo)
    (hDomain : U ×ˢ ball (0 : E) S.radius ⊆
      JainFirst.Pairwise.NativeSelectedContinuationSection.domain q Oa) :
    let D := translatedData Kplus Kminus bplus bminus T c
    let J := continuationSpatialAmbientStructure i normalize D.complexStructure
    let V : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦
      continuationSpatialAmbientHamiltonian (form := form) i normalize
        D.hamiltonian (p.1.2, p.2)
    let N (z : Point) := nativeContinuationJetCoefficientPair q clock J V
      (tag, (χ z, fderivWithin ℝ χ closedStrip z), (0 : E))
    EqOn (fun z ↦ (N z).1) Jp closedStrip →
    let G (p : FeatureJet × E) := principal q clock J (tag, p)
    let F (p : FeatureJet × E) := zeroth q clock J V (tag, p)
    ∃ (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : E) S.radius))
      (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) S.radius)),
      let Ψ := S.spatialSection bg U hU G F hG hF
      ∃ M₀ : Lp (RawJet →L[ℝ] E) ∞ ν,
        ContDiffOn ℝ ∞ Ψ S.region ∧
        HasFDerivAt Ψ (stripJetOperator δ planes 4 M₀) 0 ∧
        fderiv ℝ Ψ 0 = stripJetOperator δ planes 4 M₀ ∧
        (∀ᵐ z ∂ν, ∀ j : RawJet, M₀ z j = j.2.1 + Jp z j.2.2 + (N z).2 j.1) ∧
        ContinuousOn (fun z ↦ (N z).2) closedStrip ∧
        (∃ B ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖(N z).2‖ ≤ B) ∧
        (∀ b ∈ S.core, Ψ b =ᵐ[ν] fun z ↦
          Real.exp (δ * |z.1|) • S.frame b z (continuationNativeResidual D (S.map b) z)) := by
  intro D J V N hPrincipal G F
  obtain ⟨hG,hF,M₀,hΨ,hD,hM,hRes⟩ :=
    finiteH_fixedCartesianLinearization Kplus Kminus bplus bminus hT c u S hMap hω i
      normalize hOa hN hiOa hleft q hq clock hCl χ hχ hClock hRead tag bg U hU hBgJet hBg hDomain
  have hDer := hD.fderiv
  have hReadM := stripCRJetCoefficient_sameLp_principal_readback M₀ N Jp hM hPrincipal
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ Oa) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize D.complexStructure
      hOa i.contMDiff hN
  have hV : ContDiffOn ℝ ∞ V (univ ×ˢ Oa) := by
    let read : (HilbertParameters × Point) × Ambient → Point × Ambient :=
      fun p ↦ (p.1.2, p.2)
    have hReadSmooth : ContDiff ℝ ∞ read := contDiff_fst.snd.prodMk contDiff_snd
    have hV₀ : ContDiffOn ℝ ∞
        (continuationSpatialAmbientHamiltonian (form := form) i normalize D.hamiltonian)
        (univ ×ˢ Oa) :=
      contDiffOn_continuationSpatialAmbientHamiltonian i normalize
        hω i.contMDiff hN D.hamiltonian
    exact hV₀.comp hReadSmooth.contDiffOn (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
  obtain ⟨_,hPotential,hS⟩ :=
    nativeContinuationJetCoefficientPair_fixedPotential_readback q clock hq hCl hOa J V hJ hV
      tag χ bg hU S.radius_pos hBg hBgJet hDomain
  let bg₀ : Point →ᵇ (FeatureJet × E) := fiberFeatureBackground (V := E) bg
  have hBg₀ : closure (range bg₀) ⊆ U ×ˢ ball (0 : E) S.radius :=
    fiberFeatureBackground_mem_domain (V := E) bg hBg S.radius_pos
  have hFactor := S.spatialHadamard_smooth U hU F hF
  obtain ⟨C,hC⟩ := bg₀.isBounded_range.isCompact_closure.exists_bound_of_continuousOn
    (hFactor.continuousOn.mono hBg₀)
  refine ⟨hG,hF,M₀,hΨ,hD,hDer,hReadM,hS,?_,hRes⟩
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz
  have hp : (N z).2 = fiberHadamardFactor F (bg₀ z) := hPotential hz
  rw [hp]
  exact (hC (bg₀ z) (subset_closure (mem_range_self z))).trans (le_max_left _ _)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_fixedCartesian_sameIndexData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedCartesian_sameIndexData

end JainFirst.Unconditional.ContinuationActualIndex
