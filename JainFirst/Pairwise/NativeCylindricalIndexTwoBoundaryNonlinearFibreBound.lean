module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryFixedInverse
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySection
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTimedCoefficients
import all JainFirst.Analysis.BoundedOpenComposition
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCompactQuadratic
public import JainFirst.Unconditional.StageGluing.Nonlinear.Estimate.SubBall

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Compact finite parameter capture for the nonlinear correction of
the actual original cylindrical splice on its unchanged weighted domain.
The middle background is globally a clipped read of the original
physical jet, not an arbitrary extension depending on neck length. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local notation "Wide" => (Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1))
local notation "Band" => (Set.prod (Icc (-(7/4) : ℝ) (7/4)) (Icc (0 : ℝ) 1))
local notation "ds" => (((1,0) : Point))
local notation "dt" => (((0,1) : Point))
local instance nonlinearBoundsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)



open TauCeti.Floer
open JainFirst.Unconditional.StageGluing.Nonlinear.Estimate JainFirst.StripGluing

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Whole" => ((ℝ × ℝ) × Jets × TimedJet × Jets)
local notation "Jc" => (cobordismFixedBoundary_endComplex A ψ)

omit [BoundarylessManifold I M] in
/-- The stitched coefficient model of the same original physical section
has one quantitative fibre Lipschitz bound throughout the family.
The compact product uses the two actual fixed original section
backgrounds and the one compact set of selected middle timed jets. The
full weight and both original component charts remain unchanged. -/
theorem exists_retained_stitched_uniformFibreLipschitz
    {F₀ F₁ : Feat × E → E} {U₀ U₁ : Set (Feat × E)} {rChart : ℝ}
    (N : CompactNeckBall (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
      (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix) F₀ F₁ U₀ U₁ eL eR T₀.radius T₁.radius rChart)
    (hChart : ball (0 : E) rChart ⊆ ψ.target)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 C₀.S.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 C₁.S.radius))
    (K : Set TimedJet) (trim : ℝ) (hK : IsCompact K) (hKF : ∀ q ∈ K, q.2.1 ∈ N.features)
    (hKmem : ∀ ℓ z, z ∈ closedStrip → |z.1| ≤ ℓ-trim →
      GrowingJets.actualTimedJet (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
        (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix) ℓ z ∈ K) :
    let Λ := compactChordSplice F₀ F₁ eL eR
    let Um : Set TimedJet := (fun x : TimedJet ↦ x.2.1) ⁻¹' N.features
    let U : Set Whole := (univ : Set (ℝ × ℝ)) ×ˢ C₀.U ×ˢ Um ×ˢ C₁.U
    let G := stitchedCoefficient (exteriorPrincipal eL C₀.principal)
      (TimedCoefficients.principal Λ Jc) (exteriorPrincipal eR C₁.principal)
    let F := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual)
      (TimedCoefficients.zeroth Λ Jc) (exteriorZeroth eR C₁.zerothResidual)
    IsOpen U ∧ ContDiffOn ℝ ∞ G (U ×ˢ ball 0 ρ) ∧ ContDiffOn ℝ ∞ F (U ×ˢ ball 0 ρ) ∧
    ∃ C ≥ (0 : ℝ), ∀ ℓ ≥ trim+2, ∀ m : Point →ᵇ TimedJet,
      (∀ z, m z = GrowingJets.actualTimedJet (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
        (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix) ℓ (coefficientBandClip z)) →
      let β := stitchedCoefficientBackground (X := Jets) (Y := Jets) (Z := TimedJet) (shiftedCoefficientBackground (X := Jets) C₀.background ℓ) m
        (shiftedCoefficientBackground (X := Jets) C₁.background (-ℓ))
      β ∈ boundedCompositionDomain U ∧
      ∀ z x y, x ∈ ball (0 : E) (ρ/2) → y ∈ ball 0 (ρ/2) →
        ‖G (β z,x)-G (β z,y)‖ ≤ C*‖x-y‖ ∧
        ‖fiberHadamardFactor F (β z,x)-fiberHadamardFactor F (β z,y)‖ ≤ C*‖x-y‖ := by
  intro Λ Um U G F
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let K' : Set Whole := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
    closure (range C₀.background) ×ˢ K ×ˢ closure (range C₁.background)
  have hUm : IsOpen Um := N.features_isOpen.preimage (continuous_fst.comp continuous_snd)
  have hU : IsOpen U := isOpen_univ.prod (C₀.U_open.prod (hUm.prod C₁.U_open))
  have hK' : IsCompact K' := (isCompact_Icc.prod isCompact_Icc).prod
    (C₀.background.isBounded_range.isCompact_closure.prod
      (hK.prod C₁.background.isBounded_range.isCompact_closure))
  have hKU : K' ⊆ U := fun _ hz ↦
    ⟨mem_univ _,C₀.background_mem hz.2.1,hKF _ hz.2.2.1,C₁.background_mem hz.2.2.2⟩
  have hMiddle (p : TimedJet × E) (hp : p ∈ Um ×ˢ ball 0 ρ) :
      ContDiffAt ℝ ∞ (TimedCoefficients.principal Λ Jc) p ∧
      ContDiffAt ℝ ∞ (TimedCoefficients.zeroth Λ Jc) p := by
    have hq : p.1.2.1 ∈ N.features := hp.1
    have hx : p.2 ∈ ball (0 : E) N.radius := ball_subset_ball hr hp.2
    have hG := N.displaced p.1.2.1 hq p.2 hx
    have hT := hChart hG.2.2.2.2.1
    have hQN : (p.1.2.1,p.2) ∈ N.features ×ˢ ball 0 N.radius := ⟨hq,hx⟩
    have hTJ : (p.1.1, Λ (p.1.2.1,p.2)) ∈ (univ : Set ℝ) ×ˢ ψ.target := ⟨mem_univ _,hT⟩
    exact TimedCoefficients.contDiffAt_timedCoefficients Λ Jc
      ((N.smooth _ hQN).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hQN))
      ((contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ _ hTJ).contDiffAt
        ((isOpen_univ.prod ψ.open_target).mem_nhds hTJ)) hG.2.2.2.2.2
  obtain ⟨hg₀,hf₀⟩ := exteriorCoefficients_contDiffOn eL C₀.principal C₀.zerothResidual hRad₀
    C₀.principal_smooth C₀.zerothResidual_smooth
  obtain ⟨hg₁,hf₁⟩ := exteriorCoefficients_contDiffOn eR C₁.principal C₁.zerothResidual hRad₁
    C₁.principal_smooth C₁.zerothResidual_smooth
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 ρ) :=
    stitchedCoefficient_contDiffOn hg₀ (fun p hp ↦ (hMiddle p hp).1.contDiffWithinAt) hg₁
  have hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 ρ) :=
    stitchedCoefficient_contDiffOn hf₀ (fun p hp ↦ (hMiddle p hp).2.contDiffWithinAt) hf₁
  obtain ⟨C,hC,hLip⟩ := exists_spatialSplice_fibre_lipschitz_of_compact G F hK' hU hKU hρ hG hF
  refine ⟨hU,hG,hF,C,hC,fun ℓ hℓ m hm ↦ ?_⟩
  let β := stitchedCoefficientBackground (X := Jets) (Y := Jets) (Z := TimedJet) (shiftedCoefficientBackground (X := Jets) C₀.background ℓ) m
    (shiftedCoefficientBackground (X := Jets) C₁.background (-ℓ))
  have hβ (z : Point) : β z ∈ K' := by
    have hBand := coefficientBandClip_mem z
    have hCapture := hKmem ℓ (coefficientBandClip z) hBand.2
      (by linarith [(abs_le.mpr hBand.1 : |(coefficientBandClip z).1| ≤ 7/4)])
    rw [stitchedCoefficientBackground_apply]
    refine ⟨⟨⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩,
      ⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩⟩,?_,?_,?_⟩
    · exact subset_closure (mem_range_self (z+(ℓ,0)))
    · rw [hm z]; exact hCapture
    · exact subset_closure (mem_range_self (z+(-ℓ,0)))
  have hKC : IsClosed K := hK.isClosed
  have hK'Closed : IsClosed K' :=
    (isClosed_Icc.prod isClosed_Icc).prod (isClosed_closure.prod (hKC.prod isClosed_closure))
  refine ⟨(closure_minimal (range_subset_iff.mpr hβ) hK'Closed).trans hKU,?_⟩
  exact fun z x y hx hy ↦ hLip (β z) (hβ z) x y hx hy


end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_stitched_uniformFibreLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retained_stitched_uniformFibreLipschitz
