module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
public import JainFirst.Analysis.RelativeJetSection

import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryOffset
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Strong continuity of the same original exponentially weighted
preglue offset. The fixed support takes the exact finite residual at
zero into the original L4 target by a bounded operator; no separate
neck-dependent extension, convergence of moving measures, or weighted
derivative estimate is used. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

local instance forwardOffsetFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))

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
  (B : Bool → Submodule ℝ E)

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "a" => (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
local notation "b" => (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S T eL eR B ℓ)
local notation "Φ" ℓ:max => (DirectSplice.coordinate ψ S T eL eR ℓ)
local notation "Γ" ℓ:max => (DirectSplice.movingFrame ψ S T eL eR ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)
local notation "ClosedBuffer" => (Set.prod (Icc (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Middle" => (Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Window" => (Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1))

section OffsetReadout
/-- The closed fixed neck containing the support of the physical offset. -/
@[expose] def cylindricalOffsetWindow : Set Point := Set.prod (Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1)

private theorem memLp_cylindricalOffsetWeight (δ : ℝ) :
    MemLp (cylindricalOffsetWindow.indicator
      (fun z : Point ↦ Real.exp (δ * |z.1|))) 4 ν := by
  have hK : IsCompact cylindricalOffsetWindow := isCompact_Icc.prod isCompact_Icc
  have hw : Continuous (fun z : Point ↦ Real.exp (δ * |z.1|)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  have hFinite : ν cylindricalOffsetWindow < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  have : IsFiniteMeasure ((ν).restrict cylindricalOffsetWindow) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hFinite⟩
  exact (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
    (MemLp.of_bound (hw.continuousOn.aestronglyMeasurable hK.measurableSet) M
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hM)))

/-- The fixed scalar weight, realized in the same original strip measure. -/
private def cylindricalOffsetWeight (δ : ℝ) : Lp ℝ 4 ν :=
  (memLp_cylindricalOffsetWeight δ).toLp
    (cylindricalOffsetWindow.indicator (fun z : Point ↦ Real.exp (δ * |z.1|)))

private theorem cylindricalOffsetWeight_ae (δ : ℝ) :
    (cylindricalOffsetWeight δ : Point → ℝ) =ᵐ[ν]
      cylindricalOffsetWindow.indicator (fun z : Point ↦ Real.exp (δ * |z.1|)) :=
  (memLp_cylindricalOffsetWeight δ).coeFn_toLp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical weighted compact-neck inclusion into the original
`L⁴` target, as a continuous linear map. -/
private def cylindricalOffsetMap (δ : ℝ) : (Point →ᵇ E) →L[ℝ] StripLp (E := E) 4 :=
  (applyWeightedCoefficient (V := E) (cylindricalOffsetWeight δ)).comp
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.compLeftContinuousBounded Point)

private theorem cylindricalOffsetMap_ae (δ : ℝ) (f : Point →ᵇ E) :
    (cylindricalOffsetMap δ f : Point → E) =ᵐ[ν]
      fun z ↦ cylindricalOffsetWindow.indicator
        (fun w : Point ↦ Real.exp (δ * |w.1|)) z • f z := by
  filter_upwards [applyWeightedCoefficient_ae (V := E)
    (cylindricalOffsetWeight δ)
    ((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.compLeftContinuousBounded Point f),
    cylindricalOffsetWeight_ae δ] with z hz hw
  change cylindricalOffsetMap δ f z =
    (cylindricalOffsetWeight δ z) • f z at hz
  exact hz.trans (by rw [hw])

end OffsetReadout

local notation "K" => (cylindricalOffsetWindow)

/-- The selected offset is continuous in the actual weighted target
once the selected finite background is norm-continuous. The support
is the defining indicator of the literal moving-weighted readout of
that exact packet, not an auxiliary choice. Only agreement of the
background on the physical strip is needed. -/
theorem continuous_cylindrical_retainedOffset_of_exactBackground
    {α X : Type} [TopologicalSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (len : α → ℝ) {F₀ F₁ : Feat × E → E} {ρ : ℝ}
    (m : α → Point →ᵇ TimedJet) (offset : α → Target)
    (M₀ : α → Lp (E × E × E →L[ℝ] E) (⊤ : ℝ≥0∞) ν)
    (U : ∀ p, SpatialStripTube I (M := M) δ (P (len p)))
    (E₀ : ∀ p, Dom (len p) → Target) (D : ∀ p, Dom (len p) →L[ℝ] Target)
    (hPack : ∀ p, RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ (len p) ρ
      (U p) (m p) (offset p) (E₀ p) (D p) (M₀ p))
    (O : Set X) (hO : IsOpen O) (f : X → E) (hf : ContDiffOn ℝ ∞ f O)
    (β : α → Point →ᵇ X) (hβ : Continuous β)
    (hRange : ∀ p, β p ∈ boundedCompositionDomain O)
    (hRead : ∀ p, ∀ z ∈ openStrip, z ∈ K →
      f (β p z) = literalPiecewiseCoefficient (shiftedCoefficientBackground C₀.background (len p))
        (m p) (shiftedCoefficientBackground C₁.background (-(len p)))
        (exteriorZeroth eL C₀.zerothResidual)
        (TimedCoefficients.zeroth (compactChordSplice F₀ F₁ eL eR)
          (cobordismFixedBoundary_endComplex A ψ))
        (exteriorZeroth eR C₁.zerothResidual) z 0)
    [ProperSpace X] : Continuous offset := by
  let c (p : α) : Point →ᵇ E := boundedOpenComposition f O hf.continuousOn (β p)
  have hc : Continuous c :=
    (contDiffOn_boundedOpenComposition hO hf).continuousOn.comp_continuous hβ hRange
  let Q (p : α) := cylindricalOffsetMap (E := E) δ (c p)
  have hQ : Continuous Q := (cylindricalOffsetMap (E := E) δ).continuous.comp hc
  apply hQ.congr
  intro p
  apply Lp.ext
  obtain ⟨_,_,_,_,hZero,hOff,_,_,_,hState,_,_,_⟩ := hPack p
  have hEq := hState 0 (U p).zero_mem_region
  rw [hZero] at hEq
  have h0jet : ((0 : Dom (len p)).val : Point → E × E × E) =ᵐ[ν] 0 := by
    exact Lp.coeFn_zero (E × E × E) 4 ν
  filter_upwards [cylindricalOffsetMap_ae δ (c p),hEq,hOff,openStrip_ae,h0jet]
      with z hq h0 hoff ho hzJet
  by_cases hk : z ∈ K
  · have hC : c p z = f (β p z) := boundedOpenComposition_apply f O hf.continuousOn (hRange p) z
    rw [hq,indicator_of_mem hk,hC,hRead p z ho hk]
    rw [hzJet] at h0
    simpa only [FunLike.coe_zero, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero,
      zero_add,add_zero] using h0.symm
  · have hNo : z ∉ Window := fun hz ↦ hk ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
    rw [hq,indicator_of_notMem hk,zero_smul,hoff,DirectResidual.movingWeightedOffset,
      indicator_of_notMem hNo]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuous_cylindrical_retainedOffset_of_exactBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuous_cylindrical_retainedOffset_of_exactBackground
