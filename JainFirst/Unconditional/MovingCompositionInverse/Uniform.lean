module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Analysis.RegionalReadoutJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets

/-! The two comparison readouts are bounded before the neck-dependent branes
and supports are specified. The compact-domain argument of CompactCompositionInverse.Uniform
also controls the varying trace embeddings of a moving composition. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {δ : ℝ} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance movingExteriorReadoutFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance movingExteriorReadoutJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance movingExteriorReadoutJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

variable
  {componentLower componentUpper : ChordInterval → Set M}
  {componentLowerBrane componentUpperBrane : ChordInterval → BraneData I M}
  {componentInput componentOutput : C(ChordInterval, M)}
  {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
    componentLower componentUpper componentLowerBrane componentUpperBrane
    componentInput componentOutput}
  {x : StripW1p δ C.planes 4}
  {input output : C(ChordInterval, M)}

theorem uniform_moving_coordinate_bounds
    (A : FixedCoefficients incl F) (g : RetainedReadoutAt incl C x) :
    ∃ B ≥ (0 : ℝ), ∀ {lower upper : ChordInterval → Set M}
      {lowerBrane upperBrane : ChordInterval → BraneData I M}
      (K : ContinuationData form) (centre : C(Square, M))
      (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (shift : ℝ),
      ContDiffOn ℝ ∞ (componentToPreglueReadout A g.toChartReadoutGeometry W x shift) Floer.closedStrip ∧
      ContDiffOn ℝ ∞ (preglueToComponentReadout A g.toChartReadoutGeometry W x shift) Floer.closedStrip ∧
      ∀ z ∈ Floer.closedStrip,
        ‖componentToPreglueReadout A g.toChartReadoutGeometry W x shift z‖ ≤ B ∧
        ‖fderivWithin ℝ (componentToPreglueReadout A g.toChartReadoutGeometry W x shift)
          Floer.closedStrip z‖ ≤ B ∧
        ‖preglueToComponentReadout A g.toChartReadoutGeometry W x shift z‖ ≤ B ∧
        ‖fderivWithin ℝ (preglueToComponentReadout A g.toChartReadoutGeometry W x shift)
          Floer.closedStrip z‖ ≤ B := by
  obtain ⟨L, hL, hInjL, hRangeL⟩ := g.exists_compact_domain
  obtain ⟨Cχ, hCχ0, hCχ⟩ := g.toChartReadoutGeometry.feature_firstJet_bound
  obtain ⟨Mphys, _, hMphys⟩ := g.readout_firstJet_bound
  obtain ⟨Cξ, hCξ0, hCξ⟩ := RegionalReadoutJets.exists_readout_coordinate_deriv_bound
    g.readout g.readout_smooth (stripMap g.feature) (C.tube.fullBoundedValue x)
    g.toChartReadoutGeometry.feature_smooth g.coordinate_smooth
    hL hInjL hRangeL Cχ Mphys hCχ hMphys
  let V₀ (f : F) := fiberDerivative A.readout (f, (0 : E))
  let V₁ := fiberDerivative g.readout
  have hV₀ : ContDiff ℝ ∞ V₀ :=
    (RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth).comp
      (contDiff_id.prodMk contDiff_const)
  have hV₁ : ContDiff ℝ ∞ V₁ :=
    RegionalReadoutJets.contDiff_readout_fiberDerivative g.readout_smooth
  let U₀ : Set F := {f | Injective (V₀ f)}
  let U₁ : Set (X × E) := {p | Injective (V₁ p)}
  let U := U₀ ×ˢ U₁
  have hU₀ : IsOpen U₀ :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E) (F := Amb)).preimage hV₀.continuous
  have hU₁ : IsOpen U₁ :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E) (F := Amb)).preimage hV₁.continuous
  have hReader₀ : ContDiffOn ℝ ∞
      (fun f ↦ cobordismFixedBoundary_smoothLeftInverse (V₀ f)) U₀ :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV₀.contDiffOn (fun _ hf ↦ hf)
  have hReader₁ : ContDiffOn ℝ ∞
      (fun p ↦ cobordismFixedBoundary_smoothLeftInverse (V₁ p)) U₁ :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV₁.contDiffOn (fun _ hp ↦ hp)
  let Φ₀ (p : F × (X × E)) : E →L[ℝ] E :=
    (cobordismFixedBoundary_smoothLeftInverse (V₀ p.1)).comp (V₁ p.2)
  let Φ₁ (p : F × (X × E)) : E →L[ℝ] E :=
    (cobordismFixedBoundary_smoothLeftInverse (V₁ p.2)).comp (V₀ p.1)
  have hFirst : ContDiffOn ℝ ∞ (Prod.fst : F × (X × E) → F) U :=
    contDiff_fst.contDiffOn
  have hSecond : ContDiffOn ℝ ∞ (Prod.snd : F × (X × E) → X × E) U :=
    contDiff_snd.contDiffOn
  have hFirstRange : MapsTo (Prod.fst : F × (X × E) → F) U U₀ := fun _ hp ↦ hp.1
  have hSecondRange : MapsTo (Prod.snd : F × (X × E) → X × E) U U₁ := fun _ hp ↦ hp.2
  have hΦ₀ : ContDiffOn ℝ ∞ Φ₀ U :=
    (hReader₀.comp hFirst hFirstRange).clm_comp
      ((hV₁.comp contDiff_snd).contDiffOn)
  have hΦ₁ : ContDiffOn ℝ ∞ Φ₁ U :=
    (hReader₁.comp hSecond hSecondRange).clm_comp
      ((hV₀.comp contDiff_fst).contDiffOn)
  have hKU : A.featureSet ×ˢ L ⊆ U := fun _ hp ↦
    ⟨A.readout_injective _ hp.1, hInjL hp.2⟩
  let D := max A.jetBound (max Cχ Cξ)
  obtain ⟨B₀, hB₀, hBound₀⟩ := exists_uniform_compactReader_firstJet Φ₀
    (A.featureSet_compact.prod hL) (hU₀.prod hU₁) hKU hΦ₀ D
  obtain ⟨B₁, hB₁, hBound₁⟩ := exists_uniform_compactReader_firstJet Φ₁
    (A.featureSet_compact.prod hL) (hU₀.prod hU₁) hKU hΦ₁ D
  refine ⟨max B₀ B₁, hB₀.trans (le_max_left _ _), fun _ centre W shift ↦ ?_⟩
  let q₁ (z : Point) := (stripMap g.feature z, C.tube.fullBoundedValue x z)
  let q (z : Point) := (stripMap W.features z, q₁ (z + (shift, 0)))
  have hShift (z : Point) (hz : z ∈ Floer.closedStrip) : z + (shift, 0) ∈ Floer.closedStrip := by
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add, add_zero]
    exact hz
  have hq₁ : ContDiffOn ℝ ∞ q₁ Floer.closedStrip :=
    g.toChartReadoutGeometry.feature_smooth.prodMk g.coordinate_smooth
  have hqShift : ContDiffOn ℝ ∞ (fun z ↦ q₁ (z + (shift, 0))) Floer.closedStrip :=
    hq₁.comp (contDiff_id.add contDiff_const).contDiffOn hShift
  have hq : ContDiffOn ℝ ∞ q Floer.closedStrip := W.features_smooth.prodMk hqShift
  have hRange : MapsTo q Floer.closedStrip (A.featureSet ×ˢ L) := fun z hz ↦
    ⟨W.features_mem (stripParameter z.1, chordParameter z.2), hRangeL (hShift z hz)⟩
  have hDq₁ (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ q₁ Floer.closedStrip z‖ ≤ max Cχ Cξ := by
    have hχD := (g.toChartReadoutGeometry.feature_smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hξD := (g.coordinate_smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hqD := (hχD.prodMk hξD).fderivWithin (uniqueDiffOn_closedStrip z hz)
    change fderivWithin ℝ q₁ Floer.closedStrip z = _ at hqD
    rw [hqD, ContinuousLinearMap.opNorm_prod]
    exact max_le_max (hCχ z hz) (hCξ z hz)
  have hDq (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ q Floer.closedStrip z‖ ≤ D := by
    have hShiftD : fderivWithin ℝ (fun w ↦ q₁ (w + (shift, 0))) Floer.closedStrip z =
        fderivWithin ℝ q₁ Floer.closedStrip (z + (shift, 0)) := by
      rw [fderivWithin_comp_add_right, JainFirst.Native.StripAnalysis.closedStrip_vadd]
    have hPreD := (W.features_smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hCompD := (hqShift.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hqD := (hPreD.prodMk hCompD).fderivWithin (uniqueDiffOn_closedStrip z hz)
    change fderivWithin ℝ q Floer.closedStrip z = _ at hqD
    rw [hqD, ContinuousLinearMap.opNorm_prod, hShiftD]
    exact max_le_max (W.features_deriv_le hz) (hDq₁ _ (hShift z hz))
  obtain ⟨hSmooth₀, hSize₀⟩ := hBound₀ q hq hRange hDq
  obtain ⟨hSmooth₁, hSize₁⟩ := hBound₁ q hq hRange hDq
  refine ⟨hSmooth₀, hSmooth₁, fun z hz ↦ ?_⟩
  exact ⟨(hSize₀ z hz).1.trans (le_max_left _ _),
    (hSize₀ z hz).2.trans (le_max_left _ _),
    (hSize₁ z hz).1.trans (le_max_right _ _),
    (hSize₁ z hz).2.trans (le_max_right _ _)⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
