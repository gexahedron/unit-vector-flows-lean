module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Analysis.RegionalReadoutJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Uniform first jets of the actual preglue/component readout expressions

UNCOMPILED SOURCE CANDIDATE. Outside production, contribution manifests,
and compiler acceptance.

The preglue contributes its original FixedCoefficients, fixed compact
feature set and feature-jet bound. The component contributes its retained
readout at the original state, with the physical jet supplied in the final
application by that same component's end jets. One constant precedes every
FramedSectionAt, its centre, and every longitudinal source shift.

No physical-map equality or zero-residual hypothesis is used for these
analytic bounds. The two finite expressions are not asserted inverse away
from regions of actual physical-map equality. There is no translation of
the weighted completed source in this file: only the displayed finite
readout fields are evaluated at translated source points.
-/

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

/-- A fixed compact finite-reader domain bounds its value and derivative
before any source feature map is chosen. This is a proved calculus helper,
not an assumed comparison-map bound. -/
private theorem exists_uniform_compactReader_firstJet
    {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Φ : Z → V) {K U : Set Z} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hΦ : ContDiffOn ℝ ∞ Φ U) (D : ℝ) :
    ∃ B ≥ (0 : ℝ), ∀ (q : Point → Z),
      ContDiffOn ℝ ∞ q Floer.closedStrip → MapsTo q Floer.closedStrip K →
      (∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ q Floer.closedStrip z‖ ≤ D) →
      ContDiffOn ℝ ∞ (Φ ∘ q) Floer.closedStrip ∧
        ∀ z ∈ Floer.closedStrip, ‖Φ (q z)‖ ≤ B ∧
          ‖fderivWithin ℝ (Φ ∘ q) Floer.closedStrip z‖ ≤ B := by
  obtain ⟨BV, hBV⟩ := hK.exists_bound_of_continuousOn (hΦ.continuousOn.mono hKU)
  obtain ⟨BD, hBD⟩ := hK.exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  let B := max (max 0 BV) (max 0 BD * max 0 D)
  refine ⟨B, (le_max_left 0 BV).trans (le_max_left _ _), fun q hq hRange hD ↦ ?_⟩
  refine ⟨hΦ.comp hq (fun _ hz ↦ hKU (hRange hz)), fun z hz ↦ ?_⟩
  have hqK := hRange hz
  have hqU := hKU hqK
  refine ⟨((hBV _ hqK).trans (le_max_right _ _)).trans (le_max_left _ _), ?_⟩
  have hΦD := ((hΦ.differentiableOn (by simp) (q z) hqU).differentiableAt
    (hU.mem_nhds hqU)).hasFDerivAt
  have hqD := (hq.differentiableOn (by simp) z hz).hasFDerivWithinAt
  rw [(hΦD.comp_hasFDerivWithinAt z hqD).fderivWithin (uniqueDiffOn_closedStrip z hz)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul ((hBD _ hqK).trans (le_max_right _ _))
      ((hD z hz).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)).trans
        (le_max_right _ _))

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

local instance preglueReadoutFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance preglueReadoutJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance preglueReadoutJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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
  {K : ContinuationData form}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

/-- The finite component-to-preglue expression. It is an actual frame
change only where the two displayed physical points agree. -/
def componentToPreglueReadout
    (A : FixedCoefficients incl F) (g : ChartReadoutGeometry incl C)
    {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (x : StripW1p δ C.planes 4) (shift : ℝ) (z : Point) : E →L[ℝ] E :=
  (cobordismFixedBoundary_smoothLeftInverse
    (fiberDerivative A.readout (stripMap W.features z, 0))).comp
      (fiberDerivative g.readout
        (stripMap g.feature (z + (shift, 0)), C.tube.fullBoundedValue x (z + (shift, 0))))

/-- The reversed finite expression. Its uniform bound is derived
independently; invertibility is not asserted outside physical coincidence. -/
def preglueToComponentReadout
    (A : FixedCoefficients incl F) (g : ChartReadoutGeometry incl C)
    {centre : C(Square, M)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (x : StripW1p δ C.planes 4) (shift : ℝ) (z : Point) : E →L[ℝ] E :=
  (cobordismFixedBoundary_smoothLeftInverse
    (fiberDerivative g.readout
      (stripMap g.feature (z + (shift, 0)), C.tube.fullBoundedValue x (z + (shift, 0))))).comp
        (fiberDerivative A.readout (stripMap W.features z, 0))

/-- The fixed preglue readout and the exact retained component state give
one value-and-first-derivative bound before every admissible framed
section, centre and source shift. The preglue need not solve any equation.
No component coordinate-derivative or comparison-field bound is assumed. -/
theorem exists_uniform_preglue_component_readout_bounds
    (A : FixedCoefficients incl F) (g : RetainedReadoutAt incl C x) :
    ∃ B ≥ (0 : ℝ), ∀ (centre : C(Square, M))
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
  refine ⟨max B₀ B₁, hB₀.trans (le_max_left _ _), fun centre W shift ↦ ?_⟩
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

/-- Concrete application to the same selected component witness. Its
original end jets supply the physical-map bound, and all comparison
constants precede every preglue section and shift. No preglue equation
or global physical-map comparison is required. -/
theorem exists_uniform_preglue_component_bounds_atNativeSolution
    (A : FixedCoefficients incl F) (g : ChartReadoutGeometry incl C)
    (hx : x ∈ C.tube.core) {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) componentLower componentUpper componentInput componentOutput)
    (hMap : C.tube.map x = v.map) (hEnd : ContinuationStripFullEndJets v δ) :
    ∃ B ≥ (0 : ℝ), ∀ (centre : C(Square, M))
      (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (shift : ℝ),
      ContDiffOn ℝ ∞ (componentToPreglueReadout A g W x shift) Floer.closedStrip ∧
      ContDiffOn ℝ ∞ (preglueToComponentReadout A g W x shift) Floer.closedStrip ∧
      ∀ z ∈ Floer.closedStrip,
        ‖componentToPreglueReadout A g W x shift z‖ ≤ B ∧
        ‖fderivWithin ℝ (componentToPreglueReadout A g W x shift) Floer.closedStrip z‖ ≤ B ∧
        ‖preglueToComponentReadout A g W x shift z‖ ≤ B ∧
        ‖fderivWithin ℝ (preglueToComponentReadout A g W x shift) Floer.closedStrip z‖ ≤ B :=
  exists_uniform_preglue_component_readout_bounds A (g.atNativeSolution hx v hMap hEnd)

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
