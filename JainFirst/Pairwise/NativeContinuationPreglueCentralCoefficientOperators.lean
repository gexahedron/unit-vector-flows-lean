module

public import JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient
public import JainFirst.Pairwise.NativeFramedSectionCentreCoefficient
public import JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientCovariance
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight

/-!
# Actual completed coefficients on the central comparison region

UNCOMPILED RESEARCH CANDIDATE.

The coefficient of the original continuation state is chosen once,
before the neck length. Each literal preglue member then has its actual
bounded centre coefficient. Their full moving-frame identities hold on
the physical central region in both directions. The same original smooth
weight cancels exactly; the component is not translated.

No bounded coefficient or derivative identity is supplied as a premise.
Both are constructed from the original state and section. This result
does not assert a global equation for the preglue or a completed cutoff
commutator estimate outside the central comparison region.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue (ChordFlowCoordinates)
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.MovingFrameWeight
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E Amb F X H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {a : HilbertParameters} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}

local instance centralOperatorFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance centralOperatorJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance centralOperatorJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

/-- Choose the original continuation coefficient before every negative
neck, and derive both central moving-frame identities for the actual
completed derivatives at the same weight and the same states. -/
theorem exists_negative_central_completedCoefficient_covariance
    {input : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates P L₀ L₁ middle.val V}
    {w : ContinuationStrip (family.data a) lower upper input middle.val}
    {u : Strip P middle outer}
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane input middle.val}
    {x : StripW1p δ C.planes 4}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (hEnd : ContinuationStripFullEndJets w δ) :
    ∃ N : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x = stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) ∧
      ∀ (R : ℝ) (hR : T.start ≤ R),
        let W := T.frames R hR
        let Fwd := componentToPreglueReadout T.coefficients g W x 0
        let Rev := preglueToComponentReadout T.coefficients g W x 0
        ∃ L : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
          fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
          (∀ᵐ z ∂ν, ∀ v : E, L z (0, v, 0) = v) ∧
          (∀ᵐ z ∂ν, -(R / 2) + 1 < z.1 →
            (stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField Fwd z) =
                (Fwd z).comp (stripSmoothWeightSpliceSymbol N δ z) ∧
            (stripSmoothWeightSpliceSymbol N δ z).comp (stripFibreJetField Rev z) =
                (Rev z).comp (stripSmoothWeightSpliceSymbol L δ z)) := by
  obtain ⟨N, hN, hD, hNds⟩ :=
    (g.atNativeSolution hx w hMap hEnd).exists_stateCoefficient hδ a
  refine ⟨N, hD, hNds, ?_⟩
  intro R hR
  let W := T.frames R hR
  let Fwd := componentToPreglueReadout T.coefficients g W x 0
  let Rev := preglueToComponentReadout T.coefficients g W x 0
  obtain ⟨L, hL, hW, hLds⟩ := W.exists_centreCoefficient
  refine ⟨L, hW, hLds, ?_⟩
  filter_upwards [hN, hL,
    smoothWeight_sameWeight_fibre_defect_ae Fwd L N δ,
    smoothWeight_sameWeight_fibre_defect_ae Rev N L δ,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hNz hLz hFwd hRev hz
  intro hCentral
  have hForward : (L z).comp (stripFibreJetField Fwd z) - (Fwd z).comp (N z) = 0 := by
    apply ContinuousLinearMap.ext
    intro j
    change L z (stripFibreJetField Fwd z j) - Fwd z (N z j) = 0
    rw [hLz _, hNz _]
    exact sub_eq_zero.mpr
      (negative_central_actualFirstJet_covariance T hω g hx hMap hEnd R hR hz hCentral j).1
  have hReverse : (N z).comp (stripFibreJetField Rev z) - (Rev z).comp (L z) = 0 := by
    apply ContinuousLinearMap.ext
    intro j
    change N z (stripFibreJetField Rev z j) - Rev z (L z j) = 0
    rw [hNz _, hLz _]
    exact sub_eq_zero.mpr
      (negative_central_actualFirstJet_covariance T hω g hx hMap hEnd R hR hz hCentral j).2
  exact ⟨sub_eq_zero.mp (hFwd.trans hForward), sub_eq_zero.mp (hRev.trans hReverse)⟩

/-- The positive central comparison uses its original untranslated
continuation state, again choosing its bounded coefficient before R. -/
theorem exists_positive_central_completedCoefficient_covariance
    {output : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates P L₀ L₁ middle.val V}
    {w : ContinuationStrip (family.data a) lower upper middle.val output}
    {u : Strip P outer middle}
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane middle.val output}
    {x : StripW1p δ C.planes 4}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    (hMap : C.tube.map x = w.map) (hEnd : ContinuationStripFullEndJets w δ) :
    ∃ N : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x = stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) ∧
      ∀ (R : ℝ) (hR : T.start ≤ R),
        let W := T.frames R hR
        let Fwd := componentToPreglueReadout T.coefficients g W x 0
        let Rev := preglueToComponentReadout T.coefficients g W x 0
        ∃ L : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
          fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
          (∀ᵐ z ∂ν, ∀ v : E, L z (0, v, 0) = v) ∧
          (∀ᵐ z ∂ν, z.1 < R / 2 - 1 →
            (stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField Fwd z) =
                (Fwd z).comp (stripSmoothWeightSpliceSymbol N δ z) ∧
            (stripSmoothWeightSpliceSymbol N δ z).comp (stripFibreJetField Rev z) =
                (Rev z).comp (stripSmoothWeightSpliceSymbol L δ z)) := by
  obtain ⟨N, hN, hD, hNds⟩ :=
    (g.atNativeSolution hx w hMap hEnd).exists_stateCoefficient hδ a
  refine ⟨N, hD, hNds, ?_⟩
  intro R hR
  let W := T.frames R hR
  let Fwd := componentToPreglueReadout T.coefficients g W x 0
  let Rev := preglueToComponentReadout T.coefficients g W x 0
  obtain ⟨L, hL, hW, hLds⟩ := W.exists_centreCoefficient
  refine ⟨L, hW, hLds, ?_⟩
  filter_upwards [hN, hL,
    smoothWeight_sameWeight_fibre_defect_ae Fwd L N δ,
    smoothWeight_sameWeight_fibre_defect_ae Rev N L δ,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hNz hLz hFwd hRev hz
  intro hCentral
  have hForward : (L z).comp (stripFibreJetField Fwd z) - (Fwd z).comp (N z) = 0 := by
    apply ContinuousLinearMap.ext
    intro j
    change L z (stripFibreJetField Fwd z j) - Fwd z (N z j) = 0
    rw [hLz _, hNz _]
    exact sub_eq_zero.mpr
      (positive_central_actualFirstJet_covariance T hω g hx hMap hEnd R hR hz hCentral j).1
  have hReverse : (N z).comp (stripFibreJetField Rev z) - (Rev z).comp (L z) = 0 := by
    apply ContinuousLinearMap.ext
    intro j
    change N z (stripFibreJetField Rev z j) - Rev z (L z j) = 0
    rw [hNz _, hLz _]
    exact sub_eq_zero.mpr
      (positive_central_actualFirstJet_covariance T hω g hx hMap hEnd R hR hz hCentral j).2
  exact ⟨sub_eq_zero.mp (hFwd.trans hForward), sub_eq_zero.mp (hRev.trans hReverse)⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
