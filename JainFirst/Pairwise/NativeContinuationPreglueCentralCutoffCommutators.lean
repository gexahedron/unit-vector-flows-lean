module

public import JainFirst.Pairwise.NativeContinuationPreglueCentralCoefficientOperators
public import JainFirst.Pairwise.NativeContinuationPreglueCentralCutoffMaps
public import JainFirst.Native.StripAnalysis.StripLongitudinalCutoffDefect

/-!
# Actual central cutoff commutators for the original continuation state

UNCOMPILED RESEARCH CANDIDATE.

Choose the actual coefficient of the original C,x once, before the neck,
then use the literal central guard and complementary weight on the same
T.frames member. The exact variable-frame coefficient identities and
the scalar cutoff derivative give both completed commutator bounds.

The geometric weight, C,x, parameter, planes, radii and preglue are kept
fixed. Only the completed cutoff operators are used at weight zero,
after the exact original smooth-weight symbol change. No right inverse,
index, phase, zero residual outside the actual central region, or desired
comparison estimate is supplied as a premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField)
open JainFirst.StripGluing (cutoffDerivativeBound cutoffDerivativeBound_nonneg)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Coeff" => Lp ((E × E × E) →L[ℝ] E) ∞ ν

/-- The original smooth weight changes only the value slot. -/
private theorem central_smoothWeight_longitudinal
    (A : Coeff) (δ : ℝ)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0, v, 0) = v) :
    ∀ᵐ z ∂ν, ∀ v : E, stripSmoothWeightSpliceSymbol A δ z (0, v, 0) = v := by
  filter_upwards [stripSmoothWeightSpliceSymbol_ae A δ, hA] with z hz hAz v
  rw [hz (0, v, 0), hAz v]
  simp only [smul_zero, sub_zero]

/-- Apply the existing product-rule estimate to an exact local identity.
The substantive comparison is derived in each actual application below. -/
private theorem central_exactCutoff_commutator
    {P Q : Bool → ℝ → Submodule ℝ E} (b : StripFibreMap P Q)
    (U : Set Point) (hU : IsOpen U) (G : Point → E →L[ℝ] E)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hb : b.toFun = fun z ↦ χ z.1 • G z)
    (hSupp : tsupport (fun z : Point ↦ χ z.1) ⊆ U)
    (hG : ContDiffOn ℝ ∞ G (U ∩ Floer.closedStrip))
    (M N : Coeff) {B k : ℝ} (hB : 0 ≤ B) (hk : 0 ≤ k)
    (hχValue : ∀ s, |χ s| ≤ 1) (hχDeriv : ∀ s, |deriv χ s| ≤ k)
    (hGValue : ∀ z ∈ U ∩ Floer.openStrip, ‖G z‖ ≤ B)
    (hM : ∀ᵐ z ∂ν, ∀ v : E, M z (0, v, 0) = v)
    (hCov : ∀ᵐ z ∂ν, z ∈ U →
      (M z).comp (stripFibreJetField G z) = (G z).comp (N z)) :
    ‖(stripJetOperator 0 Q 4 M).comp (b.sourceMap 0 4) -
      (b.targetMap 4).comp (stripJetOperator 0 P 4 N)‖ ≤ k * B := by
  have hZero : ∀ᵐ z ∂ν, z ∈ U →
      ‖(M z).comp (stripFibreJetField G z) - (G z).comp (N z)‖ ≤ (0 : ℝ) := by
    filter_upwards [hCov] with z hz hzU
    rw [hz hzU, sub_self, norm_zero]
  have hSymbol := norm_longitudinalCutoff_symbol_defect b U hU G χ hχ hb hSupp hG
    (M : Point → (E × E × E) →L[ℝ] E) (N : Point → (E × E × E) →L[ℝ] E)
    (ε := 0) (C := B) (k := k) le_rfl hB hk hχValue hχDeriv hGValue hM hZero
  apply norm_stripJetOperator_fibreMap_commutator_le 0 P Q 4 b M N (mul_nonneg hk hB)
  filter_upwards [hSymbol] with z hz
  simpa only [zero_add] using hz

variable {Amb F X H M V : Type}
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D₀ : Floer.ContinuationData (I := I) (M := M) form}
  {Pminus Pplus : Floer.StripData (I := I) (M := M) form}
  {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {a : HilbertParameters} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : Floer.StripData (I := I) (M := M) form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}

local instance centralCommutatorFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance centralCommutatorJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance centralCommutatorJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

/-- Both actual negative central cutoff commutators are O(1/R), with
the original component coefficient and one common bound chosen before R.
The original derivative identities, full map jets and partition are retained. -/
theorem exists_negative_originalCentral_cutoff_commutators
    {input : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates (I := I) (M := M) (form := form)
      P L₀ L₁ middle.val V}
    {w : Floer.ContinuationStrip (family.data a) lower upper input middle.val}
    {u : Floer.Strip P middle outer}
    (C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane input middle.val)
    (x : StripW1p δ C.planes 4) (g : ChartReadoutGeometry incl C)
    (hx : x ∈ C.tube.core) (hMap : C.tube.map x = w.map)
    (hEnd : ContinuationStripFullEndJets w δ)
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ) :
    ∃ N : Coeff,
      fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x = stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) ∧
      ∃ B > (0 : ℝ), ∀ (R : ℝ), 64 ≤ R → ∀ hR : T.start ≤ R,
        let W := T.frames R hR
        let Fwd := componentToPreglueReadout T.coefficients g W x 0
        let Rev := preglueToComponentReadout T.coefficients g W x 0
        let k := 64 * cutoffDerivativeBound / R
        ∃ L : Coeff,
          fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
          (∀ᵐ z ∂ν, ∀ v : E, L z (0, v, 0) = v) ∧
          ∃ A : StripFibreMap C.planes W.planes, ∃ D : StripFibreMap W.planes C.planes,
            A.toFun = (fun z ↦ negativeCentralGuard R z.1 • Fwd z) ∧
            D.toFun = (fun z ↦ (1 - negativeWeight R z.1) • Rev z) ∧
            (∀ z ∈ Floer.openStrip,
              ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
              ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
            ‖A.sourceMap 0 4‖ ≤ B ∧ ‖D.sourceMap 0 4‖ ≤ B ∧
            ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
            (∀ z ∈ Floer.closedStrip, ∀ v : E,
              A.toFun z (D.toFun z v) = (1 - negativeWeight R z.1) • v) ∧
            ‖(stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ)).comp
                  (A.sourceMap 0 4) -
                (A.targetMap 4).comp
                  (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ))‖ ≤ k * B ∧
            ‖(stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).comp
                  (D.sourceMap 0 4) -
                (D.targetMap 4).comp
                  (stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ))‖ ≤ k * B := by
  obtain ⟨N, hN, hNds, hCoefficients⟩ :=
    exists_negative_central_completedCoefficient_covariance T hω hδ g hx hMap hEnd
  obtain ⟨Bcut, _hBcut, hCuts⟩ :=
    exists_negative_originalCentral_cutoff_maps C x g hx hMap hEnd T
  obtain ⟨Braw, _hBraw, hAll⟩ :=
    exists_uniform_preglue_component_bounds_atNativeSolution
      (K := family.data a) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := outer.val)
      T.coefficients g hx w hMap hEnd
  let B := max 1 (max (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw))
  have hOuter : max (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw) ≤ B :=
    le_max_right 1 _
  have hBCutSource : Bcut * (2 + cutoffDerivativeBound) ≤ B :=
    (le_max_left (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw)).trans hOuter
  have hBPair : max Bcut Braw ≤ B :=
    (le_max_right (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw)).trans hOuter
  have hBCut : Bcut ≤ B := (le_max_left Bcut Braw).trans hBPair
  have hBRaw : Braw ≤ B := (le_max_right Bcut Braw).trans hBPair
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one
    (le_max_left (1 : ℝ) (max (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw)))
  refine ⟨N, hN, hNds, B, hBpos, ?_⟩
  intro R hR64 hR
  let W := T.frames R hR
  let Fwd := componentToPreglueReadout T.coefficients g W x 0
  let Rev := preglueToComponentReadout T.coefficients g W x 0
  let U : Set Point := {z | -R / 2 + 1 < z.1}
  let k := 64 * cutoffDerivativeBound / R
  have hRpos : 0 < R := by linarith only [hR64]
  have hU : IsOpen U := isOpen_Ioi.preimage continuous_fst
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  obtain ⟨L, hL, hLds, hCov⟩ := hCoefficients R hR
  obtain ⟨A, D, hA, hD, hSize, hAs, hDs, hAt, hDt, hPartition⟩ := hCuts R hR64 hR
  obtain ⟨hFwdOn, hRevOn, hRaw⟩ :=
    hAll (negativeBreakingPreglue coordinates w u R) W 0
  have hFwd : ContDiffOn ℝ ∞ Fwd (U ∩ Floer.closedStrip) :=
    hFwdOn.mono inter_subset_right
  have hRev : ContDiffOn ℝ ∞ Rev (U ∩ Floer.closedStrip) :=
    hRevOn.mono inter_subset_right
  have hFwdValue (z : Point) (hz : z ∈ U ∩ Floer.openStrip) : ‖Fwd z‖ ≤ B :=
    ((hRaw z (Ioo_subset_Icc_self hz.2)).1).trans hBRaw
  have hRevValue (z : Point) (hz : z ∈ U ∩ Floer.openStrip) : ‖Rev z‖ ≤ B :=
    ((hRaw z (Ioo_subset_Icc_self hz.2)).2.2.1).trans hBRaw
  have hCovU : ∀ᵐ z ∂ν, z ∈ U →
      (stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField Fwd z) =
          (Fwd z).comp (stripSmoothWeightSpliceSymbol N δ z) ∧
      (stripSmoothWeightSpliceSymbol N δ z).comp (stripFibreJetField Rev z) =
          (Rev z).comp (stripSmoothWeightSpliceSymbol L δ z) := by
    filter_upwards [hCov] with z hz hzU
    have hCentral : -(R / 2) + 1 < z.1 := by
      change -R / 2 + 1 < z.1 at hzU
      linarith only [hzU]
    exact hz hCentral
  obtain ⟨_hwU, hComplementU, _hoU, hGuardU⟩ := negative_strip_support_domains hR64
  obtain ⟨_hwSmooth, hComplementSmooth, _hoSmooth, hGuardSmooth⟩ := contDiff_negative R
  have hGuardValue (s : ℝ) : |negativeCentralGuard R s| ≤ 1 := by
    rw [abs_of_nonneg (negative_mem_Icc R s).2.2.2.1]
    exact (negative_mem_Icc R s).2.2.2.2
  have hComplementValue (s : ℝ) : |1 - negativeWeight R s| ≤ 1 := by
    rw [abs_of_nonneg (negative_mem_Icc R s).2.1.1]
    exact (negative_mem_Icc R s).2.1.2
  have hSmallCut : 16 * cutoffDerivativeBound / R ≤ k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64)
        cutoffDerivativeBound_nonneg) hRpos.le
  have hGuardDeriv (s : ℝ) : |deriv (negativeCentralGuard R) s| ≤ k :=
    (abs_deriv_negative_le hRpos s).2.2.2
  have hComplementDeriv (s : ℝ) : |deriv (fun t ↦ 1 - negativeWeight R t) s| ≤ k :=
    ((abs_deriv_negative_le hRpos s).2.1).trans hSmallCut
  have hForward := central_exactCutoff_commutator A U hU Fwd
    (negativeCentralGuard R) hGuardSmooth hA hGuardU hFwd
    (stripSmoothWeightSpliceSymbol L δ) (stripSmoothWeightSpliceSymbol N δ)
    hBpos.le hk hGuardValue hGuardDeriv hFwdValue
    (central_smoothWeight_longitudinal L δ hLds)
    (hCovU.mono (fun z hz hzU ↦ (hz hzU).1))
  have hReverse := central_exactCutoff_commutator D U hU Rev
    (fun s ↦ 1 - negativeWeight R s) hComplementSmooth hD hComplementU hRev
    (stripSmoothWeightSpliceSymbol N δ) (stripSmoothWeightSpliceSymbol L δ)
    hBpos.le hk hComplementValue hComplementDeriv hRevValue
    (central_smoothWeight_longitudinal N δ hNds)
    (hCovU.mono (fun z hz hzU ↦ (hz hzU).2))
  refine ⟨L, hL, hLds, A, D, hA, hD, ?_,
    hAs.trans hBCutSource, hDs.trans hBCutSource,
    hAt.trans hBCut, hDt.trans hBCut, hPartition, hForward, hReverse⟩
  intro z hz
  obtain ⟨hAv, hAd, hDv, hDd⟩ := hSize z hz
  have hDerivative : Bcut + k * Bcut ≤ B + k * B :=
    add_le_add hBCut (mul_le_mul_of_nonneg_left hBCut hk)
  exact ⟨hAv.trans hBCut, hAd.trans hDerivative,
    hDv.trans hBCut, hDd.trans hDerivative⟩

/-- Both actual positive central cutoff commutators are O(1/R), with
the original component coefficient and one common bound chosen before R.
The original derivative identities, full map jets and partition are retained. -/
theorem exists_positive_originalCentral_cutoff_commutators
    {output : C(ChordInterval, M)} {middle outer : HamiltonianChord P L₀ L₁}
    {coordinates : ChordFlowCoordinates (I := I) (M := M) (form := form)
      P L₀ L₁ middle.val V}
    {w : Floer.ContinuationStrip (family.data a) lower upper middle.val output}
    {u : Floer.Strip P outer middle}
    (C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      lower upper lowerBrane upperBrane middle.val output)
    (x : StripW1p δ C.planes 4) (g : ChartReadoutGeometry incl C)
    (hx : x ∈ C.tube.core) (hMap : C.tube.map x = w.map)
    (hEnd : ContinuationStripFullEndJets w δ)
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ) :
    ∃ N : Coeff,
      fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x = stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) ∧
      ∃ B > (0 : ℝ), ∀ (R : ℝ), 64 ≤ R → ∀ hR : T.start ≤ R,
        let W := T.frames R hR
        let Fwd := componentToPreglueReadout T.coefficients g W x 0
        let Rev := preglueToComponentReadout T.coefficients g W x 0
        let k := 64 * cutoffDerivativeBound / R
        ∃ L : Coeff,
          fderiv ℝ W.sectionMap 0 = stripJetOperator δ W.planes 4 L ∧
          (∀ᵐ z ∂ν, ∀ v : E, L z (0, v, 0) = v) ∧
          ∃ A : StripFibreMap C.planes W.planes, ∃ D : StripFibreMap W.planes C.planes,
            A.toFun = (fun z ↦ positiveCentralGuard R z.1 • Fwd z) ∧
            D.toFun = (fun z ↦ (1 - positiveWeight R z.1) • Rev z) ∧
            (∀ z ∈ Floer.openStrip,
              ‖A.toFun z‖ ≤ B ∧ ‖fderiv ℝ A.toFun z‖ ≤ B + k * B ∧
              ‖D.toFun z‖ ≤ B ∧ ‖fderiv ℝ D.toFun z‖ ≤ B + k * B) ∧
            ‖A.sourceMap 0 4‖ ≤ B ∧ ‖D.sourceMap 0 4‖ ≤ B ∧
            ‖A.targetMap 4‖ ≤ B ∧ ‖D.targetMap 4‖ ≤ B ∧
            (∀ z ∈ Floer.closedStrip, ∀ v : E,
              A.toFun z (D.toFun z v) = (1 - positiveWeight R z.1) • v) ∧
            ‖(stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ)).comp
                  (A.sourceMap 0 4) -
                (A.targetMap 4).comp
                  (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ))‖ ≤ k * B ∧
            ‖(stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).comp
                  (D.sourceMap 0 4) -
                (D.targetMap 4).comp
                  (stripJetOperator 0 W.planes 4 (stripSmoothWeightSpliceSymbol L δ))‖ ≤ k * B := by
  obtain ⟨N, hN, hNds, hCoefficients⟩ :=
    exists_positive_central_completedCoefficient_covariance T hω hδ g hx hMap hEnd
  obtain ⟨Bcut, _hBcut, hCuts⟩ :=
    exists_positive_originalCentral_cutoff_maps C x g hx hMap hEnd T
  obtain ⟨Braw, _hBraw, hAll⟩ :=
    exists_uniform_preglue_component_bounds_atNativeSolution
      (K := family.data a) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := outer.val) (output := output)
      T.coefficients g hx w hMap hEnd
  let B := max 1 (max (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw))
  have hOuter : max (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw) ≤ B :=
    le_max_right 1 _
  have hBCutSource : Bcut * (2 + cutoffDerivativeBound) ≤ B :=
    (le_max_left (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw)).trans hOuter
  have hBPair : max Bcut Braw ≤ B :=
    (le_max_right (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw)).trans hOuter
  have hBCut : Bcut ≤ B := (le_max_left Bcut Braw).trans hBPair
  have hBRaw : Braw ≤ B := (le_max_right Bcut Braw).trans hBPair
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one
    (le_max_left (1 : ℝ) (max (Bcut * (2 + cutoffDerivativeBound)) (max Bcut Braw)))
  refine ⟨N, hN, hNds, B, hBpos, ?_⟩
  intro R hR64 hR
  let W := T.frames R hR
  let Fwd := componentToPreglueReadout T.coefficients g W x 0
  let Rev := preglueToComponentReadout T.coefficients g W x 0
  let U : Set Point := {z | z.1 < R / 2 - 1}
  let k := 64 * cutoffDerivativeBound / R
  have hRpos : 0 < R := by linarith only [hR64]
  have hU : IsOpen U := isOpen_Iio.preimage continuous_fst
  have hk : 0 ≤ k :=
    div_nonneg (mul_nonneg (by norm_num) cutoffDerivativeBound_nonneg) hRpos.le
  obtain ⟨L, hL, hLds, hCov⟩ := hCoefficients R hR
  obtain ⟨A, D, hA, hD, hSize, hAs, hDs, hAt, hDt, hPartition⟩ := hCuts R hR64 hR
  obtain ⟨hFwdOn, hRevOn, hRaw⟩ :=
    hAll (positiveBreakingPreglue coordinates w u R) W 0
  have hFwd : ContDiffOn ℝ ∞ Fwd (U ∩ Floer.closedStrip) :=
    hFwdOn.mono inter_subset_right
  have hRev : ContDiffOn ℝ ∞ Rev (U ∩ Floer.closedStrip) :=
    hRevOn.mono inter_subset_right
  have hFwdValue (z : Point) (hz : z ∈ U ∩ Floer.openStrip) : ‖Fwd z‖ ≤ B :=
    ((hRaw z (Ioo_subset_Icc_self hz.2)).1).trans hBRaw
  have hRevValue (z : Point) (hz : z ∈ U ∩ Floer.openStrip) : ‖Rev z‖ ≤ B :=
    ((hRaw z (Ioo_subset_Icc_self hz.2)).2.2.1).trans hBRaw
  have hCovU : ∀ᵐ z ∂ν, z ∈ U →
      (stripSmoothWeightSpliceSymbol L δ z).comp (stripFibreJetField Fwd z) =
          (Fwd z).comp (stripSmoothWeightSpliceSymbol N δ z) ∧
      (stripSmoothWeightSpliceSymbol N δ z).comp (stripFibreJetField Rev z) =
          (Rev z).comp (stripSmoothWeightSpliceSymbol L δ z) := by
    filter_upwards [hCov] with z hz hzU
    exact hz hzU
  obtain ⟨_hwU, hComplementU, _hoU, hGuardU⟩ := positive_strip_support_domains hR64
  obtain ⟨_hwSmooth, hComplementSmooth, _hoSmooth, hGuardSmooth⟩ := contDiff_positive R
  have hGuardValue (s : ℝ) : |positiveCentralGuard R s| ≤ 1 := by
    rw [abs_of_nonneg (positive_mem_Icc R s).2.2.2.1]
    exact (positive_mem_Icc R s).2.2.2.2
  have hComplementValue (s : ℝ) : |1 - positiveWeight R s| ≤ 1 := by
    rw [abs_of_nonneg (positive_mem_Icc R s).2.1.1]
    exact (positive_mem_Icc R s).2.1.2
  have hSmallCut : 16 * cutoffDerivativeBound / R ≤ k :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64)
        cutoffDerivativeBound_nonneg) hRpos.le
  have hGuardDeriv (s : ℝ) : |deriv (positiveCentralGuard R) s| ≤ k :=
    (abs_deriv_positive_le hRpos s).2.2.2
  have hComplementDeriv (s : ℝ) : |deriv (fun t ↦ 1 - positiveWeight R t) s| ≤ k :=
    ((abs_deriv_positive_le hRpos s).2.1).trans hSmallCut
  have hForward := central_exactCutoff_commutator A U hU Fwd
    (positiveCentralGuard R) hGuardSmooth hA hGuardU hFwd
    (stripSmoothWeightSpliceSymbol L δ) (stripSmoothWeightSpliceSymbol N δ)
    hBpos.le hk hGuardValue hGuardDeriv hFwdValue
    (central_smoothWeight_longitudinal L δ hLds)
    (hCovU.mono (fun z hz hzU ↦ (hz hzU).1))
  have hReverse := central_exactCutoff_commutator D U hU Rev
    (fun s ↦ 1 - positiveWeight R s) hComplementSmooth hD hComplementU hRev
    (stripSmoothWeightSpliceSymbol N δ) (stripSmoothWeightSpliceSymbol L δ)
    hBpos.le hk hComplementValue hComplementDeriv hRevValue
    (central_smoothWeight_longitudinal N δ hNds)
    (hCovU.mono (fun z hz hzU ↦ (hz hzU).2))
  refine ⟨L, hL, hLds, A, D, hA, hD, ?_,
    hAs.trans hBCutSource, hDs.trans hBCutSource,
    hAt.trans hBCut, hDt.trans hBCut, hPartition, hForward, hReverse⟩
  intro z hz
  obtain ⟨hAv, hAd, hDv, hDd⟩ := hSize z hz
  have hDerivative : Bcut + k * Bcut ≤ B + k * B :=
    add_le_add hBCut (mul_le_mul_of_nonneg_left hBCut hk)
  exact ⟨hAv.trans hBCut, hAd.trans hDerivative,
    hDv.trans hBCut, hDd.trans hDerivative⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
