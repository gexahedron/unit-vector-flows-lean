module

public import JainFirst.Unconditional.MovingCompositionInverse.Slope
public import JainFirst.Unconditional.MovingCompositionInverse.Uniform
public import JainFirst.Unconditional.CompactCompositionInverse.Traces
public import JainFirst.Unconditional.CompactCompositionInverse.Models
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative

import all JainFirst.Native.BlockF2ClosedCore

/-! Moving boundary traces and perturbed exterior models. Freeze only the member parameter, while keeping the actual preglue and its frame. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError JainFirst.Native.StripAnalysis
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance variableExteriorFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance variableExteriorJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance variableExteriorJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

variable {K : ContinuationData form}
  {input output : C(ChordInterval, M)}
variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O Kfamily : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily}
  {componentLower componentUpper : ChordInterval → Set M}
  {componentLowerBrane componentUpperBrane : ChordInterval → BraneData I M}
  {componentInput componentOutput : C(ChordInterval, M)}


local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

theorem moving_exterior_model
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      componentLower componentUpper componentLowerBrane componentUpperBrane
      componentInput componentOutput}
    {x : StripW1p δ C.planes 4}
    (hω : form.IsNondegenerate) (A : FixedCoefficients incl F)
    (g : ChartReadoutGeometry incl C) (hx : x ∈ C.tube.core)
    {a : HilbertParameters}
    (v : ContinuationStrip (family.data a) componentLower componentUpper
      componentInput componentOutput)
    (hMap : C.tube.map x = v.map) (hEnd : ContinuationStripFullEndJets v δ)
    (N : Lp ((E × E × E) →L[ℝ] E) ∞ ν)
    (hN : ∀ᵐ z ∂ν, ∀ j : E × E × E, N z j =
      spatialCoefficientFirstJet (fun p ↦ C.coefficients.principal (a,p))
        (fun p ↦ C.coefficients.zeroth (a,p))
        (C.coefficients.background z) (C.tube.fullBoundedValue x z)
        (fderivWithin ℝ (fun q ↦ C.tube.fullBoundedValue x q) Floer.closedStrip z (0,1)) j)
    (hs : ∀ᵐ z ∂ν, ∀ w : E, N z (0,w,0) = w)
    (hinv : ∀ α, |α| ≤ δ →
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsInvertible)
    (hδ : 0 ≤ δ) (i : Fin 3) (α : ℝ) (hα : |α| ≤ δ)
    {lower upper : ℝ → ChordInterval → Set M}
    {lowerBrane upperBrane : ℝ → ChordInterval → BraneData I M}
    (D D₀' : ℝ → ContinuationData form) (U : ℝ → C(Square,M))
    (W : ∀ R, FramedSectionAt (D R) δ (lower R) (upper R) (lowerBrane R) (upperBrane R) input output A (U R))
    (hP : ∀ R (z : Point) (_ : z ∈ Floer.openStrip),
      (W R).tube.continuationPrincipalInFrame (D R) z 0 =
        (W R).tube.continuationPrincipalInFrame (D₀' R) z 0)
    (hZ : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
        ‖fderiv ℝ ((W R).tube.continuationZerothResidualInFrame (D R) z) 0 -
          fderiv ℝ ((W R).tube.continuationZerothResidualInFrame (D₀' R) z) 0‖ ≤ ε)
    (hMatch : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip,
      let b := (![R,0,-R] : Fin 3 → ℝ) i
      stripMap v.map (z+(b,0)) = stripMap (U R) z ∧
        AgreesAt (D₀' R) (family.data a) z (z+(b,0)) ∧ R/16 ≤ |z.1| ∧
          α = (if 0 ≤ z.1 then δ else -δ))
    (hLow : ∀ᶠ R in atTop, ∀ s, (s,0) ∈ spatialSpliceFramePatch R i →
      componentLowerBrane (stripParameter (s + (![R,0,-R] : Fin 3 → ℝ) i)) =
        lowerBrane R (stripParameter s))
    (hHigh : ∀ᶠ R in atTop, ∀ s, (s,1) ∈ spatialSpliceFramePatch R i →
      componentUpperBrane (stripParameter (s + (![R,0,-R] : Fin 3 → ℝ) i)) =
        upperBrane R (stripParameter s)) :
    Nonempty (SpliceModel δ (fun R ↦ (W R).planes) (fun R ↦ (W R).stateSymbol) i) := by
  let b := fun R : ℝ ↦ (![R,0,-R] : Fin 3 → ℝ) i
  let B := fun R ↦ componentToPreglueReadout A g (W R) x (b R)
  let B' := fun R ↦ preglueToComponentReadout A g (W R) x (b R)
  obtain ⟨L,hL,hRead⟩ := uniform_moving_coordinate_bounds
    (input := input) (output := output) A (g.atNativeSolution hx v hMap hEnd)
  refine ⟨⟨C.planes,stripDirectionalSymbol N α,directional_longitudinal N α hs,hinv α hα,
    B,B',L,L,L,L,hL,hL,hL,hL,?_,?_⟩⟩
  · filter_upwards [hMatch,hLow,hHigh] with R hm hl hh
    obtain ⟨hB,hB',hb⟩ := hRead (D R) (U R) (W R) (b R)
    have hp (z) (hz : z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip) :
        stripMap (C.tube.map x) (z+(b R,0)) = stripMap (U R) z := by
      rw [hMap]
      exact (hm z hz).1
    have low (s) (hs : (s,0) ∈ spatialSpliceFramePatch R i) :=
      shifted_lower_planes A g hx (W R) (b R) s
        (hp _ ⟨hs, show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩⟩) (hl s hs)
    have high (s) (hs : (s,1) ∈ spatialSpliceFramePatch R i) :=
      shifted_upper_planes A g hx (W R) (b R) s
        (hp _ ⟨hs, show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩⟩) (hh s hs)
    refine ⟨hB.mono inter_subset_right,hB'.mono inter_subset_right,
      fun s ↦ ⟨fun h ↦ (low s h).1,fun h ↦ (high s h).1⟩,
      fun s ↦ ⟨fun h ↦ (low s h).2,fun h ↦ (high s h).2⟩,
      fun z hz y ↦ (preglue_component_readout_inverse A g (W R)
        (C.tube.core_subset_region hx) (b R) hz.2 (hp z hz) y).2,?_⟩
    intro z hz
    have hd := hb z (Ioo_subset_Icc_self hz.2)
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2),
      fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)] at hd
    exact hd
  · let Z (R : ℝ) (z : Point) :=
      fderiv ℝ ((W R).tube.continuationZerothResidualInFrame (D R) z) 0 -
        fderiv ℝ ((W R).tube.continuationZerothResidualInFrame (D₀' R) z) 0
    refine perturbed_exterior_defect (fun R ↦ (W R).stateSymbol) N hδ i α B Z hL ?_ hZ ?_
    · filter_upwards [hMatch] with R hm
      intro z hz
      have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz.2
      have he := hm z ⟨hz.1,hc⟩
      exact ⟨he.2.2.1,he.2.2.2,((hRead (D R) (U R) (W R) (b R)).2.2 z hc).1⟩
    · filter_upwards [hMatch] with R hm
      have hn := (measurePreserving_nativeStripShift (b R)).quasiMeasurePreserving.tendsto_ae.eventually hN
      have hae : ∀ᵐ z ∂ν, z ∈ Floer.openStrip :=
        ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
      filter_upwards [hn,(W R).physicalSymbol,hae] with z hcomp hw hz
      intro hpatch j
      have he := hm z ⟨hpatch,Ioo_subset_Icc_self hz⟩
      have germ : (fun q ↦ stripMap (C.tube.map x) (q+(b R,0))) =ᶠ[𝓝 z]
          stripMap ((W R).tube.map 0) := by
        filter_upwards [(isOpen_spatialSpliceFramePatch R i).mem_nhds hpatch,
          stripClosed_mem_nhds hz] with q hq hq'
        rw [hMap,(W R).centre_map]
        exact (hm q ⟨hq,hq'⟩).1
      have hh : N (z+(b R,0)) j = _ := hcomp j
      have hcov := exterior_covariance hω A g hx v hMap hEnd (W R) (D₀' R) (b R) hz germ he.2.1 j
      change ((W R).stateSymbol z - (Z R z).comp
        (ContinuousLinearMap.fst ℝ E (E × E))) (stripFibreJetField (B R) z j) =
        B R z (N (z+(b R,0)) j)
      rw [hh]
      refine Eq.trans ?_ hcov
      let w := stripFibreJetField (B R) z j
      change ((W R).stateSymbol z w - Z R z w.1) =
        w.2.1 + (W R).tube.continuationPrincipalInFrame (D₀' R) z 0 w.2.2 +
          fderiv ℝ ((W R).tube.continuationZerothResidualInFrame (D₀' R) z) 0 w.1
      rw [hw,hP R z hz]
      simp only [Z,sub_apply]
      abel

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
