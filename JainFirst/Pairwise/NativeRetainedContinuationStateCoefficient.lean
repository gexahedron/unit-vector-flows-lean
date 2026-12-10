module

public import JainFirst.Analysis.SpatialCoefficientFirstJetLp
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationRelativeStateDerivative
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all JainFirst.Native.BlockF2ClosedCore

/-!
# The original retained state's bounded coefficient

UNCOMPILED RESEARCH CANDIDATE.

The actual physical end-jet bound and the original readout's strict state
margin supply the coordinate derivative bound. The resulting coefficient
is the genuine state derivative of the literal original relative section
at the actual parameter. Every term is retained. No chart, state, radius,
weight, parameter, or boundary plane is replaced.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E A X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}

local instance stateCoefficientFibreProper : ProperSpace E := FiniteDimensional.proper ℝ E
local instance stateCoefficientJetProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

local notation "Jet" => (X × (Point →L[ℝ] X))
local notation "Chart" => RetainedNativeChart (Z := Jet) family δ lower upper
  lowerBrane upperBrane input output

variable {incl : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

/-- Differentiate the original physical readout through its genuine
vertical left inverse on the compact domain of the same state. -/
theorem RetainedReadoutAt.coordinate_firstJet_bound
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x)) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun q ↦ C.tube.fullBoundedValue x q) Floer.closedStrip z‖ ≤ B := by
  obtain ⟨L, hL, hInj, hRange⟩ := g.exists_compact_domain
  obtain ⟨Bχ, _, hBχ⟩ := g.toChartReadoutGeometry.feature_firstJet_bound
  obtain ⟨Bphysical, _, hBphysical⟩ := g.readout_firstJet_bound
  exact RegionalReadoutJets.exists_readout_coordinate_deriv_bound
    g.readout g.readout_smooth (stripMap g.feature) (C.tube.fullBoundedValue x)
    g.toChartReadoutGeometry.feature_smooth g.coordinate_smooth hL hInj hRange
    Bχ Bphysical hBχ hBphysical

/-- The bounded coefficient is the complete raw four-term symbol at the
same actual state and parameter, and acts as the genuine completed state
derivative. The leading longitudinal coefficient is exactly the identity. -/
theorem RetainedReadoutAt.exists_stateCoefficient
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x)) (hδ : 0 ≤ δ) (a : HilbertParameters) :
    ∃ N : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ j : E × E × E,
        N z j = spatialCoefficientFirstJet
          (fun p ↦ C.coefficients.principal (a, p))
          (fun p ↦ C.coefficients.zeroth (a, p)) (C.coefficients.background z)
          (C.tube.fullBoundedValue x z)
          (fderivWithin ℝ (fun q ↦ C.tube.fullBoundedValue x q)
            Floer.closedStrip z (0, 1)) j) ∧
      fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x = stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) := by
  obtain ⟨B, hB, hBound⟩ := g.coordinate_firstJet_bound
  obtain ⟨N, hN⟩ := exists_spatialCoefficientFirstJet_lp
    C.coefficients.background C.coefficients.domain C.coefficients.domain_open
    C.tube.radius C.coefficients.background_mem
    (fun p ↦ C.coefficients.principal (a, p))
    (fun p ↦ C.coefficients.zeroth (a, p))
    (contDiffOn_coeff_freeze a C.coefficients.principal_smooth)
    (contDiffOn_coeff_freeze a C.coefficients.zeroth_smooth)
    (C.tube.fullBoundedValue x) g.coordinate_smooth g.strictMargin B hB hBound
  have hξOpen : ContDiffOn ℝ 1 (C.tube.fullBoundedValue x : Point → E) Floer.openStrip :=
    (g.coordinate_smooth.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hWeak := C.tube.coordinateWeakDerivative_ae_fderiv hδ x hξOpen
  refine ⟨N, hN, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [retainedContinuation_state_fderiv_ae C a x
      (C.tube.core_subset_region g.core) v, stripJetOperator_ae δ C.planes 4 N v,
      hN, hWeak, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hD hOp hNz hDz hz
    rw [hD, hOp, hNz (v.val z)]
    rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz), hDz]
  · filter_upwards [hN] with z hz v
    rw [hz (0, v, 0)]
    simp [spatialCoefficientFirstJet, show ((0 : Jet), (0 : E)) = 0 from rfl]

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
