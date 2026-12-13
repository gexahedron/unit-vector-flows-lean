module
public import JainFirst.Unconditional.MovingEndInverse.Physical
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Symbol
public import JainFirst.Unconditional.MovingEndInverse.JointGauge
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets

/-! Read the feature and the displaced state at a rigid continuation, using only the actual compact feature range. -/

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

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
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

local instance fixChartFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance fixChartJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance fixChartJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}





open JainFirst.Pairwise.NativeSelectedContinuationFredholm

variable {Pm Pp : StripData form} {Ω K₀ : Set M}
  {𝓕 : AdmissibleContinuationFamily D Pm Pp Ω K₀}

local notation "Jet" => (X × (Point →L[ℝ] X))
local notation "Chart" => RetainedNativeChart (Z := Jet) 𝓕 δ lower upper
  lowerBrane upperBrane input output

open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds)
open JainFirst.Unconditional.ContinuationPreglueResidual

theorem retained_image (C : Chart) (x : StripW1p δ C.planes 4)
    (g : RetainedReadoutAt incl C x) :
    (∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ C.tube.fullBoundedValue x w) Floer.closedStrip z‖ ≤ B) ∧
    ∃ G : FrameImage E Amb (X × E), G.Represents incl C.tube x
      (fun z ↦ (stripMap g.feature z,C.tube.fullBoundedValue x z)) := by
  let ξ := C.tube.fullBoundedValue x
  have hr := C.tube.core_subset_region g.core
  have hv (z : Point) : ξ z ∈ ball 0 C.tube.radius :=
    C.tube.value_ball hr (closedStripValuePoint z)
  have hχ := g.toChartReadoutGeometry.feature_smooth
  have hξ := g.coordinate_smooth
  obtain ⟨L,hL,hInj,hRange⟩ := g.exists_compact_domain
  obtain ⟨A,_,hdχ⟩ := g.toChartReadoutGeometry.feature_firstJet_bound
  obtain ⟨B,_,hB⟩ := g.readout_firstJet_bound
  obtain ⟨D',hD₀,hD⟩ := RegionalReadoutJets.exists_readout_coordinate_deriv_bound
    g.readout g.readout_smooth (stripMap g.feature) ξ hχ hξ hL hInj hRange A B hdχ hB
  let G : FrameImage E Amb (X × E) := ⟨fiberDerivative g.readout,
    RegionalReadoutJets.contDiff_readout_fiberDerivative g.readout_smooth,L,hL,fun _ ha ↦ hInj ha,max A D'⟩
  refine ⟨⟨D',hD₀,hD⟩,G,⟨hχ.prodMk hξ,hRange,?_⟩,?_⟩
  · intro z hz
    have h₀ := (hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have h₁ := (hξ.differentiableOn (by simp) z hz).hasFDerivWithinAt
    rw [(h₀.prodMk h₁).fderivWithin (uniqueDiffOn_closedStrip z hz),ContinuousLinearMap.opNorm_prod]
    exact max_le_max (hdχ z hz) (hD z hz)
  · intro z hz a
    rw [C.tube.frame_eq_tubeFrame_fullBoundedValue hr hz (hv z),
      C.tube.stripMap_eq_tube_fullBoundedValue hr hz]
    have hh := readout_vertical_tube_frame C.tube incl (stripMap g.feature) g.readout
      g.readout_smooth g.readout_eq_tube hz (hv z) ((C.tube.tube_frame z (ξ z) (hv z)).symm a)
    simpa only [G,ξ,fiberDerivative,ContinuousLinearEquiv.apply_symm_apply] using hh

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
