module

public import JainFirst.Unconditional.MovingEndInverse.PointModel
public import JainFirst.Unconditional.MovingEndInverse.Offset
public import JainFirst.Pairwise.NativeRetainedContinuationStateCoefficient
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.NativeInterface.V2.StripSpaces

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Unconditional.CompactCompositionInverse.Uniform
public import JainFirst.Unconditional.CompactCompositionInverse.Translation
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
import all JainFirst.Unconditional.CompactCompositionInverse.Frozen
public import JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Bounded four-term linearization on the adopted continuation section at an arbitrary smooth state. -/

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

local instance endSymbolFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endSymbolJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endSymbolJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Y" => StripLp (E := E) 4
local notation "W" => StripW1p δ P 4

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (D : ContinuationData form) (β : Point →ᵇ Z) (V : Set Z) (ho : IsOpen V)
  (hβ : β ∈ boundedCompositionDomain V)
  (G : Z × E → E →L[ℝ] E) (L : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (V ×ˢ ball 0 S.radius))
  (hL : ContDiffOn ℝ ∞ L (V ×ˢ ball 0 S.radius))
  (hp : ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : E) S.radius,
    G (β z,v) = S.continuationPrincipalInFrame D z v)
  (hf : ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0 : E) S.radius,
    L (β z,v) = S.continuationZerothResidualInFrame D z v)
  (Ψ : StripW1p δ P 4 → StripLp (E := E) 4)
  (hΨ : ContDiffOn ℝ ∞ Ψ S.region)
  (hr : ∀ b ∈ S.core, (Ψ b : Point → E) =ᵐ[volume.restrict Floer.openStrip] fun z ↦
    Real.exp (δ * |z.1|) • S.frame b z (continuationNativeResidual D (S.map b) z))

include ho hβ hG hL hp hf hΨ hr in
theorem current_symbol (hδ : 0 ≤ δ) (hx : x ∈ S.core)
    (hBound : ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ S.fullBoundedValue x w) Floer.closedStrip z‖ ≤ B) :
    ∃ N : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      (∀ᵐ z ∂ν, ∀ j : E × E × E, N z j =
        S.shiftedPairFirstJet (memberPointModel D z) (S.fullBoundedValue x) z j) ∧
      fderiv ℝ Ψ x = stripJetOperator δ P 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : E, N z (0,v,0) = v) := by
  let ξ := S.fullBoundedValue x
  have hx' := S.core_subset_region hx
  have hmargin : ‖ξ‖ < S.radius := by
    rw [S.region_eq_fullBoundedValue_preimage] at hx'
    exact mem_ball_zero_iff.mp hx'
  have hξ : ContDiffOn ℝ ∞ (fun w ↦ ξ w) Floer.closedStrip := by
    obtain ⟨u,hu,hjet⟩ := S.core_realized hx
    exact hu.congr fun _ hw ↦ S.fullBoundedValue_smooth u x hu hjet hw
  obtain ⟨B,hB,hb⟩ := hBound
  obtain ⟨N,hN⟩ := exists_spatialCoefficientFirstJet_lp β V ho S.radius hβ G L hG hL
    ξ hξ hmargin B hB hb
  have hξOpen : ContDiffOn ℝ 1 (ξ : Point → E) Floer.openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hWeak := S.coordinateWeakDerivative_ae_fderiv hδ x hξOpen
  refine ⟨N,?_,?_,?_⟩
  · filter_upwards [hN,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hNz hz j
    rw [hNz j]
    have hv : ξ z ∈ ball 0 S.radius := S.value_ball hx' (closedStripValuePoint z)
    have hq : (β z,ξ z) ∈ V ×ˢ ball 0 S.radius :=
      ⟨hβ (subset_closure (mem_range_self z)),hv⟩
    have hu := (ho.prod isOpen_ball).mem_nhds hq
    have hg := ((hG _ hq).contDiffAt hu).differentiableAt (by simp)
    have hl := ((hL _ hq).contDiffAt hu).differentiableAt (by simp)
    have hpair : DifferentiableAt ℝ (fun v : E ↦ (β z,v)) (ξ z) :=
      ((hasFDerivAt_const (β z) (ξ z)).prodMk (hasFDerivAt_id (ξ z))).differentiableAt
    refine S.spatialCoefficientFirstJet_eq_shiftedPairFirstJet
      (pointFrozenStripData D z) ξ z G L (β z) hg (hl.comp (ξ z) hpair) ?_ ?_ j
    · filter_upwards [isOpen_ball.mem_nhds hv] with v hv'
      exact (hp z hz v hv').trans (pointFrozenStripData_principal S D z v).symm
    · filter_upwards [isOpen_ball.mem_nhds hv] with v hv'
      exact (hf z hz v hv').trans (pointFrozenStripData_zeroth S D z v).symm
  · rw [current_derivative D β V ho hβ G L hG hL hp hf Ψ hΨ hr hx']
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [S.spatialSection_fderiv_ae β V ho G L hG hL hβ x hx' v,
      stripJetOperator_ae δ P 4 N v,hN,hWeak,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hD hop hn hd hz
    change fderiv ℝ (S.spatialSection β V ho G L hG hL) x v z =
      spatialCoefficientFirstJet G L (β z) (S.fullBoundedValue x z)
        (SpatialStripTube.coordinateWeakDerivative x z (0,1)) (v.val z) at hD
    rw [hD,hop,hn (v.val z),fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz),hd]
  · filter_upwards [hN] with z hz v
    rw [hz (0,v,0)]
    simp [spatialCoefficientFirstJet,show ((0 : Z),(0 : E)) = 0 from rfl]

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
