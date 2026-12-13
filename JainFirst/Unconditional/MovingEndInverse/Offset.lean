module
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

/-! The residual at the chart centre is the same constant offset at every state. -/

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

local instance endOffsetFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endOffsetJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endOffsetJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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

include hβ hp hf hΨ hr in
theorem current_derivative (hx : x ∈ S.region) :
    fderiv ℝ Ψ x = fderiv ℝ (S.spatialSection β V ho G L hG hL) x := by
  let f := S.spatialSection β V ho G L hG hL
  have hs : ContDiffOn ℝ ∞ f S.region := S.spatialSection_smooth β V ho G L hG hL hβ
  have he : (Ψ 0 : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • L (β z,0) := by
    filter_upwards [hr 0 S.zero_mem_core,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h₀ hz
    rw [h₀,hf z hz 0 (mem_ball_self S.radius_pos),
      S.continuationZerothResidualInFrame_eq_framed_origin D hz]
  have hCore : EqOn Ψ (fun b ↦ Ψ 0 + f b) S.core := by
    intro b hb
    have hu := S.core_subset_region hb
    obtain ⟨ξ,hξ,hj⟩ := S.core_realized hb
    apply Lp.ext
    filter_upwards [hr b hb,hj,S.spatialOffsetSection_ae β V ho G L hG hL (Ψ 0) he hβ b hu,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hrz hjz hu' hz
    have hC := S.frame_continuationResidual_eq_coefficients D hb ξ hξ hj hz
    have hzC := Ioo_subset_Icc_self hz
    have hxe := S.fullBoundedValue_smooth ξ b hξ hj hzC
    have hball : ξ z ∈ ball 0 S.radius := hxe ▸ S.value_ball hu (closedStripValuePoint z)
    rw [← hp z hz _ hball,← hf z hz _ hball] at hC
    change Ψ b z = S.spatialOffsetSection β V ho G L hG hL (Ψ 0) b z
    rw [hrz,hC,hu',hxe,hjz]
    simp only [stripJet,Prod.smul_fst,Prod.smul_snd,smul_add,map_smul]
  have hEq : EqOn Ψ (fun b ↦ Ψ 0 + f b) S.region :=
    hCore.of_subset_closure hΨ.continuousOn (continuousOn_const.add hs.continuousOn)
      S.core_subset_region S.region_subset_closure_core
  have hn := S.region_isOpen.mem_nhds hx
  have hd := (hs.contDiffAt hn).differentiableAt (by simp)
  exact ((hd.hasFDerivAt.const_add (Ψ 0)).congr_of_eventuallyEq
    (hEq.eventuallyEq_of_mem hn)).fderiv

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
