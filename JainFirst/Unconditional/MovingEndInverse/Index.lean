module
public import JainFirst.Unconditional.MovingEndInverse.Fibre
public import JainFirst.Unconditional.MovingEndInverse.Transport
public import JainFirst.Native.StripAnalysis.JetOperatorCore
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameIndex
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateJet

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

/-! The actual fixed-length index does not depend on which original chart witnessed regularity. -/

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

local instance endIndexFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endIndexJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endIndexJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripOpen_ae memLp_top_stripFibreJetField_of_bound)
open JainFirst.Unconditional.ContinuationActualIndexAttachment

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {g : FrameImage E Amb X} {h : FrameImage E Amb F}
  {q : Point → X} {r : Point → F}

open JainFirst.Native.Slice.Block (stripFibreFieldTransport_ae)

theorem FrameImage.Represents.state_index
    (hg : g.Represents incl S x q) (hh : h.Represents incl U 0 r)
    (hω : form.IsNondegenerate) (hx : x ∈ S.core)
    {K : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)} (v : ContinuationStrip K lower upper input output)
    (hMap : S.map x = v.map) (hU : U.map 0 = v.map)
    (ht : matchingTraces S x U 0) (hδ : 0 ≤ δ)
    {N : Lp ((E × E × E) →L[ℝ] E) ∞ ν}
    (hN : ∀ᵐ z ∂ν, ∀ j : E × E × E, N z j =
      S.shiftedPairFirstJet (memberPointModel K z) (S.fullBoundedValue x) z j)
    {L : StripW1p δ Q 4 →L[ℝ] StripLp (E := E) 4}
    (hL : IsPhysicalState U K L) (hf : L.IsFredholm) :
    (stripJetOperator δ P 4 N).IsFredholm ∧ (stripJetOperator δ P 4 N).index = L.index := by
  have he := hMap.trans hU.symm
  let A := hg.fibre hh he ht
  let B := hh.fibre hg he.symm (fun s ↦ ⟨fun a ↦ ((ht s).1 a).symm,fun a ↦ ((ht s).2 a).symm⟩)
  have hBA : ∀ᵐ z ∂ν, ∀ a, B.toFun z (A.toFun z a) = a := hg.change_inverse hh he
  have hAB : ∀ᵐ z ∂ν, ∀ a, A.toFun z (B.toFun z a) = a := hh.change_inverse hg he.symm
  let e := A.sourceEquiv B hBA hAB δ hδ 4
  let f := A.targetEquiv B hBA hAB 4
  let T := stripJetOperator δ P 4 N
  have hc (b : StripW1p δ P 4) : f (T b) = L (e b) := by
    have h₁ : (e b).val =ᵐ[ν] fun z ↦ stripFibreJetField A.toFun z (b.val z) :=
      stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound δ _ _ A.mapsPlanes 4 b
    have h₂ : f (T b) =ᵐ[ν] fun z ↦ A.toFun z (T b z) := A.targetMap_ae 4 _
    apply Lp.ext
    filter_upwards [h₁,h₂,stripJetOperator_ae δ P 4 N b,hL (e b),hN,stripOpen_ae]
      with z h₁z h₂z h₃z h₄z h₅z hz
    change T b z = N z (b.val z) at h₃z
    rw [h₂z,h₃z,h₅z,h₄z,h₁z]
    have h₀ (z : Point) : z + ((0 : ℝ),0) = z := add_zero z
    have ha : AgreesAt K K z (z+(0,0)) := by rw [h₀]; exact AgreesAt.refl K z
    have heq : (fun w : Point ↦ stripMap (S.map x) (w+(0,0))) =ᶠ[𝓝 z] stripMap (U.map 0) :=
      Eventually.of_forall fun w ↦ by simp only [h₀,he]
    have hj := hg.jet hh hω hx v hMap K 0 hz heq ha (b.val z)
    simp only [h₀] at hj
    exact hj.symm
  refine fredholm_index_of_equiv e.symm f.symm ?_ hf
  apply ContinuousLinearMap.ext
  intro b
  change f.symm (L b) = T (e.symm b)
  rw [ContinuousLinearEquiv.symm_apply_eq,hc,e.apply_symm_apply]

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
