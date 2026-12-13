module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.CompactCompositionInverse.Patches
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all JainFirst.Native.StripAnalysis.StripSourceTranslation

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

/-! The comparison carries both trace planes through the same translations as the strip. -/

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

local instance endTracesFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endTracesJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endTracesJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


namespace StripLocation

variable (C : StripLocation incl X δ v l h)
  {A : FixedCoefficients incl F} {centre : C(Square,M)}
  (W : FramedSectionAt D δ lower upper lowerBrane upperBrane input output A centre)

theorem lower_pair (b c d s : ℝ) (hd : c + b = d)
    (hp : stripMap v.map (((s,0) : Point)+(c,0)+(b,0)) = stripMap centre ((s,0)+(c,0)))
    (hs : l (stripParameter (s+d)) = lowerBrane (stripParameter (s+c))) :
    MapsTo (C.insert W b ((s,0)+(c,0))) (shiftedStripPlanes C.planes d false s)
      (shiftedStripPlanes W.planes c false s) ∧
    MapsTo (C.extract W b ((s,0)+(c,0))) (shiftedStripPlanes W.planes c false s)
      (shiftedStripPlanes C.planes d false s) := by
  have he : ((s,0) : Point)+(c,0) = (s+c,0) := Prod.ext rfl (add_zero _)
  have he' : ((s+c,0) : Point)+(b,0) = (s+d,0) := Prod.ext (add_assoc s c b |>.trans
    (congrArg (s+·) hd)) (add_zero _)
  have hz : ((s,0) : Point)+(c,0) ∈ Floer.closedStrip := by
    rw [he]
    change (0:ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  have hu := C.undo W b hz hp
  have hf := (C.frame_pair W b hz hp).1
  rw [he,he'] at hf hp
  rw [he] at hu ⊢
  have hiff (a : E) : C.insert W b (s+c,0) a ∈ W.planes false (s+c) ↔
      a ∈ C.planes false (s+d) := by
    rw [hf]
    have hc := C.lower (s+d) ((C.tube.frame C.state (s+d,0)).symm a)
    rw [ContinuousLinearEquiv.apply_symm_apply,hs,C.physical,hp] at hc
    have hw := W.lower_tangent 0 W.tube.zero_mem_core (s+c)
      ((C.tube.frame C.state (s+d,0)).symm a)
    rw [W.centre_map] at hw
    exact hw.trans hc.symm
  refine ⟨fun a ha ↦ (hiff a).2 ha,?_⟩
  intro a ha
  apply (hiff _).1
  rwa [hu]

theorem upper_pair (b c d s : ℝ) (hd : c + b = d)
    (hp : stripMap v.map (((s,1) : Point)+(c,0)+(b,0)) = stripMap centre ((s,1)+(c,0)))
    (hs : h (stripParameter (s+d)) = upperBrane (stripParameter (s+c))) :
    MapsTo (C.insert W b ((s,1)+(c,0))) (shiftedStripPlanes C.planes d true s)
      (shiftedStripPlanes W.planes c true s) ∧
    MapsTo (C.extract W b ((s,1)+(c,0))) (shiftedStripPlanes W.planes c true s)
      (shiftedStripPlanes C.planes d true s) := by
  have he : ((s,1) : Point)+(c,0) = (s+c,1) := Prod.ext rfl (add_zero _)
  have he' : ((s+c,1) : Point)+(b,0) = (s+d,1) := Prod.ext (add_assoc s c b |>.trans
    (congrArg (s+·) hd)) (add_zero _)
  have hz : ((s,1) : Point)+(c,0) ∈ Floer.closedStrip := by
    rw [he]
    change (1:ℝ) ∈ Icc 0 1
    constructor <;> norm_num
  have hu := C.undo W b hz hp
  have hf := (C.frame_pair W b hz hp).1
  rw [he,he'] at hf hp
  rw [he] at hu ⊢
  have hiff (a : E) : C.insert W b (s+c,1) a ∈ W.planes true (s+c) ↔
      a ∈ C.planes true (s+d) := by
    rw [hf]
    have hc := C.upper (s+d) ((C.tube.frame C.state (s+d,1)).symm a)
    rw [ContinuousLinearEquiv.apply_symm_apply,hs,C.physical,hp] at hc
    have hw := W.upper_tangent 0 W.tube.zero_mem_core (s+c)
      ((C.tube.frame C.state (s+d,1)).symm a)
    rw [W.centre_map] at hw
    exact hw.trans hc.symm
  refine ⟨fun a ha ↦ (hiff a).2 ha,?_⟩
  intro a ha
  apply (hiff _).1
  rwa [hu]


end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
