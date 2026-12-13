module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Components
public import JainFirst.Unconditional.MovingEndInverse.FrameTest
public import JainFirst.Unconditional.MovingEndInverse.Triplet
public import JainFirst.Unconditional.CompactCompositionInverse.Directional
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

/-! The retained solution and its length derivative occupy the same patch throughout. -/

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

local instance endMemberPartFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endMemberPartJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endMemberPartJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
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


open JainFirst.Native.Slice.Block (stripOpen_ae)

namespace StripLocation

variable (C : StripLocation incl X δ v l h)
  {A : FixedCoefficients incl F} {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  (U : ∀ R, FramedSectionAt K δ lower upper l h input output A (Y R))

open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse

local notation "L₀" => StripLp (E := E) 4
local notation "c₀" d:max => breakingCenter d
local notation "b₀" d:max => (fun R ↦ breakingShift d (2*R))

theorem member_insertion (side : Bool) (hω : form.IsNondegenerate)
    (m : ℝ →L[ℝ] L₀)
    (hw : ((stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol C.coefficient δ)).coprod m).IsInvertible)
    (hm : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex (!side)) ∩ Floer.closedStrip,
      stripMap v.map (z+(breakingCenter side R,0)) = stripMap (Y R) (z+(breakingCenter side R,0))) :
    ∃ B : EndPatch E (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol) side δ (outerIndex (!side)),
      ((stripJetOperator 0 B.X 4 B.A).coprod m).IsInvertible ∧
        ∀ R (z : Point), B.patch.fromWhole R (z+(-breakingCenter side R,0)) = C.extract (U R) 0 z := by
  have hoff (R : ℝ) : breakingCenter side R + 0 = Δ R (outerIndex (!side)) :=
    (add_zero _).trans (member_offset side R)
  have he (f : ChordInterval → BraneData I M) (R s : ℝ) :
      f (stripParameter (s + Δ R (outerIndex (!side)))) =
        f (stripParameter (s+breakingCenter side R)) := by rw [member_offset side R]
  obtain ⟨T,_,ht⟩ := C.member_patch U (outerIndex (!side)) (fun _ ↦ 0)
    (breakingCenter side) hω (member_offset side) hoff (by
      filter_upwards [hm] with R hR z hz
      rw [show ((0:ℝ),(0:ℝ)) = (0 : Point) from rfl,add_zero]
      exact ⟨hR z hz,AgreesAt.refl _ _⟩)
    (Eventually.of_forall fun R s _ ↦ he l R s) (Eventually.of_forall fun R s _ ↦ he h R s)
  have hds : ∀ᵐ z ∂ν, ∀ w : E, stripSmoothWeightSpliceSymbol C.coefficient δ z (0,w,0) = w := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae C.coefficient δ,C.ds] with z hz hn w
    rw [hz,hn,smul_zero,sub_zero]
  let B : EndPatch E (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol) side δ (outerIndex (!side)) :=
    ⟨C.planes,_,hds,T⟩
  refine ⟨B,hw,?_⟩
  intro R z
  change T.fromWhole R _ = _
  rw [ht]
  exact congrArg (C.extract (U R) 0) (show z+(-breakingCenter side R,0)+(breakingCenter side R,0) = z by
    ext <;> simp [add_assoc])

theorem member_germ (side : Bool)
    (hm : ∀ᶠ R in atTop, ∀ z ∈ spatialSpliceFramePatch R (outerIndex (!side)) ∩ Floer.closedStrip,
      stripMap v.map (z+(breakingCenter side R,0)) = stripMap (Y R) (z+(breakingCenter side R,0)))
    (r : ℝ) :
    ∀ᶠ R in atTop, ∀ z ∈ Floer.openStrip, |z.1| ≤ r → stripMap v.map =ᶠ[𝓝 z] stripMap (Y R) := by
  filter_upwards [hm,eventually_gt_atTop 0,eventually_ge_atTop (2*r)] with R hR hpos hbig
  intro z hz hbound
  have hp : z+(-breakingCenter side R,0) ∈ spatialSpliceFramePatch R (outerIndex (!side)) := by
    have h₂ := abs_le.mp (member_window side (hbound.trans (by linarith : r ≤ R/2)))
    cases side
    · change R/16 < z.1 + -breakingCenter false R
      simp only [Bool.not_false,breakingShift,ite_true] at h₂
      linarith
    · change z.1 + -breakingCenter true R < -R/16
      simp only [Bool.not_true,breakingShift,Bool.false_eq_true,ite_false] at h₂
      linarith
  have hcont : Continuous fun z : Point ↦ z+(-breakingCenter side R,0) :=
    continuous_id.add continuous_const
  filter_upwards [(hcont.continuousAt).preimage_mem_nhds
    ((isOpen_spatialSpliceFramePatch _ _).mem_nhds hp),stripClosed_mem_nhds hz] with w hw hw'
  have hc : w+(-breakingCenter side R,0) ∈ Floer.closedStrip := by
    change (w+(-breakingCenter side R,0)).2 ∈ Icc (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have he : w+(-breakingCenter side R,0)+(breakingCenter side R,0) = w := by
    ext <;> simp [add_assoc]
  rw [← he]
  exact hR _ ⟨hw,hc⟩

end StripLocation

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
