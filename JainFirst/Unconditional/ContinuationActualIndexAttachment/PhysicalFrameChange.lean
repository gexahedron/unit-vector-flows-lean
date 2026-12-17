module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalReadout
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# Frame change from the original physical readouts
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => volume.restrict (Floer.openStrip : Set Point)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {P Q : Bool → ℝ → Submodule ℝ E}

local instance : ProperSpace E := FiniteDimensional.proper ℝ E

open JainFirst.Pairwise.NativeSelectedContinuationSection

variable {A X Y : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}
  {S : SpatialStripTube I (M := M) δ P} {U : SpatialStripTube I (M := M) δ Q}

local notation "Jet" => X × (Point →L[ℝ] X)

open _root_.JainFirst.Pairwise (cobordismFixedBoundary_smoothLeftInverse)

variable (R : PhysicalReadout i S X) (R' : PhysicalReadout i U Y)

def frameChange (z : Point) : E →L[ℝ] E :=
  (cobordismFixedBoundary_smoothLeftInverse (fiberDerivative R'.read (R'.feature z,0))).comp
    (fiberDerivative R.read (R.feature z,0))

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem frameChange_bounds :
    ContDiffOn ℝ ∞ (frameChange R R') closedStrip ∧ MemLp (frameChange R R') ∞ ν ∧
      MemLp (stripFibreJetField (frameChange R R')) ∞ ν := by
  obtain ⟨_,C,B,hK,hInj,hMaps,hC,hB⟩ := R.bounds
  obtain ⟨_,C',B',hK',hInj',hMaps',hC',hB'⟩ := R'.bounds
  exact RegionalReadoutJets.readout_frameChange_memLp R.read R'.read R.read_smooth R'.read_smooth
    R.feature R'.feature (fun _ ↦ 0) (fun _ ↦ 0)
    R.smooth R'.smooth contDiffOn_const contDiffOn_const hK hK' hInj hInj' hMaps hMaps'
    C C' B B' hC hC' hB hB'

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem frameChange_eq (h : S.map 0 = U.map 0) (z : Point) (hz : z ∈ closedStrip) :
    frameChange R R' z =
      (U.tube_frame z 0 (mem_ball_self U.radius_pos)).toContinuousLinearMap.comp
        (S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm.toContinuousLinearMap := by
  have hp : S.tube (z,0) = U.tube (z,0) := by
    have hs := S.stripMap_eq_tube_fullBoundedValue S.zero_mem_region hz
    have hu := U.stripMap_eq_tube_fullBoundedValue U.zero_mem_region hz
    rw [_root_.map_zero,h] at hs
    rw [_root_.map_zero] at hu
    exact hs.symm.trans hu
  have hinj : Injective (vertical R'.read (R'.feature z,0)) := by
    have he := R'.injective (R'.background z) (subset_closure (mem_range_self _))
    rw [R'.background_jet z hz] at he
    exact he
  apply ContinuousLinearMap.ext
  intro a
  change cobordismFixedBoundary_smoothLeftInverse (vertical R'.read (R'.feature z,0))
    (vertical R.read (R.feature z,0) a) =
      U.tube_frame z 0 (mem_ball_self U.radius_pos)
        ((S.tube_frame z 0 (mem_ball_self S.radius_pos)).symm a)
  rw [vertical_matches_frame R.read S i i.contMDiff R.feature R.read_smooth R.read_eq
    hz (mem_ball_self S.radius_pos) a]
  rw [hp]
  exact inverse_matches_frame R'.read U i i.contMDiff R'.feature R'.read_smooth R'.read_eq
    hz (mem_ball_self U.radius_pos) hinj _

end JainFirst.Unconditional.ContinuationActualIndexAttachment
