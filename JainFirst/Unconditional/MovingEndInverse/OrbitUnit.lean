module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol
public import JainFirst.Unconditional.MovingEndInverse.PointModel
public import JainFirst.Unconditional.MovingEndInverse.OrbitImage
public import JainFirst.Unconditional.MovingEndInverse.OrbitJet
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Unconditional.MovingEndInverse.OrbitLocation
public import JainFirst.Unconditional.MovingEndInverse.Orbit
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.CobordismFixedBoundaryRetraction

/-! The selected translation test has physical derivative one in the orbit frame. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 120000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance endOrbitUnitFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

namespace CobordismFixedBoundarySpatialSectionData

open NativeSelectedContinuationReadoutDraft


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

def unit_response (V : Point → E ≃L[ℝ] E) (J : InteriorPhaseTest E) : Prop :=
  (∀ z, 0 ≤ J.cutoff z) ∧
  (∫ z, J.cutoff z * J.covector (V z
    (mfderivWithin 𝓘(ℝ,Point) I (stripMap u.map) Floer.closedStrip z ds)) ∂μ) = 1

theorem unit_response_of_frame
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) (J : InteriorPhaseTest E)
    (hn : ∀ z, 0 ≤ J.cutoff z)
    (h : (∫ z, J.cutoff z * J.covector
      (cobordismFixedBoundary_longitudinalField u.map F.frame z) ∂μ) = 1) :
    unit_response u (C.S.frame 0) J := by
  refine ⟨hn,Eq.trans ?_ h⟩
  apply integral_congr_ae
  filter_upwards [JainFirst.Native.Slice.Block.stripOpen_ae] with z hz
  have hc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  let f : E ≃L[ℝ] E := F.frame (stripParameter z.1,chordParameter z.2)
  let g : E ≃L[ℝ] E := C.S.frame 0 z
  have he : g.symm = f := ContinuousLinearEquiv.ext (funext fun a ↦ C.orbit_frame hc a)
  have he' : g = f.symm := by rw [← he]; rfl
  change J.cutoff z * J.covector (g _) = J.cutoff z * J.covector (f.symm _)
  rw [he']

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
