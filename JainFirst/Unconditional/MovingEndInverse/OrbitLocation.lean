module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol
public import JainFirst.Unconditional.MovingEndInverse.PointModel
public import JainFirst.Unconditional.MovingEndInverse.OrbitImage
public import JainFirst.Unconditional.MovingEndInverse.OrbitJet
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.CobordismFixedBoundaryRetraction

/-! The same fixed strip supplies the model with the two required boundary traces. -/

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
local instance endOrbitLocationFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output)
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

namespace CobordismFixedBoundarySpatialSectionData

open NativeSelectedContinuationReadoutDraft

def orbitLocation (hδ : 0 ≤ δ) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁)) :
    StripLocation i (CobordismFixedBoundaryFeatures E W) δ u.toContinuation
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) := by
  have ht := cobordismFixedBoundary_originalWeightedTube_sideTangents F T h₀ h₁ hδ C.S
    C.compactTube_eq le_rfl
  have hm : C.S.fullBoundedValue 0 ∈ ball 0 (min C.S.radius T.radius) := by
    rw [map_zero]
    exact mem_ball_self (lt_min C.S.radius_pos T.radius_pos)
  refine ⟨_,C.S,0,C.S.zero_mem_core,C.centre,ht.1 0 C.S.zero_mem_core hm,ht.2 0 C.S.zero_mem_core hm,
    C.orbitImage,_,C.orbit_represents u.smooth,C.centreSymbol,C.orbit_jet u.smooth hZero,?_⟩
  filter_upwards [C.centreSymbol_ae] with z hz x
  simp only [hz,map_zero,add_zero]

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
