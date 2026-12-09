module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase
public import JainFirst.Floer.StripLongitudinalShift

/-! Unique physical return chosen jointly with the exact bounded slice
on the same original weighted chart. The returned state of a shifted map
is asserted only when the original tube represents that map. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer NativeInterface.V2 Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 195000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance mixedStageCobordismRelativePhaseSelectedReturnExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "State" => StripW1p δ planes 4
local notation "Maps" => C(Square, M)

/-- The nonstationary physical orbit admits a normalized actual chart
phase with a continuous unique short return. The gauge acts on true
compactified maps, without differentiating full Sobolev translation. -/
theorem exists_mixedStageCobordismRelativePhaseSelectedReturn
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) (hδ : 0 ≤ δ)
    (orbit : State) (hNe : orbit ≠ 0)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1,chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds))) :
    ∃ (phase : ℝ → Maps → ℝ) (slice : State →L[ℝ] ℝ) (window : Set State),
      IsOpen window ∧ (0 : State) ∈ window ∧ window ⊆ C.S.region ∧ slice orbit = 1 ∧
      (∀ b ∈ window, phase 0 (C.S.map b) = slice b) ∧
      (∀ (v : Strip A input output) (a : ℝ), phase 0 (v.longitudinalShift a).map = phase a v.map) ∧
      ∃ ε > (0 : ℝ), ∃ U : Set Maps, IsOpen U ∧ u.map ∈ U ∧
        ∃ shift : Maps → ℝ, ContinuousOn shift U ∧ shift u.map = 0 ∧
          ∀ m ∈ U, shift m ∈ Ioo (-ε) ε ∧
            phase 0 (compactStripShift (shift m) m) = 0 ∧
            ∀ a ∈ Icc (-ε) ε, phase 0 (compactStripShift a m) = 0 → a = shift m := by
  obtain ⟨P⟩ := exists_mixedStageCobordismRelativeActualPhase u C hδ orbit hNe hRaw
  let phase := P.phase
  have hD₀ : 0 < deriv (fun a ↦ phase a u.map) 0 :=
    (show deriv (fun a ↦ phase a u.map) 0 = 1 from P.phase_slope.deriv).symm ▸ zero_lt_one
  refine ⟨phase,P.slice,P.window,P.window_open,P.window_zero,P.window_region,P.slice_normalized,P.reads_slice,?_,?_⟩
  · intro v a
    exact (congrArg (phase 0) (Strip.longitudinalShift_map v a)).trans (P.phase_shift a v.map).symm
  · obtain ⟨ε,hε,U,hU,huU,shift,hS,hS₀,hRoot⟩ :=
      exists_continuous_unique_small_shift phase P.phase_continuous P.phase_deriv_continuous P.phase_zero hD₀
    refine ⟨ε,hε,U,hU,huU,shift,hS,hS₀,?_⟩
    intro m hm
    obtain ⟨ha,hZero,hUniq⟩ := hRoot m hm
    exact ⟨ha,(P.phase_shift (shift m) m).symm.trans hZero,
      fun a ha' hP ↦ hUniq a ha' ((P.phase_shift a m).trans hP)⟩

end JainFirst.Pairwise
