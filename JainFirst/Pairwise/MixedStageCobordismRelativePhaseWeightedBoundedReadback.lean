module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseCompactMapReadback
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Strips
import Mathlib.Topology.ContinuousMap.Compact

/-! The exact compactified mixed tube recovers the same bounded physical
value field used by the native weighted section, in the sup norm. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 24000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square,M)} (F : CobordismFixedBoundaryAmbientFrame i u₀)
  (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Maps" => C(Square,M)
local notation "Values" => (Point →ᵇ E)

local instance mixedStageCobordismRelativePhaseBoundedReadbackP4 : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩
local notation "State" => StripW1p δ planes 4

/-- On one open neighbourhood of the actual compactified map, the
continuous mixed-tube coordinates pull back to exactly the original
bounded native full-value reader. -/
theorem exists_mixedStageCobordismRelativePhase_continuousBoundedReadback
    (S : SpatialStripTube I (M := M) δ planes) (hTube : S.compactTube = T.tube)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip) :
    ∃ (V : Set Maps) (R : Maps → Values),
      IsOpen V ∧ u₀ ∈ V ∧ ContinuousOn R V ∧ R u₀ = 0 ∧
      ∀ b : State, b ∈ S.region → S.map b ∈ V →
        R (S.map b) = S.fullBoundedValue b := by
  obtain ⟨O, read, hO, h0, hReadCont, hReadZero, hRead⟩ :=
    exists_mixedStageCobordismRelativePhaseCompactMapReadback F T hu
  let η : C(Point,Square) :=
    ⟨fun z ↦ (stripParameter z.1,chordParameter z.2),
      (Floer.continuous_stripParameter.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)⟩
  let R (m : Maps) : Values := (BoundedContinuousFunction.mkOfCompact (read m)).compContinuous η
  have hR : ContinuousOn R O := ((BoundedContinuousFunction.continuous_compContinuous η).comp
    (ContinuousMap.isometryEquivBoundedOfCompact Square E).continuous).comp_continuousOn hReadCont
  have hR0 : R u₀ = 0 := by
    ext z
    change read u₀ (η z) = 0
    rw [hReadZero]
    rfl
  let V := O ∩ R ⁻¹' ball (0 : Values) S.radius
  have hV : IsOpen V := hR.isOpen_inter_preimage hO isOpen_ball
  have hV0 : u₀ ∈ V := ⟨h0, by
    change R u₀ ∈ ball (0 : Values) S.radius
    rw [hR0]
    exact mem_ball_self S.radius_pos⟩
  refine ⟨V,R,hV,hV0,hR.mono inter_subset_left,hR0,?_⟩
  intro b hb hm
  ext z
  let q := η z
  let x := read (S.map b) q
  have hx : x ∈ ball (0 : E) S.radius := by
    apply mem_ball_zero_iff.mpr
    exact ((R (S.map b)).norm_coe_le_norm z).trans_lt (mem_ball_zero_iff.mp hm.2)
  have hy : S.fullBoundedValue b z ∈ ball (0 : E) S.radius := by
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hb _
  have hxTube : S.tube (z,x) = S.map b q := by
    rw [← S.compactTube_pullback, hTube]
    exact ((hRead (S.map b) hm.1).1 q).2
  have hyTube : S.tube (z,S.fullBoundedValue b z) = S.map b q := by
    rw [← S.compactTube_pullback, S.fullBoundedValue_apply, ← S.compactValues_pullback b hb z]
    rfl
  exact S.tube_injective z hx hy (hxTube.trans hyTube.symm)

end JainFirst.Pairwise
