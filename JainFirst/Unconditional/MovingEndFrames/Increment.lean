module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! The same source and boundary geometry on a parameter interval independent of the breaking length. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance movingEndIncrementLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "J" => (Bool ⊕ D)
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance movingEndIncrementFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndIncrementProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)


def endWidth (T : ℝ) := min (1/2 : ℝ) (T/2)

theorem endWidth_pos {T : ℝ} (h : 0 < T) : 0 < endWidth T :=
  lt_min (by norm_num) (half_pos h)

theorem endWidth_interval {T σ : ℝ} (hT : 0 < T) (hσ : |σ| < endWidth T) :
    0 < T + σ ∧ σ ∈ Ioo (-1 : ℝ) 1 ∧ T + σ ∈ Ioo (T-1) (T+1) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp (hσ.trans_le (min_le_left _ _))
  have hs := (abs_lt.mp (hσ.trans_le (min_le_right _ _))).1
  exact ⟨by linarith, ⟨by linarith, by linarith⟩, by constructor <;> linarith⟩

/-- An arbitrary compact phase-test window in either translated autonomous strip
eventually lies where the parameter shear is identically trivial. -/
theorem end_phase_tails (T M : ℝ) :
    ∀ᶠ L in atTop, ∀ s ∈ Icc (-M) M, s-L ∈ sourceTails (|T|+2) ∧ s+L ∈ sourceTails (|T|+2) := by
  filter_upwards [eventually_ge_atTop (M + |T| + 2)] with L hL s hs
  exact ⟨Or.inl (show s-L ≤ -(|T|+2) by linarith [hs.2]),
    Or.inr (show |T|+2 ≤ s+L by linarith [hs.1])⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)

variable {B : EndBounds (D := D)}
    {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (A : EndChart W forward j₀ j₁ K₀ T₀ δ B P)

theorem EndChart.full_ends
    (T : ℝ) (b : StripW1p δ A.planes 4) (t : ChordInterval) :
    (relativeMovingTube W forward A.tube T₀ T).map b (chordStart, t) = P (chordStart,t) ∧
      (relativeMovingTube W forward A.tube T₀ T).map b (chordFinish, t) = P (chordFinish,t) := by
  have h := relativeMovingTube_chords W forward A.tube T₀ T b t
  exact ⟨h.1.trans (A.ends b t).1, h.2.trans (A.ends b t).2⟩

/-- The same regional state has the original prescribed moving tracks at
that geometric parameter, including the fixed opposite boundary. -/
theorem EndChart.full_sides
    (T : ℝ) (b : StripW1p δ A.planes 4) (hb : b ∈ A.tube.region) (s : ℝ) :
    (relativeMovingTube W forward A.tube T₀ T).map b (stripParameter s, chordStart) ∈
        cobordismFixedBoundaryLower (profile W forward T (stripParameter s)) K₀ ∧
      (relativeMovingTube W forward A.tube T₀ T).map b (stripParameter s, chordFinish) ∈
        range j₁ := by
  refine ⟨(relativeMovingTube_lower_iff W forward A.tube T₀ T b (stripParameter s) K₀).2
    (A.sides b hb s).1, ?_⟩
  rw [relativeMovingTube_upper]
  exact (A.sides b hb s).2

theorem EndChart.anchored :
    (relativeMovingTube W forward A.tube T₀ (T₀+0)).map 0 = P := by
  rw [add_zero,relativeMovingTube_map_reference,A.centre]

theorem EndChart.fixed_tail {σ : ℝ} (ht : 0 < T₀) (hσ : |σ| < endWidth T₀)
    {s : ℝ} (hs : s ∈ sourceTails (|T₀|+2)) (t : ChordInterval) (x : StripW1p δ A.planes 4) :
    (relativeMovingTube W forward A.tube T₀ (T₀+σ)).map x (stripParameter s,t) =
      A.tube.map x (stripParameter s,t) ∧
    ∀ v, (relativeMovingTube W forward A.tube T₀ (T₀+σ)).compactTube ((stripParameter s,t),v) =
      A.tube.compactTube ((stripParameter s,t),v) := by
  have hh := (endWidth_interval ht hσ).2.2
  exact ⟨relativeMovingTube_local_tails W forward A.tube T₀ hh hs x t,
    fun v ↦ sectionGaugeMotion_local_tails W forward T₀ hh hs t _⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
