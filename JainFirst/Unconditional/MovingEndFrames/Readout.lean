module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Uniform derivatives of the actual finite readout for every parameter in the fixed interval. -/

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

local instance movingEndReadoutLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance movingEndReadoutFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndReadoutProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)


def endPhysical (T₀ : ℝ) (B : EndBounds (D := D)) :
    ℝ × (Feature × Fibre) → Ambient :=
  relativePhysicalReadout W forward T₀ endClock (endReadout W forward T₀ B.readout)

theorem endPhysical_smooth (T₀ : ℝ) (B : EndBounds (D := D)) :
    ContDiff ℝ ∞ (endPhysical W forward T₀ B) :=
  contDiff_relativePhysicalReadout W forward T₀ endClock_smooth
    (endReadout_smooth W forward T₀ B.smooth)

private theorem compactDerivatives {X Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Z} (hf : ContDiff ℝ ∞ f) {K : Set X} (hk : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, ∀ q ∈ K, ‖iteratedFDeriv ℝ n f q‖ ≤ C := by
  have hs := hf.continuous_iteratedFDeriv (m := n) (by simp)
  exact hk.exists_bound_of_continuousOn hs.continuousOn

/-- Bounds for all orders in the parameter, features and fibre variable,
with the complete radius and independent of the strip or breaking length. -/
theorem endPhysical_uniform (T₀ : ℝ) (B : EndBounds (D := D)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ T ∈ Icc (T₀-1) (T₀+1), ∀ f ∈ range B.clock ×ˢ B.frameSet,
      ∀ v ∈ closedBall (0 : Fibre) B.radius,
        ‖iteratedFDeriv ℝ n (endPhysical W forward T₀ B) (T,f,v)‖ ≤ C := by
  have hk : IsCompact (Icc (T₀-1) (T₀+1) ×ˢ
      ((range B.clock ×ˢ B.frameSet) ×ˢ closedBall (0 : Fibre) B.radius)) :=
    isCompact_Icc.prod (((isCompact_range B.clock.continuous).prod B.compact).prod
      (isCompact_closedBall _ _))
  obtain ⟨C,hC⟩ := compactDerivatives (endPhysical_smooth W forward T₀ B) hk n
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro T hT f hf v hv
  exact (hC (T,f,v) ⟨hT,hf,hv⟩).trans (le_max_left _ _)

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

theorem EndChart.features_range (q : Square) : A.features q ∈ range B.clock ×ˢ B.frameSet := by
  refine ⟨⟨q,?_⟩,A.features_mem q⟩
  rw [A.features_eq]
  rfl

theorem EndChart.physical {T : ℝ} (hT : T ∈ Ioo (T₀-1) (T₀+1))
    {z : Point} (hz : z ∈ S₀) {w : Fibre} (hw : w ∈ ball (0:Fibre) B.radius) :
    endPhysical W forward T₀ B (T,stripMap A.features z,w) =
      incl ((relativeMovingTube W forward A.tube T₀ T).tube (z,w)) :=
  relativePhysicalReadout_eq_tube W forward T₀ hT A.tube endClock
    (endReadout W forward T₀ B.readout) (stripMap A.features) A.clock A.read hz
      (by rw [A.radius]; exact hw)

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
