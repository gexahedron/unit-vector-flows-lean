module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Coordinates
public import JainFirst.Unconditional.MovingEndFrames.Increment
public import JainFirst.Unconditional.MovingEndInverse.ParameterAE
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Invariance of the framed residual outside the fixed support of the homotopy derivative. -/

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

local instance breakingTailsLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingTailsFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingTailsProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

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
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c


open NativeRelativeContinuationMoving
local notation "Param" => ℝ × (Λ × Λ)
local notation "familyD" => (fun p : Param ↦ translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "Read" B:max => endReadout W forward T₀ (EndBounds.readout B)
local notation "Pjet" => (Coefficients.parameterAmbientStructure incl fullAmbientNormalize familyD)
local notation "Fjet" => (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize familyD)
local notation "Equation" B:max y:max => EndEquation W forward j₀ j₁ K₀ T₀ δ
  Kplus Kminus bplus bminus c B y

local instance breakingTailsJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {planes : Bool → ℝ → Submodule ℝ
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
  (S : SpatialStripTube
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (M := CobordismFixedBoundaryAmbient (D → UnitSphere)) δ planes)


open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.MovingEndInverse

def physicalMemberValue (b : StripW1p δ planes 4) (σ : ℝ) (z : Point) : Fibre :=
  let U := relativeMovingTube W forward S T₀ (T₀+σ)
  U.frame b z (continuationNativeResidual (Datum (T₀+σ)) (U.map b) z)

theorem tail_position {z : Point} (h : |T₀|+2 < |z.1|) : z.1 ∈ sourceTails (|T₀|+2) := by
  rcases lt_abs.mp h with hh | hh
  · exact Or.inr hh.le
  · exact Or.inl (show z.1 ≤ -(|T₀|+2) by linarith)

theorem physicalMemberValue_tail (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    {σ : ℝ} (hσ : T₀+σ ∈ Ioo (T₀-1) (T₀+1)) {z : Point} (hz : z ∈ S₀)
    (ht : |T₀|+2 < |z.1|) :
    physicalMemberValue W forward T₀ δ Kplus Kminus bplus bminus c S b σ z =
      S.frame b z (continuationNativeResidual (ContinuationData.ofStripData A) (S.map b) z) := by
  let U := relativeMovingTube W forward S T₀ (T₀+σ)
  have he : stripMap (U.map b) =ᶠ[𝓝 z] stripMap (S.map b) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst.abs).mem_nhds ht] with w hw
    exact relativeMovingTube_local_tails W forward S T₀ hσ (tail_position T₀ hw)
      b (chordParameter w.2)
  have hf : (U.frame b z : Fibre ≃L[ℝ] Fibre) = S.frame b z := by
    rw [U.frame_eq_tubeFrame hb hz,S.frame_eq_tubeFrame hb hz]
    exact S.postcomposeContinuationGauge_frame_eq_of_identity
      (relativeContinuationTubeGauge W forward T₀ (T₀+σ)) z
      (fun y ↦ sectionGaugeMotion_local_tails W forward T₀ hσ
        (tail_position T₀ ht) (chordParameter z.2) y)
      (S.value b ⟨z,hz⟩) (S.value_ball hb _)
  have hm := continuationNativeResidual_eq_of_germ (Datum (T₀+σ)) (U.map b) (S.map b) he
  change (U.frame b z : Fibre ≃L[ℝ] Fibre)
    (continuationNativeResidual (Datum (T₀+σ)) (U.map b) z : Fibre) = _
  rw [hf,hm,moving_residual_local_tails Kplus Kminus bplus bminus T₀ hσ c (S.map b) z
    (tail_position T₀ ht)]
  rfl

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
