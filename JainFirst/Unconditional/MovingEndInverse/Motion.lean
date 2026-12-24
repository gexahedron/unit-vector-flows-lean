module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
public import JainFirst.Unconditional.MovingEndInverse.Tail
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Equivariance of the parameter variation at the same point in any retained member chart. -/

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

local instance breakingMotionLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance breakingMotionFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance breakingMotionProper : ProperSpace (Point →L[ℝ] Feature) := by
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

local instance breakingMotionJet : ProperSpace Jet := by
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
open JainFirst.Unconditional.RelativeIdentityRegularity

private theorem movingTube_apply (T₁ : ℝ) (z : Point) (v : Fibre) :
    (relativeMovingTube W forward S T₀ T₁).tube (z, v) =
      sectionGaugeMotion W forward T₀ T₁ (stripParameter z.1, chordParameter z.2)
        (S.tube (z, v)) := rfl

theorem member_gauge_comp (T₁ T₂ : ℝ) :
    relativeMovingTube W forward (relativeMovingTube W forward S T₀ T₁) T₁ T₂ =
      relativeMovingTube W forward S T₀ T₂ := by
  refine spatialTube_eq_of_coordinates _ _ ?_ ?_ ?_ ?_
  · simp only [relativeMovingTube_value]
  · simp only [relativeMovingTube_radius]
  · funext ⟨z, v⟩
    rw [movingTube_apply, movingTube_apply, movingTube_apply, sectionGaugeMotion_comp]
  · funext ⟨q, v⟩
    rw [relativeMovingTube_compactTube, relativeMovingTube_compactTube,
      relativeMovingTube_compactTube, sectionGaugeMotion_comp]

variable {planes' : Bool → ℝ → Submodule ℝ
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
  (U : SpatialStripTube
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (M := CobordismFixedBoundaryAmbient (D → UnitSphere)) δ planes')


theorem physicalMemberValue_germ (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (u : StripW1p δ planes' 4) (hu : u ∈ U.region)
    (σ : ℝ) {z : Point} (hz : z ∈ S₀)
    (he : stripMap (S.map b) =ᶠ[𝓝 z] stripMap (U.map u))
    (m : Fibre →L[ℝ] Fibre)
    (hm : ∀ v : Fibre, (S.frame b z : Fibre ≃L[ℝ] Fibre) v =
      m ((U.frame u z : Fibre ≃L[ℝ] Fibre) v)) :
    physicalMemberValue W forward T₀ δ Kplus Kminus bplus bminus c S b σ z =
      m (physicalMemberValue W forward T₀ δ Kplus Kminus bplus bminus c U u σ z) := by
  let g := relativeContinuationTubeGauge (D := D) W forward T₀ (T₀+σ)
  let d := g.action (stripParameter z.1, chordParameter z.2)
  let L : Target → Fibre ≃L[ℝ] Fibre :=
    fun x ↦ (d.mfderivToContinuousLinearEquiv (by simp) x).symm
  let S' := relativeMovingTube W forward S T₀ (T₀+σ)
  let U' := relativeMovingTube W forward U T₀ (T₀+σ)
  have he' : stripMap (S'.map b) =ᶠ[𝓝 z] stripMap (U'.map u) := by
    filter_upwards [he] with w hw
    exact congrArg (sectionGaugeMotion W forward T₀ (T₀+σ)
      (stripParameter w.1,chordParameter w.2)) hw
  have hx := continuationNativeResidual_eq_of_germ (Datum (T₀+σ)) _ _ he'
  have hf : (S'.frame b z : Fibre ≃L[ℝ] Fibre) =
      (L (stripMap (S.map b) z)).trans (S.frame b z) :=
    S.postcomposeContinuationGauge_frameAt_displaced g hb hz
  have hu' : (U'.frame u z : Fibre ≃L[ℝ] Fibre) =
      (L (stripMap (U.map u) z)).trans (U.frame u z) :=
    U.postcomposeContinuationGauge_frameAt_displaced g hu hz
  change (S'.frame b z : Fibre ≃L[ℝ] Fibre)
      (continuationNativeResidual (Datum (T₀+σ)) (S'.map b) z : Fibre) =
    m ((U'.frame u z : Fibre ≃L[ℝ] Fibre)
      (continuationNativeResidual (Datum (T₀+σ)) (U'.map u) z : Fibre))
  rw [hf,hu',hx,he.self_of_nhds]
  exact hm _

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
