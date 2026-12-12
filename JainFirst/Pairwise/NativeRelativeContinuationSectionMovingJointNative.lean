module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery

/-!
# Recovery of native moving strips at the varying neck

The center controls the longitudinal derivative. The density estimate
uses the actual structure at the candidate parameter.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR} {forward : Bool}
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

  {j₀ : SmoothEmbedding I₀ (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere))} {j₁ : SmoothEmbedding I₁ (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))} {K : ContinuationData form}
  {input output : C(ChordInterval, (CobordismFixedBoundaryAmbient (D → UnitSphere)))} {T₀ : ℝ}
  {u : ContinuationStrip K
    (fun c ↦ cobordismFixedBoundaryLower (profile W forward T₀ c) K₀)
    (fun _ ↦ range j₁) input output} {δ : ℝ}

namespace MovingReferenceReadout

variable (C : MovingReferenceReadout W forward j₀ j₁ K₀ T₀ u δ)

local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "State" => StripW1p δ C.planes 4
local notation "S" t:max => relativeMovingTube W forward C.tube T₀ t

local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local notation "Λ" => HilbertParameters

variable {A : StripData form} {O K' : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K')
  (bplus bminus : Λ)

local notation "datum" q:max => translatedData Kplus Kminus bplus bminus (q).1 (q).2

/-- At every nearby relative parameter, the weak equation and the core
readout of the very same section give a native finite-energy strip. -/
theorem native_of_completed_zero
    (hω : form.IsNondegenerate) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hInput : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    {b : State} (hb : b ∈ C.tube.region)
    {q : Parameter} (hq : q ∈ movingNeckNeighborhood T₀)
    (g : ℝ × N₀ → Target) (hg : ContMDiff (𝓘(ℝ).prod I₀) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod I₀)
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) I) ∞
      (NativeSelectedContinuationZeroCharts.boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding I₀ (fun p ↦ g (s,p)))
    (hRan : ∀ s, range (fun p ↦ g (s,p)) =
      cobordismFixedBoundaryLower (profile W forward q.1 (stripParameter s)) K₀)
    (hWeak : ∀ᵐ z ∂ν, let ξ := C.tube.fullBoundedValue b z
      SpatialStripTube.coordinateWeakDerivative b z (1, 0) +
        (S q.1).continuationPrincipalInFrame (datum q) z ξ
          (SpatialStripTube.coordinateWeakDerivative b z (0, 1)) +
        (S q.1).continuationZerothResidualInFrame (datum q) z ξ = 0)
    (hCoreEq : b ∈ C.tube.core → ∀ z ∈ Floer.openStrip,
      continuationNativeResidual (datum q) ((S q.1).map b) z = 0) :
    b ∈ C.tube.core ∧
      ∃ v : ContinuationStrip (datum q)
        (fun c ↦ cobordismFixedBoundaryLower (profile W forward q.1 c) K₀)
        (fun _ ↦ range j₁) input output, v.map = (S q.1).map b := by
  have hSides := C.whole_sides q.1 b hb
  have hSmooth := NativeSelectedContinuationZeroCharts.movingRelative_smooth
    (S q.1) b hb (datum q) hω incl hδ.le hWeak g hg hEmb hLag j₁ hj₁
    (by
      intro s
      rw [hRan]
      exact hSides (stripParameter s))
  obtain ⟨hCore,hds⟩ := C.core_and_longitudinal hδ hEnd hInput hOutput hb hq hSmooth
  have hEq := hCoreEq hCore
  have hEnergy := ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at
    (datum q) incl fullAmbientNormalize isOpen_ambientSphereOpen
    contMDiffOn_fullAmbientNormalize (by
      rintro _ ⟨x,rfl⟩
      exact inclusion_mem_ambientSphereOpen x)
    fullAmbientNormalize_inclusion (|q.1| + 2) (by positivity)
    (moving_structure_at_boundedLength Kplus Kminus bplus bminus q.1 q.2)
    ((S q.1).map b) hSmooth hEq hds
  exact ⟨hCore, ⟨(S q.1).map b, fun t ↦ (C.relativeTube_ends W forward q.1 b t).1,
    fun t ↦ (C.relativeTube_ends W forward q.1 b t).2,
    fun c ↦ (hSides c).1, fun c ↦ (hSides c).2, hSmooth, hEq, hEnergy⟩, rfl⟩

end MovingReferenceReadout
end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
