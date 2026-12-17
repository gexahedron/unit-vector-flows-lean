module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Chart
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Pass from the common domain to the actual section, without reselecting the tube. -/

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

local instance movingEndAttachLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance movingEndAttachFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndAttachProper : ProperSpace (Point →L[ℝ] Feature) := by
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

theorem attach_end_equation (hω : form.IsNondegenerate) (B : EndBounds (D := D))
    (P : C(Square, Target)) (C : EndChart W forward j₀ j₁ K₀ T₀ δ B P)
    (U : Set Jet) (hU : IsOpen U)
    (hBU : (range B.clock ×ˢ B.frameSet) ×ˢ closedBall (0 : Point →L[ℝ] Feature) B.jetBound ⊆ U)
    (hDom : U ×ˢ ball (0 : Fibre) B.radius ⊆
      domain (endReadout W forward T₀ B.readout) (ambientSphereOpen (D := D)))
    (l r : ℝ) (hv : ∀ z ∈ openStrip, z.1 ∉ Icc l r →
      continuationNativeResidual (Datum T₀) P z = 0) :
    ∃ S : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P, S.toEndChart = C := by
  obtain ⟨bg,hb,hjet⟩ := exists_jetBackground_mem C.features C.features_smooth C.jets
  have hk : IsCompact ((range B.clock ×ˢ B.frameSet) ×ˢ
      closedBall (0 : Point →L[ℝ] Feature) B.jetBound) :=
    ((isCompact_range B.clock.continuous).prod B.compact).prod (isCompact_closedBall _ _)
  have hbg (z : Point) : bg z ∈ (range B.clock ×ˢ B.frameSet) ×ˢ
      closedBall (0 : Point →L[ℝ] Feature) B.jetBound := by
    refine ⟨?_,(hb z).2⟩
    obtain ⟨q,hq⟩ := (hb z).1
    rw [← hq]
    refine ⟨⟨q,?_⟩, C.features_mem q⟩
    rw [C.features_eq]
    rfl
  have hmem := mem_boundedCompositionDomain_of_mem hk.isClosed hBU bg hbg
  have hd : U ×ˢ ball (0 : Fibre) C.tube.radius ⊆
      domain (endReadout W forward T₀ B.readout) (ambientSphereOpen (D := D)) := by
    rw [C.radius]
    exact hDom
  obtain ⟨Ψ,hs,hphys⟩ := moving_restored_at_positive_neck W forward hω
    Kplus Kminus bplus bminus C.tube T₀ (endReadout W forward T₀ B.readout)
    (endReadout_smooth W forward T₀ B.smooth) endClock endClock_smooth
    (stripMap C.features) C.features_smooth C.clock C.read bg U hmem hjet hd
    hU hk hBU hbg c l r (by rw [C.centre]; exact hv)
  exact ⟨⟨C,Ψ,hs,hphys⟩,rfl⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
