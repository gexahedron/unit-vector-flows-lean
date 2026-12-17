module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Assembly
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! One family over the original length coordinate for either side of the breaking. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped Matrix.Norms.Operator BoundedContinuousFunction ContDiff ENNReal Manifold Topology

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

local instance movingEndFamilyLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance movingEndFamilyFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndFamilyProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
local notation "mid" => stripTransportMidpoint
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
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

structure EndFamilyAt (a b : C(Square, Target)) (U : ℝ → C(Square, Target)) (f : ℝ → ℝ) where
  positive : 0 < T₀
  start : ℝ
  start_ge : 2 * T₀ + 4 ≤ start
  transports : EndTransports a b
  bounds : EndBounds (D := D)
  field : ∀ R, start ≤ R → RotationAt transports (U R) R (f (R/2))
  equation : ∀ R, start ≤ R →
    EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c bounds (U R)
  same : ∀ R (h : start ≤ R), (equation R h).frame = endFrame W forward T₀ (field R h).rotation

theorem end_family [Nonempty N₀] [Nonempty N₁] (hω : form.IsNondegenerate)
    (hδ : 0 ≤ δ) (hT : 0 < T₀)
    (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {a b : C(Square,Target)} (U : ℝ → C(Square,Target)) (f : ℝ → ℝ)
    (p : J → UnitSphere) (H : EndTransports a b)
    (hf : ∀ᶠ R in atTop, Nonempty (RotationAt H (U R) R (f (R/2))))
    (hu : ∀ᶠ R in atTop,
      sphereCoordsC (U R) (mid,mid) = p ∧
      ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (U R)) S₀ ∧
      (∀ q, U R (q,chordStart) ∈ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀) ∧
      (∀ q, U R (q,chordFinish) ∈ range j₁) ∧
      ∀ z ∈ openStrip, 1 < |z.1-f (R/2)| → continuationNativeResidual (Datum T₀) (U R) z = 0) :
    Nonempty (EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c a b U f) := by
  obtain ⟨B,hB⟩ := assemble_end W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c
    hω hδ hj₀ hclosed₀ hclosed₁ H p
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2 * T₀ + 4)).and (hf.and hu))
  let F := fun R h ↦ Classical.choice (hR₀ R h).2.1
  have hex (R : ℝ) (h : R₀ ≤ R) :
      ∃ S : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B (U R),
        S.frame = endFrame W forward T₀ (F R h).rotation := by
    obtain ⟨hm,hs,hl,hup,hoff⟩ := (hR₀ R h).2.2
    exact hB _ R _ (F R h) hm hs hl hup hoff
  choose S hS using hex
  exact ⟨⟨hT,R₀,(hR₀ R₀ le_rfl).1,H,B,F,S,hS⟩⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
