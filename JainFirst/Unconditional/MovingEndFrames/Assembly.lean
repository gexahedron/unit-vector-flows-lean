module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Unconditional.MovingEndFrames.Uniform
public import JainFirst.Unconditional.MovingEndFrames.Rotations
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound

/-! Keep the frame of the two fixed transports when the uniform readout is selected. -/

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

local instance movingEndAssemblyLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local instance movingEndAssemblyFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance movingEndAssemblyProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeRelativeContinuationMoving.CompositionTransition
local notation "mid" => stripTransportMidpoint
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

def endFrame (T : ℝ) {P : C(Square, Target)} (F : RotationField (sphereCoordsC P)) :
    CobordismFixedBoundaryAmbientFrame incl (sectionGaugePhysicalMap W forward T 0 P) :=
  movingAmbientFrame _ (F.ofEq (reference_sphere_coords W forward P T).symm)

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

theorem assemble_end [Nonempty N₀] [Nonempty N₁] (hω : form.IsNondegenerate)
    (hδ : 0 ≤ δ)
    (hj₀ : ∀ q, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 q) K₀)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {a b : C(Square,Target)} (H : EndTransports a b) (p : J → UnitSphere) :
    ∃ B : EndBounds (D := D), ∀ (P : C(Square,Target)) (R t : ℝ) (F : RotationAt H P R t),
      sphereCoordsC P (mid,mid) = p →
      ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap P) S₀ →
      (∀ q, P (q,chordStart) ∈ cobordismFixedBoundaryLower (profile W forward T₀ q) K₀) →
      (∀ q, P (q,chordFinish) ∈ range j₁) →
      (∀ z ∈ openStrip, 1 < |z.1-t| → continuationNativeResidual (Datum T₀) P z = 0) →
      ∃ S : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P,
        S.frame = endFrame W forward T₀ F.rotation := by
  obtain ⟨Kv,Bv,hKv,hKvB⟩ := end_pullback W forward T₀ H.compact H.positionBound
  let Kc : Set ℂ := (fun z : Target ↦ z.1.1) '' Kv
  have hKc : IsCompact Kc := hKv.image (continuous_fst.comp continuous_fst)
  obtain ⟨Cas,hCas0,hCas⟩ := exists_movingAmbientFrame_bound p
  let Kb₀ := incl '' (Kv ∩ range j₀)
  let Kb₁ := incl '' (Kv ∩ range j₁)
  have hc₀ : IsCompact Kb₀ := (hKv.inter_right hclosed₀).image (incl).contMDiff.continuous
  have hc₁ : IsCompact Kb₁ := (hKv.inter_right hclosed₁).image (incl).contMDiff.continuous
  have hi₀ : Kb₀ ⊆ range (incl ∘ j₀) := by
    rintro _ ⟨z,⟨-,n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  have hi₁ : Kb₁ ⊆ range (incl ∘ j₁) := by
    rintro _ ⟨z,⟨-,n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  obtain ⟨B,hB⟩ := uniform_end_equations W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus
    c hω hδ hj₀ (isCompact_movingFeatures p hKc) (fun f hf ↦ actualFrameFeature_movingFeatures p Kc hf)
    hc₀ hi₀ hc₁ hi₁ Bv (Cas * H.rotationBound)
  refine ⟨B,?_⟩
  intro P R t F hm hs hl hu ho
  obtain ⟨hk,hd⟩ := hKvB P hs F.position F.derivative
  let v := sectionGaugePhysicalMap W forward T₀ 0 P
  have hmid : sphereCoordsC v (mid,mid) = p :=
    (congrArg (fun u : C(Square,J → UnitSphere) ↦ u (mid,mid))
      (reference_sphere_coords W forward P T₀)).trans hm
  refine hB P (endFrame W forward T₀ F.rotation) hs hl hu ?_ ?_ ?_ hd ?_ (t-1) (t+1) ?_
  · intro q
    refine ⟨_,⟨hk _,?_⟩,rfl⟩
    rw [hj₀ q]
    exact (sectionGaugePhysicalMap_lower_iff W forward T₀ 0 P q K₀).2 (hl q)
  · intro q
    refine ⟨_,⟨hk _,?_⟩,rfl⟩
    rw [sectionGaugePhysicalMap_upper]
    exact hu q
  · exact movingFeature_mem v (F.rotation.ofEq (reference_sphere_coords W forward P T₀).symm)
      hmid (fun q ↦ ⟨_,hk q,rfl⟩)
  · intro z hz
    unfold endFrame
    refine (hCas _ _ hmid z hz).trans (mul_le_mul_of_nonneg_left ?_ hCas0)
    rw [RotationField.ofEq_matrixMap]
    exact F.rotation_jet z hz
  · intro z hz hout
    apply ho z hz
    by_contra! h
    exact hout ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
