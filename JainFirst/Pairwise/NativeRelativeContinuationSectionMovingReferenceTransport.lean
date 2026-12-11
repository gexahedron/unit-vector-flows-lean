module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference

/-! The original reference readout keeps its literal full chords and actual
moving boundary carriers at every later finite neck. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  NativeCylindricalSelectedComparison NativeSelectedContinuationSection
  NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The images of the same original brane satisfy the literal clock
cocycle. No new boundary embedding is chosen at an intermediate neck. -/
theorem referenceBraneImage_cocycle (B : BraneData I Target)
    (T₀ T : ℝ) (q : Square) :
    (B.continuationGaugeImage ((relativeContinuationTubeGauge W forward 0 T₀).action q)).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward T₀ T).action q) =
      B.continuationGaugeImage ((relativeContinuationTubeGauge W forward 0 T).action q) := by
  have he :
      ((relativeContinuationTubeGauge W forward T₀ T).action q) ∘
          ((relativeContinuationTubeGauge W forward 0 T₀).action q) ∘ B.embedding =
        ((relativeContinuationTubeGauge W forward 0 T).action q) ∘ B.embedding := by
    funext x
    exact sectionGaugeMotion_comp W forward 0 T₀ T q (B.embedding x)
  exact congrArg (fun e : B.carrier → Target ↦
    ({ B with embedding := e } : BraneData I Target)) he

variable
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel D)) ∞ N₀
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel D)) ∞ N₁
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {T₀ δ : ℝ}
  {u : ContinuationStrip K
    (fun c ↦ cobordismFixedBoundaryLower (profile W forward T₀ c) K₀)
    (fun _ ↦ range j₁) input output}
  (A : MovingReferenceReadout W forward j₀ j₁ K₀ T₀ u δ)

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Both original complete chord paths hold for every state at every neck. -/
theorem MovingReferenceReadout.relativeTube_ends
    (T : ℝ) (b : StripW1p δ A.planes 4) (t : ChordInterval) :
    (relativeMovingTube W forward A.tube T₀ T).map b (chordStart, t) = output t ∧
      (relativeMovingTube W forward A.tube T₀ T).map b (chordFinish, t) = input t := by
  have h := relativeMovingTube_chords W forward A.tube T₀ T b t
  exact ⟨h.1.trans (A.ends b t).1, h.2.trans (A.ends b t).2⟩

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The same regional state has the original prescribed moving tracks at
that geometric parameter, including the fixed opposite boundary. -/
theorem MovingReferenceReadout.relativeTube_sides
    (T : ℝ) (b : StripW1p δ A.planes 4) (hb : b ∈ A.tube.region) (s : ℝ) :
    (relativeMovingTube W forward A.tube T₀ T).map b (stripParameter s, chordStart) ∈
        cobordismFixedBoundaryLower (profile W forward T (stripParameter s)) K₀ ∧
      (relativeMovingTube W forward A.tube T₀ T).map b (stripParameter s, chordFinish) ∈
        range j₁ := by
  refine ⟨(relativeMovingTube_lower_iff W forward A.tube T₀ T b (stripParameter s) K₀).2
    (A.sides b hb s).1, ?_⟩
  rw [relativeMovingTube_upper]
  exact (A.sides b hb s).2

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₁ ∞ N₁] in
/-- The lower physical frame reads the exact tangent of the original
relative boundary, after both actual chart motions are composed. -/
theorem MovingReferenceReadout.relativeTube_lower_tangent
    (T : ℝ) (b : StripW1p δ A.planes 4) (hb : b ∈ A.tube.core) (s : ℝ) (v : Fibre) :
    (relativeMovingTube W forward A.tube T₀ T).frame b (s, 0) v ∈ A.planes false s ↔
      ((cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward 0 T).action (stripParameter s, chordStart))).TangentAt
          (stripMap ((relativeMovingTube W forward A.tube T₀ T).map b) (s, 0)) v := by
  let B := (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordStart))
  let _ : IsManifold B.model ∞ B.carrier := inferInstanceAs (IsManifold I₀ ∞ N₀)
  have hB : ContMDiff B.model I ∞ B.embedding :=
    ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordStart)).contMDiff.comp
      j₀.contMDiff
  have hz : (s, (0 : ℝ)) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  have h := A.tube.postcomposeContinuationGauge_tangentAt_displaced
    (relativeContinuationTubeGauge W forward T₀ T)
    (A.tube.core_subset_region hb) hz (A.planes false s) B hB (A.lower_tangent b hb s) v
  have hC : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  simpa only [relativeMovingTube, hC, B, referenceBraneImage_cocycle W forward] using h

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] in
/-- The upper tangent is transported by the same genuine inverse frame;
the actual upper physical track remains unchanged. -/
theorem MovingReferenceReadout.relativeTube_upper_tangent
    (T : ℝ) (b : StripW1p δ A.planes 4) (hb : b ∈ A.tube.core) (s : ℝ) (v : Fibre) :
    (relativeMovingTube W forward A.tube T₀ T).frame b (s, 1) v ∈ A.planes true s ↔
      ((cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        ((relativeContinuationTubeGauge W forward 0 T).action (stripParameter s, chordFinish))).TangentAt
          (stripMap ((relativeMovingTube W forward A.tube T₀ T).map b) (s, 1)) v := by
  let B := (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
    ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordFinish))
  let _ : IsManifold B.model ∞ B.carrier := inferInstanceAs (IsManifold I₁ ∞ N₁)
  have hB : ContMDiff B.model I ∞ B.embedding :=
    ((relativeContinuationTubeGauge W forward 0 T₀).action (stripParameter s, chordFinish)).contMDiff.comp
      j₁.contMDiff
  have hz : (s, (1 : ℝ)) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
  have h := A.tube.postcomposeContinuationGauge_tangentAt_displaced
    (relativeContinuationTubeGauge W forward T₀ T)
    (A.tube.core_subset_region hb) hz (A.planes true s) B hB (A.upper_tangent b hb s) v
  have hC : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  simpa only [relativeMovingTube, hC, B, referenceBraneImage_cocycle W forward] using h

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
