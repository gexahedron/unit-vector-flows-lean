module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTails
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Native coverage in the moving reference chart

Choose the open set before the nearby solution, its equation or its rate.
The recovered state belongs to the original weighted space, with the
original planes. Only the readout depends on the nearby neck.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout JainFirst.Native.StripAnalysis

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

/-- Inverse coverage on a single open neighbourhood of the physical map. -/
theorem exists_joint_coverage (c : HilbertParameters × HilbertParameters)
    (hj₀ : ∀ t, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 t) K₀)
    (hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc (0 : ℝ) 1))
    (hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc (0 : ℝ) 1))
    (hu : ContinuationStripFullEndJets u δ) :
    ∀ r > (0 : ℝ), ∃ O : Set (Parameter × C(Square, Target)),
      IsOpen O ∧ ((T₀,c),u.map) ∈ O ∧
      (∀ q ∈ O, q.1 ∈ movingNeckNeighborhood T₀) ∧
      ∀ (p : Parameter) {K' : ContinuationData form}
        (v : ContinuationStrip K'
          (fun t ↦ cobordismFixedBoundaryLower (profile W forward p.1 t) K₀)
          (fun _ ↦ range j₁) input output),
        ContinuationStripFullEndJets v δ → (p,v.map) ∈ O →
        ∃ x ∈ C.tube.region, x ∈ C.tube.core ∧
          ‖C.tube.fullBoundedValue x‖ < r ∧ (S p.1).map x = v.map := by
  intro r hr
  obtain ⟨B,hB,hχ⟩ := C.referenceFeature_firstJetBound
  have hs := referencePullback_smooth W forward T₀ u.map u.smooth
  obtain ⟨η,hη,_,_,hRecovery⟩ :=
    C.referenceCompactTube.exists_nativeWeightedRecovery_fixed_tracePlanes
      C.referenceFrame C.referenceLower C.referenceUpper hB C.referenceFrame.matrix_smooth
      hs hχ C.planes_eq_reference C.rawTube C.raw_compactTube
      (min (r / 2) (C.rawTube.radius / 2))
      (lt_min (half_pos hr) (half_pos C.rawTube.radius_pos)) (min_le_right _ _)
  obtain ⟨O,hO,h0,hN,hNear⟩ :=
    exists_pullback_neighbourhood W forward (T₀,c) u.map hη
  refine ⟨O,hO,h0,hN,?_⟩
  intro p K' v hv hm
  let w := sectionGaugePhysicalMap W forward p.1 0 v.map
  have hSide (s : ℝ) :
      w (stripParameter s,chordParameter 0) ∈ range j₀ ∧
        w (stripParameter s,chordParameter 1) ∈ range j₁ := by
    have h₀ : chordParameter 0 = chordStart :=
      projIcc_of_mem zero_le_one chordStart.property
    have h₁ : chordParameter 1 = chordFinish :=
      projIcc_of_mem zero_le_one chordFinish.property
    rw [h₀,h₁,hj₀ (stripParameter s)]
    unfold w
    rw [sectionGaugePhysicalMap_lower_iff,sectionGaugePhysicalMap_upper]
    exact ⟨v.atLower _,v.atUpper _⟩
  obtain ⟨x,hx,ξ,hMap,hξ,hJet,hRead⟩ :=
    hRecovery w (referencePullback_smooth W forward p.1 v.map v.smooth) hSide
      (fun z _ ↦ hNear p v.map hm z) (reference_difference_decay v hu hv hIn hOut)
  have hVal : ‖C.rawTube.fullBoundedValue x‖ ≤
      min (r / 2) (C.rawTube.radius / 2) := by
    apply (BoundedContinuousFunction.norm_le
      (le_min (half_pos hr).le (half_pos C.rawTube.radius_pos).le)).2
    intro w
    rw [C.rawTube.fullBoundedValue_apply,
      C.rawTube.value_smooth ξ x hξ hJet]
    exact (mem_ball_zero_iff.mp (hRead _ (closedStripValuePoint w).property).1).le
  have hCore : x ∈ C.rawTube.core := by
    change x ∈ C.rawTube.valueTube.region ∩ range (representedInclusion δ _)
    exact ⟨hx, ⟨⟨(ξ, x), hξ, hJet⟩, rfl⟩⟩
  have hBound : ‖C.rawTube.fullBoundedValue x‖ < r :=
    hVal.trans_lt ((min_le_left _ _).trans_lt (by linarith : r / 2 < r))
  have he : (S p.1).map x = v.map := by
    rw [C.physicalMap_from_raw,hMap]
    exact sectionGaugePhysicalMap_inverse W forward p.1 0 v.map
  refine ⟨x,?_,?_,?_,he⟩ <;> rw [C.tube_eq_relative_raw]
  · exact hx
  · exact hCore
  · exact hBound

end MovingReferenceReadout
end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
