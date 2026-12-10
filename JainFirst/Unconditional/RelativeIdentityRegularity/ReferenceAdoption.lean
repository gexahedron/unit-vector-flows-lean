module

public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceGeometry
public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceMoving
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
import all JainFirst.Unconditional.ContinuationBreakingIndex.NativeRadius
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground

/-!
# Moving reference from the original certified identity chart

The moving reference record is built from the original certified C and the
already constructed finite Q. Both its tube and rawTube are exactly
Q.restrictedTube. No frame, tube, weight, datum or background is reselected.

The frame and compact tube are transported through the reference-gauge
identity. The resulting record retains the same original data.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option maxRecDepth 4096

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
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
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
  (hj₀ : ∀ c, range j₀ = cobordismFixedBoundaryLower (profile W forward 0 c) K₀)
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {A : StripData form} {K : ContinuationData form}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  (u : ContinuationStrip K
    (fun c ↦ cobordismFixedBoundaryLower (profile W forward 0 c) K₀)
    (fun _ ↦ range j₁) input output)
  (Fr : CobordismFixedBoundaryAmbientFrame
    (cobordismFixedBoundary_fullAmbientInclusion D) u.map)
  (T : CobordismFixedBoundaryCompactTube
    (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ u.map Fr.matrix)
  (h₀ : ∀ c, u.map (c,chordStart) ∈ range j₀)
  (h₁ : ∀ c, u.map (c,chordFinish) ∈ range j₁)
  {δ : ℝ}

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map Fr.frame h₀ h₁

variable (C : CobordismFixedBoundarySpatialSectionData A T δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map Fr.frame h₀ h₁))
  (Q : CertifiedReferenceReadout C 2 (ambientSphereOpen (D := D)))

/-- The actual peer reference is obtained by wrapping the same original
certificate. Positivity is inherited from the original packet; no new
analytic or target-regularity premise is used. -/
def certifiedReference_as_movingReference (hδ : 0 ≤ δ) :
    MovingReferenceReadout W forward j₀ j₁ K₀ 0 u δ := by
  let Fr₀ : CobordismFixedBoundaryAmbientFrame incl
      (sectionGaugePhysicalMap W forward 0 0 u.map) := {
    frame := Fr.frame
    matrix := Fr.matrix
    matrix_eq := by
      intro q v
      have hq := congrArg (fun f : C(Square, Target) ↦ f q)
        (sectionGaugePhysicalMap_reference W forward 0 u.map)
      exact (Fr.matrix_eq q v).trans
        (congrArg (fun x : Target ↦
          (mfderiv Model 𝓘(ℝ, Ambient) incl x : Fibre →L[ℝ] Ambient)
            (Fr.frame q v : Fibre)) hq).symm
    matrix_smooth := Fr.matrix_smooth
  }
  let hLo₀ : ∀ c, sectionGaugePhysicalMap W forward 0 0 u.map
      (c,chordStart) ∈ range j₀ := by
    simpa only [sectionGaugePhysicalMap_reference] using h₀
  let hHi₀ : ∀ c, sectionGaugePhysicalMap W forward 0 0 u.map
      (c,chordFinish) ∈ range j₁ := by
    simpa only [sectionGaugePhysicalMap_reference] using h₁
  let Tc₀ : CobordismFixedBoundaryCompactTube incl j₀ j₁
      (sectionGaugePhysicalMap W forward 0 0 u.map) Fr₀.matrix := {
    radius := T.radius
    radius_pos := T.radius_pos
    tube := T.tube
    smoothReadout := T.smoothReadout
    readout_smooth := T.readout_smooth
    tube_continuous := T.tube_continuous
    fiber_smooth := T.fiber_smooth
    physical_smooth := by
      simpa only [sectionGaugePhysicalMap_reference] using T.physical_smooth
    center_eq := by
      simpa only [sectionGaugePhysicalMap_reference] using T.center_eq
    exact_readout := by
      simpa only [sectionGaugePhysicalMap_reference] using T.exact_readout
    center_deriv := by
      simpa only [sectionGaugePhysicalMap_reference] using T.center_deriv
    fiber_injective := T.fiber_injective
    readout_deriv_injective := by
      simpa only [sectionGaugePhysicalMap_reference] using T.readout_deriv_injective
    lower_exact := by
      simpa only [sectionGaugePhysicalMap_reference] using T.lower_exact
    upper_exact := by
      simpa only [sectionGaugePhysicalMap_reference] using T.upper_exact
  }
  have hCompact : Q.restrictedTube.compactTube = T.tube :=
    Q.restrictedTube_compactTube.trans C.compactTube_eq
  have hTangents := cobordismFixedBoundary_movingWeightedTube_sideTangents
    Fr T h₀ h₁ hδ Q.restrictedTube hCompact Q.radius_le_compact
    (relativeContinuationTubeGauge W forward 0 0)
  have hTubeIdentity :
      Q.restrictedTube.postcomposeContinuationGauge
        (relativeContinuationTubeGauge W forward 0 0) = Q.restrictedTube :=
    relativeMovingTube_eq_reference W forward Q.restrictedTube 0
  rw [hTubeIdentity] at hTangents
  refine {
    «planes» := planes
    tube := Q.restrictedTube
    map_zero := Q.restrictedTube_map_zero
    ends := ?_
    sides := ?_
    lower_tangent := hTangents.1
    upper_tangent := hTangents.2
    feature := stripMap Q.compactFeature
    feature_smooth := Q.feature_smooth
    readout := certifiedReferenceFiniteReadout T
    readout_smooth := contDiff_certifiedReferenceFiniteReadout (T := T)
    clock := certifiedReferenceSourceClock
    clock_smooth := contDiff_certifiedReferenceSourceClock
    clock_eq := ?_
    readout_eq := Q.restrictedTube_readout_eq
    background := Q.background
    backgroundDomain := Q.backgroundDomain
    backgroundDomain_open := Q.backgroundDomain_open
    background_mem := Q.background_mem
    background_jet := Q.background_jet
    coefficientDomain := Q.restrictedTube_coefficientDomain
    compactFeature := Q.compactFeature
    feature_eq_stripMap := rfl
    referenceFrame := Fr₀
    referenceLower := hLo₀
    referenceUpper := hHi₀
    referenceCompactTube := Tc₀
    planes_eq_reference := ?_
    referenceFeature_firstJetBound := ?_
    rawTube := Q.restrictedTube
    raw_compactTube := ?_
    raw_radius := rfl
    raw_radius_le_compact := ?_
    raw_map_zero := ?_
    raw_frame_zero := ?_
    tube_eq_relative_raw := (relativeMovingTube_eq_reference W forward Q.restrictedTube 0).symm
  }
  · intro b t
    have h := certifiedReference_ends Fr T h₀ h₁ C Q b t
    exact ⟨h.1.trans (u.atOutput t),h.2.trans (u.atInput t)⟩
  · intro b hb s
    have h := certifiedReference_sides Fr T h₀ h₁ C Q hδ b hb s
    exact ⟨(hj₀ (stripParameter s)) ▸ h.1,h.2⟩
  · intro z hz
    simpa only [abs_zero,zero_add] using Q.clock_eq z hz
  · have hPlanes : ∀ (v : C(Square, Target)) (hv : v = u.map)
        (lo : ∀ c, v (c,chordStart) ∈ range j₀)
        (hi : ∀ c, v (c,chordFinish) ∈ range j₁),
        planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v Fr.frame lo hi := by
      intro v hv
      subst v
      intro lo hi
      rfl
    exact hPlanes _ (sectionGaugePhysicalMap_reference W forward 0 u.map) hLo₀ hHi₀
  · let _ : NormedAddCommGroup (CobordismFixedBoundarySpatialJets Fibre Ambient) := by
      unfold CobordismFixedBoundarySpatialJets
      infer_instance
    refine ⟨‖C.background‖,norm_nonneg _,?_⟩
    intro z hz
    change ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures incl
      (sectionGaugePhysicalMap W forward 0 0 u.map) Fr.matrix)
        Floer.closedStrip z‖ ≤ ‖C.background‖
    rw [sectionGaugePhysicalMap_reference]
    exact certifiedReference_physicalFeature_firstJetBound C z hz
  · exact hCompact
  · exact Q.radius_le_compact
  · simpa only [sectionGaugePhysicalMap_reference] using Q.restrictedTube_map_zero
  · intro z ξ h0
    change ((C.S.tube_frame z 0
        (ball_subset_ball Q.radius_le_original h0)).symm ξ : Fibre) =
      (Fr.frame (stripParameter z.1, chordParameter z.2) ξ : Fibre)
    exact C.centreFrame z ξ (ball_subset_ball Q.radius_le_original h0)

@[simp] theorem certifiedReference_as_movingReference_planes (hδ : 0 ≤ δ) :
    (certifiedReference_as_movingReference W forward j₀ j₁ K₀ hj₀ u
      Fr T h₀ h₁ C Q hδ).planes = planes := rfl

@[simp] theorem certifiedReference_as_movingReference_tube (hδ : 0 ≤ δ) :
    (certifiedReference_as_movingReference W forward j₀ j₁ K₀ hj₀ u
      Fr T h₀ h₁ C Q hδ).tube = Q.restrictedTube := rfl

@[simp] theorem certifiedReference_as_movingReference_rawTube (hδ : 0 ≤ δ) :
    (certifiedReference_as_movingReference W forward j₀ j₁ K₀ hj₀ u
      Fr T h₀ h₁ C Q hδ).rawTube = Q.restrictedTube := rfl

end JainFirst.Unconditional.RelativeIdentityRegularity
