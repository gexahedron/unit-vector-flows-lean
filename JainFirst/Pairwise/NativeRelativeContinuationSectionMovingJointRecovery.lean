module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointEnergy
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRegularity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReferenceTransport
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingNormalize
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsReconstruction
public import JainFirst.Floer.StripEndTopology

/-!
# Recover a finite-energy strip after the moving chart change

One fixed tube supplies the bounded coordinates and the anchor for the
energy estimate. On the common tails the change of neck is the identity.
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

omit [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]

private theorem uniform_background_bound {X : Type} [NormedAddCommGroup X]
    (f : Point →ᵇ X) : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, ‖f z‖ ≤ c :=
  ⟨‖f‖, norm_nonneg _, f.norm_coe_le_norm⟩

/-- The two original full end jets give the anchor for the tube at T₀. -/
theorem memLp_reference_longitudinal_two
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hInput : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    {b : StripW1p δ C.planes 4} (hb : b ∈ C.tube.region)
    (hξ : ContDiffOn ℝ ∞ (C.tube.fullBoundedValue b : Point → Fibre)
      Floer.closedStrip) :
    MemLp (fun z ↦ fderiv ℝ
      (incl ∘ stripMap (C.tube.map b)) z (1, 0)) 2 ν := by
  have hFeature : ContDiffOn ℝ ∞ (stripMap C.compactFeature) Floer.closedStrip := by
    rw [← C.feature_eq_stripMap]
    exact C.feature_smooth
  have hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) C.tube.radius,
      C.readout (stripMap C.compactFeature z, x) =
        incl (C.tube.tube (z, x)) := by
    intro z hz x hx
    rw [← C.feature_eq_stripMap]
    exact C.readout_eq z hz x hx
  obtain ⟨M, hM, hJet⟩ := uniform_background_bound
    (X := ReferenceJet D) C.background
  have hBound : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap C.compactFeature) Floer.closedStrip z‖ ≤
        M := by
    intro z hz
    rw [← C.feature_eq_stripMap]
    calc
      ‖fderivWithin ℝ C.feature Floer.closedStrip z‖ ≤
          ‖C.background z‖ := by
        rw [C.background_jet z hz, Prod.norm_def]
        exact le_max_right _ _
      _ ≤ M := hJet z
  have hCentre := SpatialStripTube.continuation_centre_memLp_longitudinal_two
    u hδ.le hEnd incl (incl).contMDiff hInput hOutput
  rw [← C.map_zero] at hCentre
  exact C.tube.continuation_memLp_physicalLongitudinal_anchored_two
    hδ b hb hξ C.compactFeature hFeature C.readout C.readout_smooth
    incl hPhysical M hM hBound hCentre

/-- At either compactified end the moving clock has the same value at
both necks. On the finite strip the chart carries the two tracks. -/
theorem whole_sides (T : ℝ) (b : State) (hb : b ∈ C.tube.region) (c : ChordInterval) :
    (S T).map b (c,chordStart) ∈ cobordismFixedBoundaryLower (profile W forward T c) K₀ ∧
      (S T).map b (c,chordFinish) ∈ range j₁ := by
  have hStart (t : ChordInterval) :
      (S T).map b (chordStart,t) = u.map (chordStart,t) :=
    (C.relativeTube_ends W forward T b t).1.trans (u.atOutput t).symm
  have hFinish (t : ChordInterval) :
      (S T).map b (chordFinish,t) = u.map (chordFinish,t) :=
    (C.relativeTube_ends W forward T b t).2.trans (u.atInput t).symm
  obtain ⟨r,rfl⟩ := stripParameterHomeomorph.surjective c
  induction r using EReal.rec with
  | bot =>
    simpa only [stripParameterHomeomorph_bot,hStart,profile,compactClock_chordStart] using
      And.intro (u.atLower chordStart) (u.atUpper chordStart)
  | coe s =>
    simpa only [stripParameterHomeomorph_coe] using C.relativeTube_sides W forward T b hb s
  | top =>
    simpa only [stripParameterHomeomorph_top,hFinish,profile,compactClock_chordFinish] using
      And.intro (u.atLower chordFinish) (u.atUpper chordFinish)

private theorem slice_smooth {f : ℝ × Point → Target}
    (h : ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞ f (univ ×ˢ Floer.closedStrip)) (t : ℝ) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (fun w : Point ↦ f (t,w)) Floer.closedStrip := by
  have hc : ContDiff ℝ ∞ (fun w : Point ↦ (t,w)) := contDiff_const.prodMk contDiff_id
  have hm : MapsTo (fun w : Point ↦ (t,w)) Floer.closedStrip
      (univ ×ˢ Floer.closedStrip) := fun _ hw ↦ ⟨mem_univ _,hw⟩
  exact h.comp hc.contMDiff.contMDiffOn hm

private theorem gauge_smooth (T T' : ℝ) (v : C(Square, Target))
    (h : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap v) Floer.closedStrip) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap (sectionGaugePhysicalMap W forward T T' v)) Floer.closedStrip :=
  slice_smooth (sectionGaugePhysicalMap_jointSmooth W forward T v h) T'

/-- Smoothness in the actual chart gives a core coordinate in the same
state space. Energy uses the original solution at the reference neck. -/
theorem core_and_longitudinal
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hInput : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOutput : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    {b : State} (hb : b ∈ C.tube.region)
    {T : ℝ} (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap ((S T).map b)) Floer.closedStrip) :
    b ∈ C.tube.core ∧ MemLp
      (fun z ↦ fderiv ℝ (incl ∘ stripMap ((S T).map b)) z (1,0)) 2 ν := by
  have hBack : sectionGaugePhysicalMap W forward T T₀ ((S T).map b) = C.tube.map b := by
    rw [relativeMovingTube_map,sectionGaugePhysicalMap_inverse]
  have hRef : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (C.tube.map b)) Floer.closedStrip := by
    rw [← hBack]
    exact gauge_smooth T T₀ _ hSmooth
  have hFeature : ContDiffOn ℝ ∞ (stripMap C.compactFeature) Floer.closedStrip := by
    rw [← C.feature_eq_stripMap]
    exact C.feature_smooth
  have hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) C.tube.radius,
      C.readout (stripMap C.compactFeature z, x) =
        incl (C.tube.tube (z, x)) := by
    intro z hz x hx
    rw [← C.feature_eq_stripMap]
    exact C.readout_eq z hz x hx
  have hξ := C.tube.continuation_value_smooth_of_physicalSmooth
    incl C.compactFeature hFeature C.readout C.readout_smooth
    hPhysical hb hRef
  have hCore : b ∈ C.tube.core :=
    C.tube.mem_core_of_fullBoundedValue_contDiffOn hδ.le hb hξ
  have hs := C.memLp_reference_longitudinal_two hδ hEnd hInput hOutput hb hξ
  refine ⟨hCore,memLp_longitudinal_of_equal_tails
    ((incl).contMDiff.comp_contMDiffOn hRef).contDiffOn
    ((incl).contMDiff.comp_contMDiffOn hSmooth).contDiffOn (|T₀| + 2) ?_ hs⟩
  intro z hz
  exact congrArg incl (relativeMovingTube_local_tails W forward C.tube T₀ hT
    (mem_sourceTails_of_le_abs hz) b (chordParameter z.2))

end MovingReferenceReadout
end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
