module

public import JainFirst.Unconditional.RelativeIdentityRegularity.ReferenceRadius
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout

/-!
# Moving the reference readout on the original certified identity tube

The certified reference attachment is constructed on the shear-invariant
ambient sphere domain.  Its finite readout therefore has the same
coefficient domain at every neck parameter.  On the local reference
neighborhood it is exactly the actual relative moving tube, based on the
original `C.S` and the original weighted displacement space.

This is finite geometric attachment data.  It does not assert the existence
of a completed joint nonlinear section or identify an independently
selected moving chart with the certified cylindrical one.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.RelativeIdentityRegularity

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Pairwise
  Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationSection
  Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Features" => (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {u₀ : C(Square, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {F : CobordismFixedBoundaryAmbientFrame
    (cobordismFixedBoundary_fullAmbientInclusion D) u₀}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube
    (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ u₀ F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (D → R²))}

/-- The moving reference data exists on the exact supplied certified tube,
with the ambient domain already chosen to be invariant under all shears. -/
theorem exists_certifiedMovingReference
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) (T₀ : ℝ) :
    Nonempty (CertifiedReferenceReadout C (|T₀| + 2)
      (ambientSphereOpen (D := D))) := by
  apply exists_certifiedReferenceReadout C (|T₀| + 2) (by positivity)
    isOpen_ambientSphereOpen
  rintro _ ⟨x, rfl⟩
  exact inclusion_mem_ambientSphereOpen x

/-- The identity face uses the same certified tube and bounded clock with
cutoff two; it does not select a new regular datum. -/
theorem exists_certifiedIdentityReference
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) :
    Nonempty (CertifiedReferenceReadout C 2 (ambientSphereOpen (D := D))) := by
  simpa only [abs_zero, zero_add] using exists_certifiedMovingReference C 0

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (forward : Bool) {T₀ : ℝ}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  (Q : CertifiedReferenceReadout C (|T₀| + 2) (ambientSphereOpen (D := D)))

/-- Joint smoothness of the actual finite readout uses the original
readout and the appended smooth source clock. -/
theorem certifiedReference_movingReadout_smooth :
    ContDiff ℝ ∞
      (relativePhysicalReadout W forward T₀
        (certifiedReferenceSourceClock (E := Fibre) (W := Ambient))
        (certifiedReferenceFiniteReadout T)) :=
  contDiff_relativePhysicalReadout W forward T₀
    contDiff_certifiedReferenceSourceClock contDiff_certifiedReferenceFiniteReadout

/-- The entire constructed coefficient neighborhood survives every neck
parameter, without changing its local radius or original spatial tube. -/
theorem certifiedReference_movingCoefficientDomain (neck : ℝ) :
    Q.backgroundDomain ×ˢ ball (0 : Fibre) Q.radius ⊆
      domain
        (fun p : Features × Fibre ↦ relativePhysicalReadout W forward T₀
          (certifiedReferenceSourceClock (E := Fibre) (W := Ambient))
          (certifiedReferenceFiniteReadout T) (neck, p))
        (ambientSphereOpen (D := D)) := by
  rw [domain_relativePhysicalReadout_eq W forward T₀
    contDiff_certifiedReferenceSourceClock contDiff_certifiedReferenceFiniteReadout]
  exact Q.coefficientDomain

/-- On the reference parameter neighborhood the finite moving readout is
literally the relative motion of the original certified tube.  The local
ball restricts only its domain; `C.S` itself remains unchanged. -/
theorem certifiedReference_movingReadout_eq_tube
    {neck : ℝ} (hneck : neck ∈ Ioo (T₀ - 1) (T₀ + 1))
    {z : Point} (hz : z ∈ Floer.closedStrip) {x : Fibre}
    (hx : x ∈ ball 0 Q.radius) :
    relativePhysicalReadout W forward T₀
        (certifiedReferenceSourceClock (E := Fibre) (W := Ambient))
        (certifiedReferenceFiniteReadout T)
        (neck, (stripMap Q.compactFeature z, x)) =
      incl ((relativeMovingTube W forward C.S T₀ neck).tube (z, x)) := by
  change planarGaugeAmbientMotion W
    (relativeFiniteClock forward T₀
      (neck, certifiedReferenceSourceClock (stripMap Q.compactFeature z)))
    (certifiedReferenceFiniteReadout T (stripMap Q.compactFeature z, x)) = _
  rw [Q.clock_eq z hz, Q.readout_eq z hz x hx]
  have hclock :
      relativeFiniteClock forward T₀
          (neck, (continuationBoundedLength (|T₀| + 2) z.1, z.2)) =
        sectionGaugeClock forward T₀ neck (stripParameter z.1, chordParameter z.2) := by
    rw [relativeFiniteClock_eq_sectionGaugeClock forward T₀ neck
      (show (continuationBoundedLength (|T₀| + 2) z.1, z.2) ∈ Floer.closedStrip from hz)]
    exact sectionGaugeClock_at_boundedLength forward T₀ hneck z.1 (chordParameter z.2)
  rw [hclock, planarGaugeAmbientMotion_inclusion]
  rfl

/-- The same readback in the producer's full-radius interface.  The
restricted reference is a deterministic radius restriction of `C.S`. -/
theorem certifiedReference_movingReadout_eq_restrictedTube
    {neck : ℝ} (hneck : neck ∈ Ioo (T₀ - 1) (T₀ + 1))
    {z : Point} (hz : z ∈ Floer.closedStrip) {x : Fibre}
    (hx : x ∈ ball 0 Q.restrictedTube.radius) :
    relativePhysicalReadout W forward T₀
        (certifiedReferenceSourceClock (E := Fibre) (W := Ambient))
        (certifiedReferenceFiniteReadout T)
        (neck, (stripMap Q.compactFeature z, x)) =
      incl ((relativeMovingTube W forward Q.restrictedTube T₀ neck).tube (z, x)) :=
  relativePhysicalReadout_eq_tube W forward T₀ hneck Q.restrictedTube
    certifiedReferenceSourceClock (certifiedReferenceFiniteReadout T)
    (stripMap Q.compactFeature) Q.clock_eq Q.restrictedTube_readout_eq hz hx

/-- At the reference parameter the finite readout is the original compact
readout on every finite feature and displacement, before restriction. -/
theorem certifiedReference_movingReadout_reference (p : Features × Fibre) :
    relativePhysicalReadout W forward T₀
        (certifiedReferenceSourceClock (E := Fibre) (W := Ambient))
        (certifiedReferenceFiniteReadout T) (T₀, p) =
      T.smoothReadout (p.1.2, p.2) := by
  rw [relativePhysicalReadout_reference]
  rfl

/-- The whole compactified chart map agrees at the reference neck for every
weighted state; both complete chord paths are therefore held literally. -/
theorem certifiedReference_movingMap_reference
    (b : StripW1p δ planes 4) :
    (relativeMovingTube W forward C.S T₀ T₀).map b = C.S.map b :=
  relativeMovingTube_map_reference W forward C.S T₀ b

end JainFirst.Unconditional.RelativeIdentityRegularity
