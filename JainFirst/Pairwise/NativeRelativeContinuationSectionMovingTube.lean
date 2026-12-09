module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube

/-!
# The actual relative moving-boundary family of completed weighted tubes

Starting from a completed native tube at one finite reference neck, the exact
relative clock constructs a completed tube at every real neck.  The underlying
weighted state space, its value reader, radius, core and region are literally
unchanged.  The physical maps and their inverse vertical differential frames
are transported by the genuine source-dependent target diffeomorphism.

The lower boundary is exactly the original relative moving profile, the full
upper boundary and both complete chords are fixed, and the chart change is the
identity on the common physical tails near the reference neck.  Joint physical
smoothness includes both source derivatives of the taper.  No transformed
continuation datum or completed nonlinear coefficient realization is assumed
to follow from this construction.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Target(" D ")" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model(" D ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre(" D ")" => ((ℂ × (R² × R²)) × (D → R²))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The actual parameter-relative boundary shear as a compactified tube gauge.
It acts on the original physical target and leaves the source coordinates fixed. -/
def relativeContinuationTubeGauge (T₀ T : ℝ) :
    ContinuationTubeGauge Model(D) (M := Target(D)) where
  action := fun q ↦ planarGaugeDiffeomorph W (sectionGaugeClock forward T₀ T q)
  jointContinuous := (contMDiff_planarGaugeMotion W).continuous.comp
    (((continuous_sectionGaugeClock forward T₀ T).comp continuous_fst).prodMk continuous_snd)
  physicalSmooth := by
    have hclock : ContDiffOn ℝ ∞
        (fun z : Point ↦ sectionGaugeClock forward T₀ T
          (stripParameter z.1, chordParameter z.2)) JainFirst.Floer.closedStrip :=
      (contDiffOn_sectionGaugeClock_spatial forward T₀).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun _ hz ↦ ⟨mem_univ _, hz⟩)
    have hτ : ContMDiffOn ((𝓘(ℝ, Point)).prod Model(D)) 𝓘(ℝ) ∞
        (fun p : Point × Target(D) ↦ sectionGaugeClock forward T₀ T
          (stripParameter p.1.1, chordParameter p.1.2))
        (JainFirst.Floer.closedStrip ×ˢ univ) :=
      hclock.contMDiffOn.comp contMDiff_fst.contMDiffOn (fun _ hz ↦ hz.1)
    exact (contMDiff_planarGaugeMotion W).comp_contMDiffOn
      (hτ.prodMk contMDiff_snd.contMDiffOn)

@[simp] theorem relativeContinuationTubeGauge_action (T₀ T : ℝ) (q : Square) (x : Target(D)) :
    (relativeContinuationTubeGauge W forward T₀ T).action q x =
      sectionGaugeMotion W forward T₀ T q x := rfl

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre(D)}
  (S : SpatialStripTube Model(D) (M := Target(D)) δ planes)

/-- Transport a fixed completed weighted tube by the actual relative clock.
The inverse frame is the chain rule furnished by `postcomposeContinuationGauge`. -/
def relativeMovingTube (T₀ T : ℝ) : SpatialStripTube Model(D) (M := Target(D)) δ planes :=
  S.postcomposeContinuationGauge (relativeContinuationTubeGauge W forward T₀ T)

@[simp] theorem relativeMovingTube_value (T₀ T : ℝ) :
    (relativeMovingTube W forward S T₀ T).value = S.value := rfl

@[simp] theorem relativeMovingTube_fullBoundedValue (T₀ T : ℝ) :
    (relativeMovingTube W forward S T₀ T).fullBoundedValue = S.fullBoundedValue := rfl

@[simp] theorem relativeMovingTube_radius (T₀ T : ℝ) :
    (relativeMovingTube W forward S T₀ T).radius = S.radius := rfl

@[simp] theorem relativeMovingTube_core (T₀ T : ℝ) :
    (relativeMovingTube W forward S T₀ T).core = S.core := rfl

@[simp] theorem relativeMovingTube_region (T₀ T : ℝ) :
    (relativeMovingTube W forward S T₀ T).region = S.region := rfl

@[simp] theorem relativeMovingTube_compactTube (T₀ T : ℝ) (q : Square) (x : Fibre(D)) :
    (relativeMovingTube W forward S T₀ T).compactTube (q, x) =
      sectionGaugeMotion W forward T₀ T q (S.compactTube (q, x)) := rfl

@[simp] theorem relativeMovingTube_map_apply (T₀ T : ℝ)
    (b : StripW1p δ planes 4) (q : Square) :
    (relativeMovingTube W forward S T₀ T).map b q =
      sectionGaugeMotion W forward T₀ T q (S.map b q) := rfl

/-- The completed tube uses exactly the previously constructed physical map;
this is an equality on the entire compactified strip. -/
theorem relativeMovingTube_map (T₀ T : ℝ) (b : StripW1p δ planes 4) :
    (relativeMovingTube W forward S T₀ T).map b =
      sectionGaugePhysicalMap W forward T₀ T (S.map b) :=
  ContinuousMap.ext fun _ ↦ rfl

@[simp] theorem relativeMovingTube_map_reference (T : ℝ) (b : StripW1p δ planes 4) :
    (relativeMovingTube W forward S T T).map b = S.map b := by
  rw [relativeMovingTube_map, sectionGaugePhysicalMap_reference]

/-- Every point of both original full chords is retained for every completed
state, with the original state reader and without relabelling endpoints. -/
theorem relativeMovingTube_chords (T₀ T : ℝ) (b : StripW1p δ planes 4)
    (t : ChordInterval) :
    (relativeMovingTube W forward S T₀ T).map b (chordStart, t) =
        S.map b (chordStart, t) ∧
      (relativeMovingTube W forward S T₀ T).map b (chordFinish, t) =
        S.map b (chordFinish, t) := by
  rw [relativeMovingTube_map]
  exact sectionGaugePhysicalMap_chords W forward T₀ T (S.map b) t

theorem relativeMovingTube_upper (T₀ T : ℝ) (b : StripW1p δ planes 4)
    (c : ChordInterval) :
    (relativeMovingTube W forward S T₀ T).map b (c, chordFinish) =
      S.map b (c, chordFinish) := by
  rw [relativeMovingTube_map]
  exact sectionGaugePhysicalMap_upper W forward T₀ T (S.map b) c

/-- The original lower-profile support at the reference neck is transported
to the actual moving support at the new neck, with the same sphere factors. -/
theorem relativeMovingTube_lower_iff (T₀ T : ℝ) (b : StripW1p δ planes 4)
    (c : ChordInterval) (K : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) :
    (relativeMovingTube W forward S T₀ T).map b (c, chordStart) ∈
        cobordismFixedBoundaryLower (profile W forward T c) K ↔
      S.map b (c, chordStart) ∈
        cobordismFixedBoundaryLower (profile W forward T₀ c) K := by
  rw [relativeMovingTube_map]
  exact sectionGaugePhysicalMap_lower_iff W forward T₀ T (S.map b) c K

/-- A single neighborhood of a finite reference neck has common exact tails
for every completed state and the entire closed time interval. -/
theorem relativeMovingTube_local_tails (T₀ : ℝ) {T s : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    (hs : s ∈ sourceTails (|T₀| + 2))
    (b : StripW1p δ planes 4) (t : ChordInterval) :
    (relativeMovingTube W forward S T₀ T).map b (stripParameter s, t) =
      S.map b (stripParameter s, t) := by
  rw [relativeMovingTube_map]
  exact sectionGaugePhysicalMap_local_tails W forward T₀ hT hs t (S.map b)

/-- On the identical dense smooth core the transported physical maps are
jointly smooth in the neck and both original strip coordinates. -/
theorem relativeMovingTube_jointSmooth_core (T₀ : ℝ)
    {b : StripW1p δ planes 4} (hb : b ∈ S.core) :
    ContMDiffOn 𝓘(ℝ, ℝ × Point) Model(D) ∞
      (fun p : ℝ × Point ↦ stripMap ((relativeMovingTube W forward S T₀ p.1).map b) p.2)
      (univ ×ˢ JainFirst.Floer.closedStrip) := by
  simpa only [relativeMovingTube_map] using
    sectionGaugePhysicalMap_jointSmooth W forward T₀ (S.map b) (S.map_smooth_on_core hb)

end JainFirst.Pairwise.NativeRelativeContinuationMoving
