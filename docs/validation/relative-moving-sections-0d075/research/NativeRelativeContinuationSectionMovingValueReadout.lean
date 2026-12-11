module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTopology
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReference
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsPhysicalReadout

/-!
# Research draft: joint readback of the original moving coordinate value

Outside the active implementation manifest; no compilation or exhaustive
acceptance is claimed. The raw inverse and the actual two-neck physical gauge
give one open readout domain in parameter × compact-open map space. The
reader recovers the same original bounded fibre value at every neck.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2
  NativeRelativeContinuationSection NativeRelativeContinuationMoving.Readout

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Parameter" => ℝ × (HilbertParameters × HilbertParameters)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {Index : Type} [Fintype Index]
local notation "Target" => CobordismFixedBoundaryAmbient (Index → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel Index))
local notation "Fibre" => ((ℂ × (R² × R²)) × (Index → R²))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel Index)) ∞ N₀
    (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel Index)) ∞ N₁
    (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {K₀ : Set ((UnitSphere × UnitSphere) × (Index → UnitSphere))}
  {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
        (sphereProductModel Index))
    (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {K : ContinuationData form}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {p₀ : Parameter} {δ : ℝ}
  {u : ContinuationStrip K
    (fun c ↦ cobordismFixedBoundaryLower (profile W forward p₀.1 c) K₀)
    (fun _ ↦ range j₁) input output}
  (C : MovingReferenceReadout W forward j₀ j₁ K₀ p₀.1 u δ)

/-- The original reference chart and its later physical map use the same
raw state, by the full compactified gauge cocycle. -/
theorem MovingReferenceReadout.relativeTube_map_eq_raw
    (T : ℝ) (x : StripW1p δ C.planes 4) :
    (relativeMovingTube W forward C.tube p₀.1 T).map x =
      sectionGaugePhysicalMap W forward 0 T (C.rawTube.map x) := by
  rw [relativeMovingTube_map, C.tube_eq_relative_raw, relativeMovingTube_map,
    sectionGaugePhysicalMap_comp]

/-- One joint open domain in the original parameter and compact-open
physical-map topology continuously reads back the same bounded coordinate.
Its radius only restricts the original value ball; the tube and state
completion are unchanged. The readback holds at every finite neck. -/
theorem MovingReferenceReadout.exists_joint_continuous_valueReadout :
    ∃ (r : ℝ) (O : Set (Parameter × C(Square, Target))),
      0 < r ∧ IsOpen O ∧ (p₀, u.map) ∈ O ∧
      ∃ read : O → (Point →ᵇ Fibre), Continuous read ∧
        ∀ q x, x ∈ C.tube.region → ‖C.tube.fullBoundedValue x‖ < r →
          ∀ hx : (q, (relativeMovingTube W forward C.tube p₀.1 q.1).map x) ∈ O,
            read ⟨(q, (relativeMovingTube W forward C.tube p₀.1 q.1).map x), hx⟩ =
              C.tube.fullBoundedValue x := by
  obtain ⟨r, Oraw, hr, hOraw, hCenter, readRaw, hReadRaw, hReadback⟩ :=
    C.referenceCompactTube.exists_continuation_continuous_valueReadout
      C.rawTube C.raw_compactTube
  let pull : Parameter × C(Square, Target) → C(Square, Target) :=
    fun q ↦ sectionGaugePhysicalMap W forward q.1.1 0 q.2
  have hPull : Continuous pull :=
    (continuous_sectionGaugePhysicalMap_joint W forward).comp
      ((continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd)
  let O := pull ⁻¹' Oraw
  let toRaw (p : O) : Oraw := ⟨pull p.val, p.property⟩
  have hToRaw : Continuous toRaw :=
    (hPull.comp continuous_subtype_val).subtype_mk _
  refine ⟨r, O, hr, hOraw.preimage hPull, hCenter,
    readRaw ∘ toRaw, hReadRaw.comp hToRaw, ?_⟩
  intro q x hx hrx hm
  have hxRaw : x ∈ C.rawTube.region := by
    simpa only [C.tube_eq_relative_raw, relativeMovingTube_region] using hx
  have hPullMap :
      pull (q, (relativeMovingTube W forward C.tube p₀.1 q.1).map x) = C.rawTube.map x := by
    change sectionGaugePhysicalMap W forward q.1 0
      ((relativeMovingTube W forward C.tube p₀.1 q.1).map x) = C.rawTube.map x
    rw [C.relativeTube_map_eq_raw W forward q.1 x]
    exact sectionGaugePhysicalMap_inverse W forward 0 q.1 (C.rawTube.map x)
  have hRawMem : C.rawTube.map x ∈ Oraw := by
    change pull (q, (relativeMovingTube W forward C.tube p₀.1 q.1).map x) ∈ Oraw at hm
    rwa [hPullMap] at hm
  have hEq : toRaw ⟨(q, (relativeMovingTube W forward C.tube p₀.1 q.1).map x), hm⟩ =
      ⟨C.rawTube.map x, hRawMem⟩ := Subtype.ext hPullMap
  have hValue : C.rawTube.fullBoundedValue x = C.tube.fullBoundedValue x := by
    rw [C.tube_eq_relative_raw, relativeMovingTube_fullBoundedValue]
  have hrRaw : ‖C.rawTube.fullBoundedValue x‖ < r := by
    rw [hValue]
    exact hrx
  change readRaw (toRaw ⟨(q, (relativeMovingTube W forward C.tube p₀.1 q.1).map x), hm⟩) =
    C.tube.fullBoundedValue x
  rw [hEq, hReadback x hxRaw hrRaw hRawMem, hValue]

/-- The literal parameter-preserving physical map is jointly continuous
on the original completed regional state space and all family parameters. -/
theorem MovingReferenceReadout.continuousOn_joint_physicalMap :
    ContinuousOn
      (fun z : StripW1p δ C.planes 4 × Parameter ↦
        (z.2, (relativeMovingTube W forward C.tube p₀.1 z.2.1).map z.1))
      (C.tube.region ×ˢ (univ : Set Parameter)) := by
  have hBase : ContinuousOn
      (fun z : StripW1p δ C.planes 4 × Parameter ↦ C.tube.map z.1)
      (C.tube.region ×ˢ (univ : Set Parameter)) :=
    C.tube.continuousOn_map.comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
  have hClock : Continuous
      (fun z : StripW1p δ C.planes 4 × Parameter ↦ (p₀.1, z.2.1)) :=
    continuous_const.prodMk continuous_snd.fst
  have hMap := (continuous_sectionGaugePhysicalMap_joint W forward).comp_continuousOn
    (hClock.continuousOn.prodMk hBase)
  simpa only [relativeMovingTube_map] using continuous_snd.continuousOn.prodMk hMap

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
