module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutFrame
public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces

/-!
# The actual far collars identify the original ordinary component frames

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The original preglue certificate supplies every physical-point equality
used below. The negative ordinary component is read at z + (R,0), and the
positive component at z - (R,0), on precisely the production far regions.
The retained preglue section and original CompletedPhysicalSection stay
unchanged. The continuation component is never shifted.

These are frame, trace and physical-source-germ results. They do not
assert completed first-jet conjugacy, a weighted translation isometry,
or smallness of the full coefficient defect on the splice window.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E F X : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance ordinaryCollarJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : StripData σ} {stage : Finset E} {δ : ℝ}
  {middle outer : mixedStageChord G P stage}
  {coordinates : ChordFlowCoordinates P G.vertexConstraint (edgeStage stage) middle.val X}
  {K : ContinuationData σ}
  {lower upper : ChordInterval → Set Pt}
  {lowerBrane upperBrane : ChordInterval → BraneData Iₛ Pt}

private theorem ordinaryCollar_boundary_closed (s : ℝ) (side : Bool) :
    (s, if side then (1 : ℝ) else 0) ∈ closedStrip := by
  cases side <;> norm_num [closedStrip]

section Negative

variable {input : C(ChordInterval, Pt)}
  {w : ContinuationStrip K lower upper input middle.val} {u : Strip P middle outer}
  (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
  (C : CompletedPhysicalSection G φ axes u δ)

/-- The original negative beyond field supplies both actual frame
identities at the unchanged ordinary section, with shift exactly +R. -/
theorem negative_beyond_ordinary_readout_eq_frames
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ closedStrip)
    (hBeyond : z.1 ≤ -(R / 2) - 1) :
    ordinaryToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) R z =
        ((T.frames R hR).tube.frame 0 z : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
          (C.tube.frame 0 (z + (R, 0)) : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
      preglueToOrdinaryReadout G φ axes u T.coefficients C (T.frames R hR) R z =
        (C.tube.frame 0 (z + (R, 0)) : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
          ((T.frames R hR).tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
  have hPoint := ((T.preglue_at.at_length R hR).beyond z hz hBeyond).symm
  exact ⟨ordinaryToPreglueReadout_eq_frames G φ axes u T.coefficients C
      (T.frames R hR) R hz hPoint,
    preglueToOrdinaryReadout_eq_frames G φ axes u T.coefficients C
      (T.frames R hR) R hz hPoint⟩

/-- The finite fields are mutual inverses throughout the literal
negative ordinary collar, including both closed-strip traces. -/
theorem negative_beyond_ordinary_readout_inverse
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ closedStrip)
    (hBeyond : z.1 ≤ -(R / 2) - 1) (v : Fibre) :
    preglueToOrdinaryReadout G φ axes u T.coefficients C (T.frames R hR) R z
        (ordinaryToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) R z v) = v ∧
      ordinaryToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) R z
        (preglueToOrdinaryReadout G φ axes u T.coefficients C (T.frames R hR) R z v) = v :=
  preglue_ordinary_readout_inverse G φ axes u T.coefficients C (T.frames R hR) R hz
    ((T.preglue_at.at_length R hR).beyond z hz hBeyond).symm v

/-- On the strict negative far region, the original physical source
germs agree after the literal +R translation of the ordinary component. -/
theorem negative_beyond_framedCentre_eventuallyEq_ordinary
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ openStrip)
    (hBeyond : z.1 < -(R / 2) - 1) :
    stripMap ((T.frames R hR).tube.map 0) =ᶠ[𝓝 z]
      fun q ↦ stripMap (C.tube.map 0) (q + (R, 0)) := by
  have hNear : ∀ᶠ q : Point in 𝓝 z, q.1 < -(R / 2) - 1 :=
    (isOpen_lt continuous_fst continuous_const).mem_nhds hBeyond
  have hStrip : ∀ᶠ q : Point in 𝓝 z, q ∈ openStrip :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  filter_upwards [hNear, hStrip] with q hq hqStrip
  rw [(T.frames R hR).centre_map, C.map_zero]
  exact (T.preglue_at.at_length R hR).beyond q (Ioo_subset_Icc_self hqStrip) hq.le

/-- The ambient derivative of the actual preglue agrees with that of the
same original ordinary centre at its translated source point. -/
theorem negative_beyond_ambient_derivative_eq_ordinary
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ openStrip)
    (hBeyond : z.1 < -(R / 2) - 1) :
    fderiv ℝ (incl ∘ stripMap ((T.frames R hR).tube.map 0)) z =
      fderiv ℝ (incl ∘ stripMap (C.tube.map 0)) (z + (R, 0)) := by
  have hEq : (incl ∘ stripMap ((T.frames R hR).tube.map 0)) =ᶠ[𝓝 z]
      fun q ↦ incl (stripMap (C.tube.map 0) (q + (R, 0))) :=
    (negative_beyond_framedCentre_eventuallyEq_ordinary G φ axes T C R hR hz hBeyond).mono
      (fun q hq ↦ congrArg incl hq)
  rw [hEq.fderiv_eq]
  exact fderiv_comp_add_right (R, 0)

/-- The global preglue is not a solution; its residual vanishes here
because this is strictly outside its original splice window. -/
theorem negative_beyond_framedCentre_residual_zero
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ openStrip)
    (hBeyond : z.1 < -(R / 2) - 1) :
    continuationNativeResidual K ((T.frames R hR).tube.map 0) z = 0 := by
  rw [(T.frames R hR).centre_map]
  apply (T.preglue_at.at_length R hR).off_splice z hz
  rw [abs_of_neg (by linarith)]
  linarith

end Negative

section Positive

variable {output : C(ChordInterval, Pt)}
  {w : ContinuationStrip K lower upper middle.val output} {u : Strip P outer middle}
  (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
  (C : CompletedPhysicalSection G φ axes u δ)

/-- The original positive beyond field supplies both actual frame
identities at the unchanged ordinary section, with shift exactly -R. -/
theorem positive_beyond_ordinary_readout_eq_frames
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ closedStrip)
    (hBeyond : R / 2 + 1 ≤ z.1) :
    ordinaryToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) (-R) z =
        ((T.frames R hR).tube.frame 0 z : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
          (C.tube.frame 0 (z - (R, 0)) : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
      preglueToOrdinaryReadout G φ axes u T.coefficients C (T.frames R hR) (-R) z =
        (C.tube.frame 0 (z - (R, 0)) : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
          ((T.frames R hR).tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
  have hPoint : stripMap u.map (z + (-R, 0)) =
      stripMap (positiveBreakingPreglue coordinates w u R) z := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      ((T.preglue_at.at_length R hR).beyond z hz hBeyond).symm
  constructor
  · simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      ordinaryToPreglueReadout_eq_frames G φ axes u T.coefficients C (T.frames R hR) (-R) hz hPoint
  · simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      preglueToOrdinaryReadout_eq_frames G φ axes u T.coefficients C (T.frames R hR) (-R) hz hPoint

/-- Both finite fields are mutual inverses on the literal positive
ordinary collar; this is not claimed on the splice window. -/
theorem positive_beyond_ordinary_readout_inverse
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ closedStrip)
    (hBeyond : R / 2 + 1 ≤ z.1) (v : Fibre) :
    preglueToOrdinaryReadout G φ axes u T.coefficients C (T.frames R hR) (-R) z
        (ordinaryToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) (-R) z v) = v ∧
      ordinaryToPreglueReadout G φ axes u T.coefficients C (T.frames R hR) (-R) z
        (preglueToOrdinaryReadout G φ axes u T.coefficients C (T.frames R hR) (-R) z v) = v := by
  apply preglue_ordinary_readout_inverse G φ axes u T.coefficients C (T.frames R hR) (-R) hz _ v
  simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
    ((T.preglue_at.at_length R hR).beyond z hz hBeyond).symm

/-- Strict positive far membership gives equality of actual source germs
with the original ordinary centre translated by -R. -/
theorem positive_beyond_framedCentre_eventuallyEq_ordinary
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ openStrip)
    (hBeyond : R / 2 + 1 < z.1) :
    stripMap ((T.frames R hR).tube.map 0) =ᶠ[𝓝 z]
      fun q ↦ stripMap (C.tube.map 0) (q - (R, 0)) := by
  have hNear : ∀ᶠ q : Point in 𝓝 z, R / 2 + 1 < q.1 :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hBeyond
  have hStrip : ∀ᶠ q : Point in 𝓝 z, q ∈ openStrip :=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hz
  filter_upwards [hNear, hStrip] with q hq hqStrip
  rw [(T.frames R hR).centre_map, C.map_zero]
  exact (T.preglue_at.at_length R hR).beyond q (Ioo_subset_Icc_self hqStrip) hq.le

/-- The ambient source derivative has exactly the translated ordinary
value on the strict positive collar. -/
theorem positive_beyond_ambient_derivative_eq_ordinary
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ openStrip)
    (hBeyond : R / 2 + 1 < z.1) :
    fderiv ℝ (incl ∘ stripMap ((T.frames R hR).tube.map 0)) z =
      fderiv ℝ (incl ∘ stripMap (C.tube.map 0)) (z - (R, 0)) := by
  have hEq : (incl ∘ stripMap ((T.frames R hR).tube.map 0)) =ᶠ[𝓝 z]
      fun q ↦ incl (stripMap (C.tube.map 0) (q - (R, 0))) :=
    (positive_beyond_framedCentre_eventuallyEq_ordinary G φ axes T C R hR hz hBeyond).mono
      (fun q hq ↦ congrArg incl hq)
  rw [hEq.fderiv_eq]
  simpa only [sub_eq_add_neg] using
    (fderiv_comp_add_right (𝕜 := ℝ) (f := incl ∘ stripMap (C.tube.map 0))
      (x := z) (-(R, 0)))

/-- The original off-splice field gives residual zero only on this
strict positive far collar. -/
theorem positive_beyond_framedCentre_residual_zero
    (R : ℝ) (hR : T.start ≤ R) {z : Point} (hz : z ∈ openStrip)
    (hBeyond : R / 2 + 1 < z.1) :
    continuationNativeResidual K ((T.frames R hR).tube.map 0) z = 0 := by
  rw [(T.frames R hR).centre_map]
  apply (T.preglue_at.at_length R hR).off_splice z hz
  rw [abs_of_pos (by linarith)]
  linarith

end Positive

section LiteralStageTraces

variable
  {input output : C(ChordInterval, Pt)}
  {wn : ContinuationStrip K lower upper input middle.val}
  {wp : ContinuationStrip K lower upper middle.val output}
  {un : Strip P middle outer} {up : Strip P outer middle}

/-- Both actual negative ordinary collar maps preserve the literal stage
trace planes, at the original ordinary source position s + R. -/
theorem negative_beyond_ordinary_readout_stage_planes
    (T : NegativeBreakingFrames incl F
      (fun _ ↦ mixedStageBoundaryBrane G φ stage false)
      (fun _ ↦ mixedStageBoundaryBrane G φ stage true) δ coordinates wn un)
    (C : CompletedPhysicalSection G φ axes un δ)
    (R : ℝ) (hR : T.start ≤ R) (s : ℝ) (hBeyond : s ≤ -(R / 2) - 1)
    (side : Bool) (v : Fibre) :
    (ordinaryToPreglueReadout G φ axes un T.coefficients C (T.frames R hR) R
        (s, if side then 1 else 0) v ∈ (T.frames R hR).planes side s ↔
      v ∈ C.planes side (s + R)) ∧
    (preglueToOrdinaryReadout G φ axes un T.coefficients C (T.frames R hR) R
        (s, if side then 1 else 0) v ∈ C.planes side (s + R) ↔
      v ∈ (T.frames R hR).planes side s) := by
  have hPoint : stripMap un.map (s + R, if side then 1 else 0) =
      stripMap (negativeBreakingPreglue coordinates wn un R) (s, if side then 1 else 0) := by
    simpa only [Prod.mk_add_mk, add_zero] using
      ((T.preglue_at.at_length R hR).beyond _ (ordinaryCollar_boundary_closed s side) hBeyond).symm
  exact ⟨ordinaryToPreglueReadout_mem_stage_plane G φ axes un T.coefficients C
      (T.frames R hR) R s side hPoint v,
    preglueToOrdinaryReadout_mem_stage_plane G φ axes un T.coefficients C
      (T.frames R hR) R s side hPoint v⟩

/-- Both actual positive ordinary collar maps preserve the original
stage trace planes at the source position s - R. -/
theorem positive_beyond_ordinary_readout_stage_planes
    (T : PositiveBreakingFrames incl F
      (fun _ ↦ mixedStageBoundaryBrane G φ stage false)
      (fun _ ↦ mixedStageBoundaryBrane G φ stage true) δ coordinates wp up)
    (C : CompletedPhysicalSection G φ axes up δ)
    (R : ℝ) (hR : T.start ≤ R) (s : ℝ) (hBeyond : R / 2 + 1 ≤ s)
    (side : Bool) (v : Fibre) :
    (ordinaryToPreglueReadout G φ axes up T.coefficients C (T.frames R hR) (-R)
        (s, if side then 1 else 0) v ∈ (T.frames R hR).planes side s ↔
      v ∈ C.planes side (s - R)) ∧
    (preglueToOrdinaryReadout G φ axes up T.coefficients C (T.frames R hR) (-R)
        (s, if side then 1 else 0) v ∈ C.planes side (s - R) ↔
      v ∈ (T.frames R hR).planes side s) := by
  have hPoint : stripMap up.map (s + -R, if side then 1 else 0) =
      stripMap (positiveBreakingPreglue coordinates wp up R) (s, if side then 1 else 0) := by
    simpa only [sub_eq_add_neg, Prod.neg_mk, Prod.mk_add_mk, neg_zero, add_zero] using
      ((T.preglue_at.at_length R hR).beyond _ (ordinaryCollar_boundary_closed s side) hBeyond).symm
  constructor
  · simpa only [sub_eq_add_neg] using
      ordinaryToPreglueReadout_mem_stage_plane G φ axes up T.coefficients C
        (T.frames R hR) (-R) s side hPoint v
  · simpa only [sub_eq_add_neg] using
      preglueToOrdinaryReadout_mem_stage_plane G φ axes up T.coefficients C
        (T.frames R hR) (-R) s side hPoint v

end LiteralStageTraces

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
