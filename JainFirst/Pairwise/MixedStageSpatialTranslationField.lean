module

public import JainFirst.Pairwise.MixedStageSpatialCoefficientIdentification
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The genuine longitudinal field in the spatial tube

The ambient derivative is taken within the closed strip. The actual Gram
reader converts the physical sphere-product tangent to the spatial fibre.
On the open strip this is the ordinary native translation field.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)
  (T : StripProductTransport (chordFlowStraightenedMap
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "ι" => sphereProductInclusion D
local notation "χ" => mixedStageSpatialFeatureMap G axes u T
local notation "phys" => (stripMap u.map)
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) ι

/-- Longitudinal translation of the actual map, with the true closed-strip
derivative in the exact ambient reader. -/
@[expose] def mixedStageSpatialTranslationField (z : Point) : Fibre :=
  mixedStageSpatialRead G φ axes u (χ z, 0)
    (fderivWithin ℝ (ι ∘ phys) closedStrip z (1, 0))

/-- The primary feature at the chart centre is in the actual open domain. -/
theorem mixedStageSpatialCentre_mem_coefficientDomain (z : Point) :
    (χ z, (0 : Fibre)) ∈ mixedStageSpatialCoefficientDomain G φ axes u := by
  obtain ⟨U, r, _, hr, hRange, hProduct⟩ := exists_mixedStageSpatialCoefficientDomain G φ axes u T
  exact hProduct ⟨hRange (mem_range_self (Q z)), mem_ball_self hr⟩

/-- The longitudinal ambient derivative has all within-strip derivatives. -/
theorem contDiffOn_mixedStageSpatialTranslationField :
    ContDiffOn ℝ ∞ (mixedStageSpatialTranslationField G φ axes u T) closedStrip := by
  have hAmbient : ContDiffOn ℝ ∞ (ι ∘ phys) closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  have hVel : ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ (ι ∘ phys) closedStrip z (1, 0)) closedStrip :=
    (hAmbient.fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply
      (contDiffOn_const (c := ((1, 0) : Point)))
  have hRead := (contDiffOn_mixedStageSpatialRead G φ axes u).comp
    ((contDiffOn_mixedStageSpatialFeatureMap G axes u T).prodMk (contDiffOn_const (c := (0 : Fibre))))
      (fun z _ ↦ mixedStageSpatialCentre_mem_coefficientDomain G φ axes u T z)
  exact hRead.clm_apply hVel

variable [Fintype V] [DecidableEq E]

variable {δ : ℝ}
  (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere))
    δ (mixedStageSpatialPlanes G φ axes u T))
  (hTube : S.compactTube = mixedStageSpatialCompactTube G φ axes u T)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include hTube in
/-- The exact centre of the finite-feature tube is the actual strip. -/
theorem mixedStageSpatialTube_centre (z : Point) : S.tube (z, 0) = phys z := by
  calc
    _ = S.compactTube (Q z, 0) := (S.compactTube_pullback z 0).symm
    _ = mixedStageSpatialCompactTube G φ axes u T (Q z, 0) := congrArg (fun f ↦ f (Q z, 0)) hTube
    _ = _ := mixedStageSpatialCompactTube_zero G φ axes u T (Q z)

private theorem spatialTube_frame_zero {z : Point} (hz : z ∈ closedStrip) :
    (S.frame 0 z : Fibre ≃L[ℝ] Fibre) = S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  have h := S.frame_eq_tubeFrame (S.core_subset_region S.zero_mem_core) hz
  let E₀ (a : Fibre) : Fibre ≃L[ℝ] Fibre :=
    if ha : a ∈ ball 0 S.radius then S.tube_frame z a ha else ContinuousLinearEquiv.refl ℝ Fibre
  have he (a : Fibre) (ha : a ∈ ball 0 S.radius) : E₀ a = S.tube_frame z a ha := by
    simp only [E₀, dite_eq_left ha]
  have hzero : S.value 0 (⟨z, hz⟩ : ClosedStripDomain) = 0 := by simp
  rw [h, ← he _ (S.value_ball (S.core_subset_region S.zero_mem_core) ⟨z, hz⟩), hzero,
    he 0 (mem_ball_self S.radius_pos)]

include hTube in
/-- At either edge the genuine longitudinal derivative is the derivative
within the original closed strip, in the original centre frame. -/
theorem mixedStageSpatialTranslationField_eq_mfderivWithin {z : Point} (hz : z ∈ closedStrip) :
    mixedStageSpatialTranslationField G φ axes u T z =
      (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderivWithin 𝓘(ℝ, Point) Iₛ phys closedStrip z (1, 0)) := by
  let W : Fibre := mfderivWithin 𝓘(ℝ, Point) Iₛ phys closedStrip z (1, 0)
  have hI := (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp) (x := phys z)
  have hX := u.smooth.mdifferentiableOn (by simp) z hz
  have hC := hI.hasMFDerivAt.comp_hasMFDerivWithinAt (x := z) hX.hasMFDerivWithinAt
  have hd : fderivWithin ℝ (ι ∘ phys) closedStrip z =
      (dι (phys z)).comp (mfderivWithin 𝓘(ℝ, Point) Iₛ phys closedStrip z) :=
    hC.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip z hz)
  have hD : fderivWithin ℝ (ι ∘ phys) closedStrip z (1, 0) = dι (phys z) W :=
    congrArg (fun A : Point →L[ℝ] Ambient ↦ A (1, 0)) hd
  have hzero := mixedStageSpatialTube_centre G φ axes u T S hTube z
  have he : dι (phys z) W = dι (S.tube (z, 0)) W :=
    (congrArg (fun p : P ↦ dι p W) hzero).symm
  change mixedStageSpatialRead G φ axes u (χ z, 0) (fderivWithin ℝ (ι ∘ phys) closedStrip z (1, 0)) = _
  rw [hD, he, spatialTube_frame_zero G φ axes u T S hz]
  exact mixedStageSpatialRead_eq_tube G φ axes u T S hTube z 0 (mem_ball_self S.radius_pos)
    (mixedStageSpatialCentre_mem_coefficientDomain G φ axes u T z) W

include hTube in
/-- On the open strip the same representative is the ordinary translation
jet measured by the actual full-state centre frame. -/
theorem mixedStageSpatialTranslationField_eq_mfderiv {z : Point} (hz : z ∈ openStrip) :
    mixedStageSpatialTranslationField G φ axes u T z =
      (S.frame 0 z : Fibre ≃L[ℝ] Fibre) (mfderiv 𝓘(ℝ, Point) Iₛ phys z (1, 0)) := by
  rw [mixedStageSpatialTranslationField_eq_mfderivWithin G φ axes u T S hTube (Ioo_subset_Icc_self hz),
    mfderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]

end JainFirst.Pairwise
