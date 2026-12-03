module

public import JainFirst.Pairwise.TrineSpatialResidualIdentification
public import JainFirst.StripCompactnessHamiltonianEnergy
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The actual trine longitudinal field and its normalized compact test

The ambient derivative is taken within the closed strip. The actual Gram
reader converts the physical sphere-product tangent to the spatial fibre.
On the open strip this is the ordinary native translation field.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 120000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)
local notation "ι" => trineSpatialInclusion

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))

local notation "χ" => trineSpatialResidualFeatureMap u.map T
local notation "phys" => (stripMap u.map)
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) ι

/-- Longitudinal translation of the actual map, with the true closed-strip
derivative in the exact ambient reader. -/
@[expose] def trineSpatialNativeTranslationField (z : Point) : Fibre :=
  trineSpatialResidualRead u.map (χ z, 0)
    (fderivWithin ℝ (ι ∘ phys) closedStrip z (1, 0))

/-- The primary feature at the chart centre is in the actual open domain. -/
theorem trineSpatialCentre_mem_residualDomain (z : Point) :
    (χ z, (0 : Fibre)) ∈ trineSpatialResidualDomain u.map := by
  obtain ⟨U, r, _, hr, hRange, hProduct⟩ := exists_trineSpatialResidualDomain u.map T
  exact hProduct ⟨hRange (mem_range_self (Q z)), mem_ball_self hr⟩

/-- The longitudinal ambient derivative has all within-strip derivatives. -/
theorem contDiffOn_trineSpatialNativeTranslationField :
    ContDiffOn ℝ ∞ (trineSpatialNativeTranslationField u T) closedStrip := by
  have hAmbient : ContDiffOn ℝ ∞ (ι ∘ phys) closedStrip :=
    (contMDiff_trineSpatialInclusion.comp_contMDiffOn u.smooth).contDiffOn
  have hVel : ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ (ι ∘ phys) closedStrip z (1, 0)) closedStrip :=
    (hAmbient.fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply
      (contDiffOn_const (c := ((1, 0) : Point)))
  have hRead := (contDiffOn_trineSpatialResidualRead u.map).comp
    ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).prodMk (contDiffOn_const (c := (0 : Fibre))))
      (fun z _ ↦ trineSpatialCentre_mem_residualDomain u T z)
  exact hRead.clm_apply hVel

variable {δ : ℝ}
  (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include hTube in
/-- The exact centre of the finite-feature tube is the actual strip. -/
theorem trineSpatialTube_centre (z : Point) : S.tube (z, 0) = phys z := by
  calc
    _ = S.compactTube (Q z, 0) := (S.compactTube_pullback z 0).symm
    _ = trineSpatialCompactTube u.map T (Q z, 0) := congrArg (fun f ↦ f (Q z, 0)) hTube
    _ = _ := trineSpatialCompactTube_zero u.map T (Q z)

theorem trineSpatialTube_frame_zero {z : Point} (hz : z ∈ closedStrip) :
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
theorem trineSpatialNativeTranslationField_eq_mfderivWithin {z : Point} (hz : z ∈ closedStrip) :
    trineSpatialNativeTranslationField u T z =
      (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderivWithin 𝓘(ℝ, Point) Iₛ phys closedStrip z (1, 0)) := by
  let W : Fibre := mfderivWithin 𝓘(ℝ, Point) Iₛ phys closedStrip z (1, 0)
  have hI := contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp) (x := phys z)
  have hX := u.smooth.mdifferentiableOn (by simp) z hz
  have hC := hI.hasMFDerivAt.comp_hasMFDerivWithinAt (x := z) hX.hasMFDerivWithinAt
  have hd : fderivWithin ℝ (ι ∘ phys) closedStrip z =
      (dι (phys z)).comp (mfderivWithin 𝓘(ℝ, Point) Iₛ phys closedStrip z) :=
    hC.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_closedStrip z hz)
  have hD : fderivWithin ℝ (ι ∘ phys) closedStrip z (1, 0) = dι (phys z) W :=
    congrArg (fun A : Point →L[ℝ] Ambient ↦ A (1, 0)) hd
  have hzero := trineSpatialTube_centre u T S hTube z
  have he : dι (phys z) W = dι (S.tube (z, 0)) W :=
    (congrArg (fun p : P ↦ dι p W) hzero).symm
  change trineSpatialResidualRead u.map (χ z, 0) (fderivWithin ℝ (ι ∘ phys) closedStrip z (1, 0)) = _
  rw [hD, he, trineSpatialTube_frame_zero u T S hz]
  exact trineSpatialResidualRead_eq_tube u T S hTube z 0 (mem_ball_self S.radius_pos)
    (trineSpatialCentre_mem_residualDomain u T z) W

include hTube in
/-- On the open strip the same representative is the ordinary translation
jet measured by the actual full-state centre frame. -/
theorem trineSpatialNativeTranslationField_eq_mfderiv {z : Point} (hz : z ∈ openStrip) :
    trineSpatialNativeTranslationField u T z =
      (S.frame 0 z : Fibre ≃L[ℝ] Fibre) (mfderiv 𝓘(ℝ, Point) Iₛ phys z (1, 0)) := by
  rw [trineSpatialNativeTranslationField_eq_mfderivWithin u T S hTube (Ioo_subset_Icc_self hz),
    mfderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]

include hTube in
/-- A nonstationary actual strip has a nonzero longitudinal field at an
interior point. This uses the physical energy identity, not a supplied
weighted translation vector. -/
theorem exists_trineSpatialNativeTranslationField_ne_zero (hu : u.Nonstationary) :
    ∃ z ∈ openStrip, trineSpatialNativeTranslationField u T z ≠ 0 := by
  by_contra! hNone
  have henergy : u.energy = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    have he := hNone z hz
    rw [trineSpatialNativeTranslationField_eq_mfderiv u T S hTube hz] at he
    have hd := (S.frame 0 z).injective (he.trans (map_zero _).symm)
    rw [u.density_eq_tame_square hz, hd]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  exact (u.energy_pos_of_nonstationary_hamiltonian hu).ne' henergy

include hTube in
/-- A compact interior test normalizes the actual physical longitudinal
field of every nonstationary strip. No completion or orbit certificate is
needed to construct the test. -/
theorem exists_trineSpatialNativeTranslationTest (hu : u.Nonstationary) :
    ∃ (β : Point → ℝ) (_hβ : ContDiff ℝ ∞ β) (_hc : HasCompactSupport β)
      (ℓ : Fibre →L[ℝ] ℝ),
      tsupport β ⊆ openStrip ∧ (∀ z, 0 ≤ β z) ∧
      (∫ z, β z * ℓ (trineSpatialNativeTranslationField u T z)) = 1 := by
  obtain ⟨z, hz, hn⟩ := exists_trineSpatialNativeTranslationField_ne_zero u T S hTube hu
  have hnorm := norm_ne_zero_iff.mpr hn
  obtain ⟨ℓ, _, hℓ⟩ := exists_dual_vector ℝ (trineSpatialNativeTranslationField u T z) hnorm
  let g := fun w ↦ ℓ (trineSpatialNativeTranslationField u T w)
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hg : ContDiffOn ℝ ∞ g openStrip :=
    ℓ.contDiff.comp_contDiffOn ((contDiffOn_trineSpatialNativeTranslationField u T).mono
      (fun _ hw ↦ Ioo_subset_Icc_self hw))
  let U := openStrip ∩ {w | 0 < g w}
  have hU : IsOpen U := hg.continuousOn.isOpen_inter_preimage hopen isOpen_Ioi
  have hU0 : z ∈ U := by
    refine ⟨hz, ?_⟩
    change 0 < ℓ (trineSpatialNativeTranslationField u T z)
    rw [hℓ]
    exact norm_pos_iff.mpr hn
  obtain ⟨β, hβU, hβc, hβ, hβrange, hβz⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU.mem_nhds hU0)
  have hβnn (w : Point) : 0 ≤ β w := (hβrange (mem_range_self w)).1
  have hprod : ContDiff ℝ ∞ (fun w ↦ β w * g w) :=
    hg.contDiff_smul_of_tsupport_subset hopen hβ.contDiffOn (hβU.trans inter_subset_left)
  let m : ℝ := ∫ w, β w * g w
  have hm : 0 < m := by
    refine hprod.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hβc.of_isClosed_subset isClosed_closure tsupport_mul_subset_left) (x := z) ?_ ?_
    · intro w
      by_cases hw : w ∈ tsupport β
      · exact mul_nonneg (hβnn w) (hβU hw).2.le
      · change 0 ≤ β w * g w
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    · change β z * ℓ (trineSpatialNativeTranslationField u T z) ≠ 0
      rw [hβz, hℓ, one_mul]
      exact hnorm
  refine ⟨β, hβ, hβc, m⁻¹ • ℓ, hβU.trans inter_subset_left, hβnn, ?_⟩
  simp only [smul_apply, smul_eq_mul]
  simp_rw [mul_left_comm (β _) (m⁻¹)]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hm.ne'

end JainFirst.Pairwise.TrineAmbient
