module

public import JainFirst.Pairwise.NativeRestoredTrineEnergyBasics
public import JainFirst.Pairwise.TrineHeightGluingComponents
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Basic.Real.Basic
import all JainFirst.Floer.StripLongitudinalShift
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Original shifted exterior energy for restored trine gluing

For the ordinary gluing energy argument in §3 of the pairwise manuscript,
the true exterior ambient formula is subtracted at the original finite-energy
component, with its original transport and arbitrary longitudinal shift.
The original bounded feature jet controls the background velocity. Only the
actual coordinate value and its true longitudinal derivative enter L²;
no positive constant is integrated on the infinite strip. No tube radius or
neck restriction is imposed by this unrestricted finite ambient formula.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredEnergy

open Floer Floer.V4 NativeInterface.V2 Pairwise.TrineAmbient
  JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

local notation "Point" => ℝ × ℝ
local notation "Fibre" => TrineArcFibre
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ} (C : TrineSpatialGluingComponent u T δ)

private theorem exterior_closed_mem_nhds {z : Point} (hz : z ∈ Floer.openStrip) :
    Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ hw ↦ Ioo_subset_Icc_self hw)

private theorem exterior_shift_open (a : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) :
    z + (a, 0) ∈ Floer.openStrip := by
  change z.2 ∈ Ioo (0 : ℝ) 1 at hz
  change (z + (a, 0)).2 ∈ Ioo (0 : ℝ) 1
  simpa only [Prod.snd_add, add_zero] using hz

private theorem exterior_feature_velocity_bound (z : Point) (hz : z ∈ Floer.openStrip) :
    ‖fderiv ℝ (trineSpatialResidualFeatureMap u.map T) z ds‖ ≤ ‖C.background‖ := by
  have h := congrArg (fun a : Jets ↦ a.2.1) (C.background_jet z (Ioo_subset_Icc_self hz))
  change (C.background z).2.1 =
    fderivWithin ℝ (trineSpatialResidualFeatureMap u.map T) Floer.closedStrip z ds at h
  rw [fderivWithin_of_mem_nhds (exterior_closed_mem_nhds hz)] at h
  rw [← h]
  exact (norm_fst_le (C.background z).2).trans
    ((norm_snd_le (C.background z)).trans (C.background.norm_coe_le_norm z))

private theorem exterior_shifted_feature_deriv (a : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) :
    fderiv ℝ (fun w : Point ↦ trineSpatialResidualFeatureMap u.map T (w + (a, 0))) z =
      fderiv ℝ (trineSpatialResidualFeatureMap u.map T) (z + (a, 0)) := by
  have hd := ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).differentiableOn
    (by simp)).differentiableAt (exterior_closed_mem_nhds (exterior_shift_open a hz))
  have he := (hd.hasFDerivAt.comp z ((hasFDerivAt_id z).add_const (a, 0))).fderiv
  exact he.trans (ContinuousLinearMap.comp_id _)

private theorem exterior_centre_eq_native (z : Point) :
    trineSpatialResidualAmbient u.map
      (trineSpatialResidualFeatureMap u.map T z, (0 : Fibre)) =
      trineSpatialInclusion (Floer.stripMap u.map z) := by
  have h := trineSpatialResidualAmbient_eq_compactTube u.map T
    (stripParameter z.1, chordParameter z.2) (0 : Fibre)
  exact h.trans (congrArg trineSpatialInclusion
    (trineSpatialCompactTube_zero u.map T (stripParameter z.1, chordParameter z.2)))

private theorem exterior_centre_eq_shift (a : ℝ) :
    (fun z : Point ↦ trineSpatialResidualAmbient u.map
      (trineSpatialResidualFeatureMap u.map T (z + (a, 0)), (0 : Fibre))) =
      trineSpatialInclusion ∘ Floer.stripMap (u.longitudinalShift a).map := by
  funext z
  rw [Function.comp_apply, Strip.longitudinalShift_map, stripMap_compactStripShift]
  have he : z + (a, 0) = (z.1 + a, z.2) := Prod.ext rfl (add_zero z.2)
  exact (exterior_centre_eq_native u T (z + (a, 0))).trans
    (congrArg (trineSpatialInclusion ∘ Floer.stripMap u.map) he)

private theorem exterior_shifted_features_smooth (a : ℝ) :
    ContDiffOn ℝ ∞
      (fun z : Point ↦ trineSpatialResidualFeatureMap u.map T (z + (a, 0))) Floer.openStrip :=
  (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).comp
    (contDiff_id.add contDiff_const).contDiffOn
    (fun _z hz ↦ Ioo_subset_Icc_self (exterior_shift_open a hz))

private theorem exterior_feature_range_compact :
    IsCompact (range (trineSpatialFeatures u.map T)) :=
  isCompact_range (trineSpatialFeatures u.map T).continuous

private theorem exterior_shifted_features_mapsTo (a : ℝ) :
    MapsTo (fun z : Point ↦ trineSpatialResidualFeatureMap u.map T (z + (a, 0)))
      Floer.openStrip (range (trineSpatialFeatures u.map T)) :=
  fun z _ ↦ trineSpatialResidualFeatureMap_range_subset u T (mem_range_self (z + (a, 0)))

private theorem exterior_shifted_feature_velocity_bound (a : ℝ)
    (z : Point) (hz : z ∈ Floer.openStrip) :
    ‖fderiv ℝ (fun w : Point ↦ trineSpatialResidualFeatureMap u.map T (w + (a, 0))) z ds‖ ≤
      ‖C.background‖ := by
  calc
    _ = ‖fderiv ℝ (trineSpatialResidualFeatureMap u.map T) (z + (a, 0)) ds‖ :=
      congrArg (fun d : Point →L[ℝ] Features ↦ ‖d ds‖)
        (exterior_shifted_feature_deriv u T a hz)
    _ ≤ ‖C.background‖ := exterior_feature_velocity_bound u T C _ (exterior_shift_open a hz)

private theorem exterior_shifted_centre_longitudinal_memLp (a : ℝ) :
    MemLp (fun z ↦ fderiv ℝ (fun w : Point ↦ trineSpatialResidualAmbient u.map
      (trineSpatialResidualFeatureMap u.map T (w + (a, 0)), (0 : Fibre))) z ds) 2 ν := by
  rw [exterior_centre_eq_shift u T a]
  exact trine_native_longitudinal_memLp_two D (u.longitudinalShift a)

include C in
/-- The actual unrestricted shifted component formula has square-integrable
longitudinal velocity for every bounded smooth L² displacement. Its reference
is the SAME original native strip shifted by `a`, with its existing energy. -/
theorem component_shifted_ambient_longitudinal_memLp_two
    (a : ℝ) (η : Point → Fibre)
    (hη : ContDiffOn ℝ ∞ η Floer.openStrip) {r : ℝ} (hr : 0 ≤ r)
    (hηbound : ∀ z ∈ Floer.openStrip, ‖η z‖ ≤ r)
    (hηL2 : MemLp η 2 ν)
    (hηsL2 : MemLp (fun z ↦ fderiv ℝ η z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ (fun w ↦ trineSpatialResidualAmbient u.map
      (trineSpatialResidualFeatureMap u.map T (w + (a, 0)), η w)) z ds) 2 ν := by
  exact memLp_reference_subtracted_velocity_two
    (trineSpatialResidualAmbient u.map) (contDiff_trineSpatialResidualAmbient u.map)
    (fun z : Point ↦ trineSpatialResidualFeatureMap u.map T (z + (a, 0))) η
    (isOpen_Ioo.preimage continuous_snd)
    ((exterior_shifted_features_smooth u T a).of_le (by simp)) (hη.of_le (by simp))
    (exterior_feature_range_compact u T) (exterior_shifted_features_mapsTo u T a) hr
    (norm_nonneg C.background) hηbound (exterior_shifted_feature_velocity_bound u T C a)
    (exterior_shifted_centre_longitudinal_memLp u T a) hηL2 hηsL2

end JainFirst.Pairwise.NativeRestoredEnergy
