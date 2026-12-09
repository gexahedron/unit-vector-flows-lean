module

public import JainFirst.Pairwise.NativeSelectedStageZeroRecovery
public import JainFirst.NativePairedCompletedZeroEnergyReadout
public import JainFirst.Floer.V4.PairExistence.SphereProductStripLongitudinalL2
public import JainFirst.Floer.V4.PairExistence.SphereProductStripFiniteEnergy
import all JainFirst.Pairwise.NativeSelectedStageZeroGeometry
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Original physical energy of every retained proper-stage zero

The manuscript's ordinary mixed-strip local Sobolev realization (§3) is
attached to the literal retained selectedSection. Positive original weight
makes the displacement and its longitudinal derivative square integrable.
The globally smooth finite ambient readout is subtracted at the original
finite-energy centre, so a bounded background derivative multiplies the
displacement instead of adding a nonintegrable constant on the infinite
strip. The actual Hamiltonian equation then gives integrability of the
original geometric stripDensity.

Every zero in the full original region is covered. No smaller tube, weight,
energy premise or independently selected physical representative is used.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.SelectedStageZero

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.NativePairedCompletedZero
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => Dt → UnitSphere
local notation "Iₛ" => sphereProductModel Dt
local notation "Fibre" => Dt → EuclideanSpace ℝ (Fin 2)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => ℝ × ℝ
local notation "σ" => sphereProductForm Dt
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem energy_feature_velocity_bound
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (w : Point) (hw : w ∈ Floer.openStrip) :
    ‖fderiv ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame) w (1, 0)‖ ≤
      ‖C.background‖ := by
  have h := congrArg (fun a : Jets ↦ a.2.1) (C.background_eq w (Ioo_subset_Icc_self hw))
  change (C.background w).2.1 =
    fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame)
      Floer.closedStrip w (1, 0) at h
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hw)] at h
  rw [← h]
  exact (norm_fst_le (C.background w).2).trans
    ((norm_snd_le (C.background w)).trans (C.background.norm_coe_le_norm w))

private theorem energy_coordinate_smooth
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (hz : C.chart.sectionMap b = 0) :
    ContDiffOn ℝ ∞ (C.tube.fullBoundedValue b : Point → Fibre) Floer.closedStrip := by
  have hq := (completedPhysicalSection_zero_recovery G φ u C hH b hb hz).1
  intro w hw
  exact coordinate_smooth_of_physical (ambientGeometry axes A hH) C.tube b
    (physicalReadout G φ axes u C.frame C.tube C.compactTube_eq hH b hb) hw (hq w hw)

private theorem energy_centre_readback
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    EqOn (sphereProductInclusion Dt ∘ stripMap u.map)
      (fun w ↦ mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame w, 0))
      Floer.closedStrip := by
  intro w hw
  have h := (physicalReadout G φ axes u C.frame C.tube C.compactTube_eq hH
    0 C.tube.zero_mem_region).readback hw
  change sphereProductInclusion Dt (stripMap (C.tube.map 0) w) =
    mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)
      (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame w,
        C.tube.fullBoundedValue 0 w) at h
  simpa only [C.map_zero, map_zero, FunLike.coe_zero, Pi.zero_apply, Function.comp_apply] using h

private theorem energy_ambient_longitudinal_memLp
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 < δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (hz : C.chart.sectionMap b = 0) :
    MemLp (fun w ↦ fderiv ℝ (sphereProductInclusion Dt ∘ stripMap (C.chart.map b)) w (1, 0))
      2 ν := by
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  let Λ := mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)
  let ξ : Point → Fibre := C.tube.fullBoundedValue b
  let K := range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame)
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hξ := energy_coordinate_smooth G φ u C hH b hb hz
  have hχ := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  have hK : IsCompact K :=
    isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame).continuous
  have hχK : MapsTo χ Floer.openStrip K := fun w _ ↦
    ⟨(stripParameter w.1, chordParameter w.2), rfl⟩
  have hL2 := completed_value_and_velocity_memLp_two C.tube hδ b hξ
  have hcentre := sphereProduct_strip_longitudinal_memLp_two Dt A u
  have hcentreL2 : MemLp (fun w ↦ fderiv ℝ (fun z ↦ Λ (χ z, (0 : Fibre))) w (1, 0)) 2 ν := by
    apply MemLp.ae_eq ?_ hcentre
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    have he : (sphereProductInclusion Dt ∘ stripMap u.map) =ᶠ[𝓝 w]
        (fun z ↦ Λ (χ z, (0 : Fibre))) := by
      filter_upwards [stripClosed_mem_nhds hw] with z hz
      exact energy_centre_readback G φ u C hH hz
    exact DFunLike.congr_fun he.fderiv_eq (1, 0)
  have hreadL2 := memLp_reference_subtracted_velocity_two Λ
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)) χ ξ ho
    ((hχ.of_le (by simp)).mono (fun _ hw ↦ Ioo_subset_Icc_self hw))
    ((hξ.of_le (by simp)).mono (fun _ hw ↦ Ioo_subset_Icc_self hw))
    hK hχK (norm_nonneg (C.tube.fullBoundedValue b)) (norm_nonneg C.background)
    (fun w _ ↦ (C.tube.fullBoundedValue b).norm_coe_le_norm w)
    (energy_feature_velocity_bound G φ u C) hcentreL2 hL2.1 hL2.2
  apply MemLp.ae_eq ?_ hreadL2
  filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
  have he : (sphereProductInclusion Dt ∘ stripMap (C.chart.map b)) =ᶠ[𝓝 w]
      (fun z ↦ Λ (χ z, ξ z)) := by
    filter_upwards [stripClosed_mem_nhds hw] with z hz
    exact (physicalReadout G φ axes u C.frame C.tube C.compactTube_eq hH b hb).readback hz
  exact (DFunLike.congr_fun he.fderiv_eq (1, 0)).symm

/-- The actual original Hamiltonian-corrected energy density is integrable
for every zero in the entire original retained region. -/
theorem completedPhysicalSection_zero_finiteEnergy
    {axes : Dt → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 < δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (hz : C.chart.sectionMap b = 0) :
    IntegrableOn (stripDensity A (C.chart.map b)) Floer.openStrip := by
  have hrec := completedPhysicalSection_zero_recovery G φ u C hH b hb hz
  exact sphereProduct_stripFiniteEnergy_of_longitudinal_memLp Dt A (C.chart.map b)
    hrec.1 hrec.2.1 (energy_ambient_longitudinal_memLp G φ u C hδ hH b hb hz)

/-- Actual physical finite energy for every zero of the SAME retained
selectedSection, with its original family, weight, frame, tube and map. -/
theorem selectedSection_zero_finiteEnergy
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (family : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ family δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (family.data stage) stage} (u : Strip (family.data stage) i o)
    (b : StripW1p δ (selectedSection G φ family hw hs u).planes 4)
    (hb : b ∈ (selectedSection G φ family hw hs u).chart.region)
    (hz : (selectedSection G φ family hw hs u).chart.sectionMap b = 0) :
    IntegrableOn (stripDensity (family.data stage)
      ((selectedSection G φ family hw hs u).chart.map b)) Floer.openStrip := by
  have hHeight : HeightStage G stage := by
    refine ⟨hs, ?_⟩
    rintro ⟨rfl, hd⟩
    exact (@IsEmpty.false _ (hw.2.2 hd) i).elim
  exact completedPhysicalSection_zero_finiteEnergy G φ u (selectedSection G φ family hw hs u)
    hw.1 (family.height stage hHeight) b hb hz

end JainFirst.Pairwise.SelectedStageZero
