module

public import JainFirst.Pairwise.NativeRestoredStageEquation
public import JainFirst.Pairwise.NativeRestoredTrineEnergyBasics
public import JainFirst.Floer.V4.PairExistence.SphereProductStripFiniteEnergy
import all JainFirst.Pairwise.NativeRestoredStageEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Actual finite energy of every original restored stage correction

The original preglue has the two original translated native strips as its
exteriors. Their longitudinal L² and a compact neck estimate give its
centre L². Positive original weight controls the actual correction jet.
Subtracting the centre in the finite ambient readout then gives the
corrected map's actual longitudinal L², and its original physical equation
gives integrability of the original stripDensity.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.NativePairedCompletedZero
open NativeRestoredEnergy
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {axes₀ : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes₀ F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {R δ : ℝ}

private theorem centre_longitudinal_memLp
    (B : RestoredPreglue G φ P u v R δ) :
    MemLp (fun w ↦ fderiv ℝ (sphereProductInclusion Dt ∘ stripMap B.map) w (1, 0))
      2 ν := by
  have hm := B.construction.physical G φ P
  rcases hm with ⟨hsmooth, _, _, _, _, hleft, hright, _⟩
  have hγ : ContDiffOn ℝ ∞ (sphereProductInclusion Dt ∘ stripMap B.map)
      Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff Dt).comp_contMDiffOn hsmooth).contDiffOn
  apply memLp_longitudinal_of_exterior_comparison
    (sphereProductInclusion Dt ∘ stripMap B.map)
    (sphereProductInclusion Dt ∘ stripMap (u.longitudinalShift R).map)
    (sphereProductInclusion Dt ∘ stripMap (v.longitudinalShift (-R)).map)
    hγ (sphereProduct_strip_longitudinal_memLp_two Dt (P.data stage) (u.longitudinalShift R))
    (sphereProduct_strip_longitudinal_memLp_two Dt (P.data stage) (v.longitudinalShift (-R)))
  · intro w hw hws
    change sphereProductInclusion Dt (stripMap B.map w) =
      sphereProductInclusion Dt (stripMap (u.longitudinalShift R).map w)
    have hshift : w + (R, 0) = (w.1 + R, w.2) := by ext <;> simp
    have h := congrArg (sphereProductInclusion Dt) (hleft w hw hws)
    rw [hshift] at h
    simpa only [Strip.longitudinalShift_map, stripMap_compactStripShift] using
      h
  · intro w hw hws
    change sphereProductInclusion Dt (stripMap B.map w) =
      sphereProductInclusion Dt (stripMap (v.longitudinalShift (-R)).map w)
    have hshift : w - (R, 0) = (w.1 + -R, w.2) := by
      ext <;> simp [sub_eq_add_neg]
    have h := congrArg (sphereProductInclusion Dt) (hright w hw hws)
    rw [hshift] at h
    simpa only [Strip.longitudinalShift_map, stripMap_compactStripShift,
      sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      h

private theorem feature_velocity_bound
    (B : RestoredPreglue G φ P u v R δ) (w : Point) (hw : w ∈ Floer.openStrip) :
    ‖fderiv ℝ (mixedStageCompatibleCoreSpatialFeatureMap G B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport) w (1, 0)‖ ≤
      ‖B.coefficientSection.background‖ := by
  have h := congrArg (fun a : Jets ↦ a.2.1)
    (B.coefficientSection.background_eq w (Ioo_subset_Icc_self hw))
  change (B.coefficientSection.background w).2.1 =
    fderivWithin ℝ (mixedStageCompatibleCoreSpatialFeatureMap G B.auxiliaryAxes
      (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport)
      Floer.closedStrip w (1, 0) at h
  rw [fderivWithin_of_mem_nhds (JainFirst.Native.Slice.Block.stripClosed_mem_nhds hw)] at h
  rw [← h]
  exact (norm_fst_le (B.coefficientSection.background w).2).trans
    ((norm_snd_le (B.coefficientSection.background w)).trans
      (B.coefficientSection.background.norm_coe_le_norm w))

private theorem ambient_readback
    (B : RestoredPreglue G φ P u v R δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    {w : Point} (hw : w ∈ Floer.closedStrip) :
    sphereProductInclusion Dt (stripMap (B.nativeChart.map b) w) =
      mixedStageCompatibleCoreSpatialAmbient G φ B.auxiliaryAxes
        (FullPhysicalPreglue.core G (B.construction.physical G φ P))
        (mixedStageCompatibleCoreSpatialFeatureMap G B.auxiliaryAxes
          (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport w,
          B.coefficientSection.tube.fullBoundedValue b w) := by
  change sphereProductInclusion Dt (stripMap (B.coefficientSection.tube.map b) w) = _
  rw [B.coefficientSection.tube.stripMap_eq_tube_fullBoundedValue hb hw]
  exact (mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ B.auxiliaryAxes
    (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport
    B.coefficientSection.tube B.coefficientSection.compactTube_eq w _).symm

private theorem corrected_longitudinal_memLp
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) :
    MemLp (fun w ↦ fderiv ℝ (sphereProductInclusion Dt ∘ stripMap (B.nativeChart.map b)) w (1, 0))
      2 ν := by
  let m := FullPhysicalPreglue.core G (B.construction.physical G φ P)
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G B.auxiliaryAxes m B.transport
  let Λ := mixedStageCompatibleCoreSpatialAmbient G φ B.auxiliaryAxes m
  let ξ : Point → Fibre := B.coefficientSection.tube.fullBoundedValue b
  let K := range (mixedStageCompatibleCoreSpatialFeatures G B.auxiliaryAxes m B.transport)
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hξ := (interior_recovery G φ B hδ b hb hz).1
  have hχ := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G B.auxiliaryAxes m B.transport
  have hK : IsCompact K :=
    isCompact_range (mixedStageCompatibleCoreSpatialFeatures G B.auxiliaryAxes m B.transport).continuous
  have hχK : MapsTo χ Floer.openStrip K := fun w _ ↦
    ⟨(stripParameter w.1, chordParameter w.2), rfl⟩
  have hL2 := completed_open_value_and_velocity_memLp_two B.coefficientSection.tube hδ b hξ
  have hcentreL2 : MemLp (fun w ↦ fderiv ℝ (fun z ↦ Λ (χ z, (0 : Fibre))) w (1, 0)) 2 ν := by
    apply MemLp.ae_eq ?_ (centre_longitudinal_memLp G φ B)
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    have he : (sphereProductInclusion Dt ∘ stripMap B.map) =ᶠ[𝓝 w]
        (fun z ↦ Λ (χ z, (0 : Fibre))) := by
      filter_upwards [JainFirst.Native.Slice.Block.stripClosed_mem_nhds hw] with z hz
      have h := ambient_readback G φ B 0 B.coefficientSection.tube.zero_mem_region hz
      simpa only [RestoredPreglue.nativeChart_center, map_zero,
        FunLike.coe_zero, Pi.zero_apply, Function.comp_apply] using h
    exact DFunLike.congr_fun he.fderiv_eq (1, 0)
  have hreadL2 := memLp_reference_subtracted_velocity_two Λ
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ B.auxiliaryAxes m) χ ξ ho
    ((hχ.of_le (by simp)).mono (fun _ hw ↦ Ioo_subset_Icc_self hw))
    (hξ.of_le (by simp)) hK hχK
    (norm_nonneg (B.coefficientSection.tube.fullBoundedValue b))
    (norm_nonneg B.coefficientSection.background)
    (fun w _ ↦ (B.coefficientSection.tube.fullBoundedValue b).norm_coe_le_norm w)
    (feature_velocity_bound G φ B) hcentreL2 hL2.1 hL2.2
  apply MemLp.ae_eq ?_ hreadL2
  filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
  have he : (sphereProductInclusion Dt ∘ stripMap (B.nativeChart.map b)) =ᶠ[𝓝 w]
      (fun z ↦ Λ (χ z, ξ z)) := by
    filter_upwards [JainFirst.Native.Slice.Block.stripClosed_mem_nhds hw] with z hz
    exact ambient_readback G φ B b hb hz
  exact (DFunLike.congr_fun he.fderiv_eq (1, 0)).symm

/-- Every zero of the full original restored stage region has finite
original Hamiltonian-corrected stripDensity energy. -/
theorem restoredPreglue_zero_finiteEnergy
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) :
    IntegrableOn (stripDensity (P.data stage) (B.nativeChart.map b)) Floer.openStrip := by
  exact sphereProduct_stripFiniteEnergy_of_longitudinal_memLp Dt (P.data stage) (B.nativeChart.map b)
    (restoredPreglue_zero_smooth G φ B hδ hH b hb hz)
    (restoredPreglue_zero_physical_equation G φ B hδ b hb hz)
    (corrected_longitudinal_memLp G φ B hδ b hb hz)

/-- Every regional zero of the retained family has finite original energy,
without a new recovery, weight, frame, radius or chosen correction. -/
theorem retainedFrames_zero_finiteEnergy
    {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v)
    (R : ℝ) (hR : W.frames.start ≤ R)
    (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (hb : b ∈ (W.restored R hR).nativeChart.region)
    (hz : (W.restored R hR).nativeChart.sectionMap b = 0) :
    IntegrableOn (stripDensity (P.data stage) ((W.restored R hR).nativeChart.map b))
      Floer.openStrip := by
  have hH : (P.data stage).hamiltonian =
      (mixedStageRoundData (W.restored R hR).auxiliaryAxes).hamiltonian := by
    rw [(W.restored_framed R hR).1]
    exact W.hamiltonian_eq
  exact restoredPreglue_zero_finiteEnergy G φ (W.restored R hR) hw.1 hH b hb hz

end JainFirst.Pairwise.NativeRestoredStage
