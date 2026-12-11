module

public import JainFirst.Unconditional.ContinuationClassLocalConstancy.Main
public import JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutPaperSelection

/-!
# Initial readout selection with the original class-constancy consumer

UNCOMPILED research source. This additive caller selects the common parameter
once through the stronger initial selector. It retains the readout witnesses,
their literal weak projections and the original class-constancy conclusion
together at that same parameter.

The existing weak Consumer owner is intentionally not an import: after
validation, that owner can import this one and project the weak conclusion
without an import cycle. No current production consumer is changed here.

This theorem does not enrich any previously chosen weak parameter or chart,
and does not identify independently chosen witnesses. A later gluing consumer
must unpack C/x from the retained strong witness once, keeping its geometry.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
open JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
open JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalEndData.Boundary
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local instance initialReadoutConsumerFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩


local instance initialReadoutConsumerSphereDimension : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance initialReadoutConsumerSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance initialReadoutConsumerSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => HilbertParameters

variable (ordinaryAxes : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : Λ)

/-- Choose one original common parameter initially and retain its strong
readout witnesses, the same witnesses viewed through the original weak API,
and local class constancy for every one of the original paper problems. -/
theorem exists_original_readout_parameter_with_class_constancy
    {ι : Type} [Countable ι] {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    {B : Set Λ} (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ c ∈ B,
      (∀ i, PaperFamilyRegularWithReadout hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperClassLocallyConstant hQ W ordinaryAxes F aL (problems i) c) := by
  obtain ⟨c, hc, hReadout⟩ :=
    exists_oneParameter_for_paperContinuations_withReadoutGeometry_mem_open
      hQ W ordinaryAxes F aL hWeight problems hB hne
  have hRegular : ∀ i,
      PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c :=
    fun i ↦ PaperFamilyRegularWithReadout.toPaperFamilyRegular
      hQ W ordinaryAxes F aL (hReadout i)
  exact ⟨c, hc, hReadout, hRegular,
    same_selected_parameter_has_localConstant_classes
      hQ W ordinaryAxes F aL problems hRegular⟩

/-- The existing weak consumer conclusion is a projection of the same
initial selection. This proof makes no second parameter or chart choice. -/
theorem exists_original_regular_parameter_with_class_constancy_from_initialReadout
    {ι : Type} [Countable ι] {δ : ℝ}
    (hWeight : OriginalPacketCylindricalWeight hQ W ordinaryAxes F aL δ)
    (problems : ι → PaperContinuation hQ W ordinaryAxes F aL)
    {B : Set Λ} (hB : IsOpen B) (hne : B.Nonempty) :
    ∃ c ∈ B, (∀ i, PaperFamilyRegular hQ W ordinaryAxes F aL (problems i) δ c) ∧
      (∀ i, PaperClassLocallyConstant hQ W ordinaryAxes F aL (problems i) c) := by
  obtain ⟨c, hc, _, hRegular, hClasses⟩ :=
    exists_original_readout_parameter_with_class_constancy
      hQ W ordinaryAxes F aL hWeight problems hB hne
  exact ⟨c, hc, hRegular, hClasses⟩

end JainFirst.Unconditional.ContinuationClassLocalConstancy.Consumer
