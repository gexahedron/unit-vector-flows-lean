module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessEquation
public import JainFirst.Pairwise.NativeOrdinarySliceClosenessFixedReadback
public import JainFirst.Native.StripAnalysis.CoordinateJetControl
import all JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation

/-! A coordinate representative with the actual traces and weighted jets
is read into the exact retained preglue equation. The source, offset and
physical carrier are unchanged, and the conclusion bounds only values. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Fibre" E => (Dart E → EuclideanSpace ℝ (Fin 2))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Generic

variable {F₀ H M : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F₀ H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes₀ : Bool → ℝ → Submodule ℝ F₀}

omit [IsManifold I ∞ M] in
private theorem recovered_state_in_original_spatial_tube
    (T : SpatialStripTube I (M := M) δ planes₀) (hδ : 0 ≤ δ)
    (w : C(ChordInterval × ChordInterval,M)) (ξ : Point → F₀)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hplanes : ∀ a : ℝ, ξ (a,0) ∈ planes₀ false a ∧ ξ (a,1) ∈ planes₀ true a)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {e : Point → A} (he : MemLp (stripJet δ e) 4 μ) {K : ℝ}
    (hjet : ∀ z ∈ Floer.closedStrip, ‖stripJet δ ξ z‖ ≤ K * ‖stripJet δ e z‖)
    {η : ℝ} (hη : 0 ≤ η) (hR : η < T.radius)
    (hV : ∀ z ∈ Floer.closedStrip, ‖ξ z‖ ≤ η)
    (hMap : ∀ z ∈ Floer.closedStrip, T.tube (z,ξ z) = stripMap w z) :
    ∃ b : StripW1p δ planes₀ 4, b ∈ T.region ∧ b ∈ T.core ∧ T.map b = w ∧
      ‖T.fullBoundedValue b‖ ≤ η := by
  obtain ⟨b,hbJet,_⟩ := exists_stripW1p_of_coordinateJet_bound
    δ planes₀ 4 (by norm_num) ξ hξ hplanes he hjet
  have hbV : ‖T.fullBoundedValue b‖ ≤ η := by
    apply (BoundedContinuousFunction.norm_le hη).mpr
    intro z
    rw [T.fullBoundedValue_apply,T.value_smooth ξ b hξ hbJet]
    exact hV _ (closedStripValuePoint z).property
  have hbR : b ∈ T.region := by
    rw [T.region_eq_fullBoundedValue_preimage]
    change T.fullBoundedValue b ∈ ball (0 : (Point →ᵇ F₀)) T.radius
    exact mem_ball_zero_iff.mpr (hbV.trans_lt hR)
  have hbC : b ∈ T.core :=
    T.mem_core_of_fullBoundedValue_contDiffOn hδ hbR
      (hξ.congr (fun z hz ↦ T.fullBoundedValue_smooth ξ b hξ hbJet hz))
  exact ⟨b,hbR,hbC,T.map_eq_of_smooth_representative b hbR ξ hξ hbJet w hMap,hbV⟩

end Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E} {i m o : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) m o} {v : Strip (P.data s) i m} {R δ : ℝ}

set_option quotPrecheck false in
local notation "planes" B:max =>
  mixedStageCompatibleCoreSpatialPlanes G φ (B).auxiliaryAxes
    (FullPhysicalPreglue.core G ((B).construction.physical G φ P)) (B).transport

/-- Assemble the exact original weighted state after geometric
coordinate recovery. No assumption of small weighted norm enters. -/
theorem exists_actual_weighted_zero_of_coordinate_readback
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (w : Strip (P.data s) i o) (ξ : Point → Fibre E)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hplanes : ∀ a : ℝ, ξ (a,0) ∈ (planes B) false a ∧
      ξ (a,1) ∈ (planes B) true a)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {e : Point → A} (he : MemLp (stripJet δ e) 4 μ) {K : ℝ}
    (hjet : ∀ z ∈ Floer.closedStrip, ‖stripJet δ ξ z‖ ≤ K * ‖stripJet δ e z‖)
    {η : ℝ} (hη : 0 ≤ η) (hR : η < B.coefficientSection.tube.radius)
    (hV : ∀ z ∈ Floer.closedStrip, ‖ξ z‖ ≤ η)
    (hMap : ∀ z ∈ Floer.closedStrip,
      B.coefficientSection.tube.tube (z,ξ z) = stripMap w.map z) :
    ∃ b : StripW1p δ (planes B) 4,
      b ∈ B.coefficientSection.tube.region ∧ b ∈ B.coefficientSection.tube.core ∧
      B.coefficientSection.tube.map b = w.map ∧ B.coefficientSection.equation B.offset b = 0 ∧
      ‖B.coefficientSection.tube.fullBoundedValue b‖ ≤ η := by
  let T := B.coefficientSection.tube
  obtain ⟨b,hbR,hbC,hbM,hbV⟩ :=
    recovered_state_in_original_spatial_tube T hδ.le w.map ξ hξ hplanes he hjet
      hη hR hV hMap
  have hbZero : B.coefficientSection.equation B.offset b = 0 := by
    have hAE := B.coefficientSection.equation_ae_residual B.offset B.offset_ae (b := b) hbC
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hAE,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hzOpen
    have heq : stripResidual (P.data s) (B.coefficientSection.tube.map b) z = 0 := by
      rw [hbM]
      exact w.equation z hzOpen
    rw [heq,map_zero,smul_zero] at hz
    exact hz
  exact ⟨b,hbR,hbC,hbM,hbZero,hbV⟩

/-- Same-neck physical readback for the original restored equation.
The retained weighted difference is sufficient; only the physical
displacement, not its weighted norm, must be small. -/
theorem exists_actual_weighted_zero_of_fixed_neck
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > (0 : ℝ), ∀ w : Strip (P.data s) i o,
      (∀ q : ChordInterval × ChordInterval,
        ‖sphereProductInclusion (Dart E) (w.map q) -
          sphereProductInclusion (Dart E) (B.map q)‖ < ε) →
      MemLp (stripJet δ (fun z : Point ↦
        sphereProductInclusion (Dart E) (stripMap w.map z) -
          sphereProductInclusion (Dart E) (stripMap B.map z))) 4 μ →
      ∃ b : StripW1p δ (planes B) 4,
        b ∈ B.coefficientSection.tube.region ∧ b ∈ B.coefficientSection.tube.core ∧
        B.coefficientSection.tube.map b = w.map ∧ B.coefficientSection.equation B.offset b = 0 ∧
        ‖B.coefficientSection.tube.fullBoundedValue b‖ ≤ η := by
  let M := FullPhysicalPreglue.core G (B.construction.physical G φ P)
  obtain ⟨ε,hε,K,hRead⟩ :=
    exists_coefficient_original_coordinate_readback G φ M B.transport B.coefficientSection hη
  refine ⟨ε,hε,fun w hClose hMem ↦ ?_⟩
  obtain ⟨ξ,hξ,hTrace,hBack⟩ := hRead w hClose
  let r := min η (B.coefficientSection.tube.radius/2)
  have hr : 0 < r := lt_min hη (half_pos B.coefficientSection.tube.radius_pos)
  have hrR : r < B.coefficientSection.tube.radius :=
    (min_le_right _ _).trans_lt (half_lt_self B.coefficientSection.tube.radius_pos)
  obtain ⟨b,hbR,hbC,hMap,hZero,hValue⟩ := B.exists_actual_weighted_zero_of_coordinate_readback
    hδ w ξ hξ hTrace hMem (K := K) (fun z hz ↦ (hBack z hz).2.2)
      hr.le hrR (fun z hz ↦ (hBack z hz).1) (fun z hz ↦ (hBack z hz).2.1)
  exact ⟨b,hbR,hbC,hMap,hZero,hValue.trans (min_le_left _ _)⟩

end JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.exists_actual_weighted_zero_of_coordinate_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.exists_actual_weighted_zero_of_coordinate_readback

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.exists_actual_weighted_zero_of_fixed_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.exists_actual_weighted_zero_of_fixed_neck
