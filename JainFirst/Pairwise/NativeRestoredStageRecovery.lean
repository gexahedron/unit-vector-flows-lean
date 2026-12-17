module

public import JainFirst.Pairwise.NativeRestoredStageGeometry
public import JainFirst.Pairwise.OrdinaryStagePreglueEquation
public import JainFirst.Unconditional.StageGluing.Frames.Retained
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-!
# Smoothness of every original restored stage correction

The unknown state is an arbitrary regional zero of the SAME retained
restored equation. Its nonzero physical centre offset is preserved. The
full original tube radius and exact moving branes suffice for physical
interior and both-edge regularity. Construction of a zero, its energy and
the physical equation are separate actions.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight
open JainFirst.NativePairedCompletedZero JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Pt" => (Dt → UnitSphere)
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Iₛ" => sphereProductModel Dt
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)

variable {axes₀ : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes₀ F aL} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {R δ : ℝ}

private theorem restored_support
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (side : Bool) (s : ℝ) :
    stripMap (B.coefficientSection.tube.map b) (s, if side then 1 else 0) ∈
      range (SelectedStageZero.boundaryEmbedding G φ stage side) := by
  let w : Point := (s, if side then 1 else 0)
  have hw : w ∈ Floer.closedStrip := by cases side <;> simp [w, Floer.closedStrip]
  have hbS : b ∈ B.coefficientSection.tube.region := hb
  have hp := B.coefficientSection.tube.value_mem_movingPlane_of_region hδ.le hbS side s hw
  rw [B.coefficientSection.tube.stripMap_eq_tube hbS hw]
  exact trace G φ B.auxiliaryAxes (FullPhysicalPreglue.core G
    (B.construction.physical G φ P)) B.transport B.coefficientSection.tube
    B.coefficientSection.compactTube_eq side s _ hp

private theorem restored_zero_weak
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z x ↦ mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
        (FullPhysicalPreglue.core G (B.construction.physical G φ P))
        (P.data stage).complexStructure (B.coefficientSection.background (z.re, z.im), x))
      (fun z x ↦ -mixedStageCompatibleCoreSpatialZerothResidual G φ B.auxiliaryAxes
        (FullPhysicalPreglue.core G (B.construction.physical G φ P))
        (P.data stage).complexStructure (B.coefficientSection.background (z.re, z.im), x))
      (fun z ↦ B.coefficientSection.tube.fullBoundedValue b (z.re, z.im)) := by
  exact B.coefficientSection.tube.spatialOffsetSection_zero_isWeakCauchyRiemannOn
    B.coefficientSection.background B.coefficientSection.domain B.coefficientSection.domain_open
    _ _ B.coefficientSection.principal_smooth B.coefficientSection.residual_smooth
    B.offset B.offset_ae hδ.le B.coefficientSection.background_mem b hb hz

/-- Every zero in the full original restored stage region has its literal
smooth physical map on both original edges and the strip interior. The
Hamiltonian equality is that of the same retained auxiliary axes. -/
theorem restoredPreglue_zero_smooth
    (B : RestoredPreglue G φ P u v R δ) (hδ : 0 < δ)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData B.auxiliaryAxes).hamiltonian)
    (b : StripW1p δ B.nativeChart.planes 4) (hb : b ∈ B.nativeChart.region)
    (hz : B.nativeChart.sectionMap b = 0) :
    ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (B.nativeChart.map b)) Floer.closedStrip := by
  let : IsManifold (mixedStageBoundaryBrane G φ stage false).model ∞
      (mixedStageBoundaryBrane G φ stage false).carrier :=
    (mixedStageBoundaryBrane_valid G φ stage false).1
  let : IsManifold (mixedStageBoundaryBrane G φ stage true).model ∞
      (mixedStageBoundaryBrane G φ stage true).carrier :=
    (mixedStageBoundaryBrane_valid G φ stage true).1
  let : (mixedStageBoundaryBrane G φ stage false).model.Boundaryless :=
    mixedStageBoundaryBrane_boundaryless G φ stage false
  let : (mixedStageBoundaryBrane G φ stage true).model.Boundaryless :=
    mixedStageBoundaryBrane_boundaryless G φ stage true
  let principal := fun w x ↦ mixedStageCompatibleCoreSpatialPrincipal G φ B.auxiliaryAxes
    (FullPhysicalPreglue.core G (B.construction.physical G φ P))
    (P.data stage).complexStructure (B.coefficientSection.background w, x)
  let lower := fun w x ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ B.auxiliaryAxes
    (FullPhysicalPreglue.core G (B.construction.physical G φ P))
    (P.data stage).complexStructure (B.coefficientSection.background w, x)
  have hbg := background_smooth G B.auxiliaryAxes
    (FullPhysicalPreglue.core G (B.construction.physical G φ P)) B.transport
    B.coefficientSection.background B.coefficientSection.background_eq
  have hfeatures : ContDiffOn ℝ ∞
      (fun q : Point × Fibre ↦ (B.coefficientSection.background q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) B.coefficientSection.tube.radius) := by
    have hfst : ContDiffOn ℝ ∞ (Prod.fst : Point × Fibre → Point)
        (Floer.closedStrip ×ˢ ball (0 : Fibre) B.coefficientSection.tube.radius) :=
      contDiff_fst.contDiffOn
    have hsnd : ContDiffOn ℝ ∞ (Prod.snd : Point × Fibre → Fibre)
        (Floer.closedStrip ×ˢ ball (0 : Fibre) B.coefficientSection.tube.radius) :=
      contDiff_snd.contDiffOn
    exact (hbg.comp hfst (fun _ hq ↦ hq.1)).prodMk hsnd
  have hmaps : MapsTo (fun q : Point × Fibre ↦ (B.coefficientSection.background q.1, q.2))
      (Floer.closedStrip ×ˢ ball (0 : Fibre) B.coefficientSection.tube.radius)
      (B.coefficientSection.domain ×ˢ ball (0 : Fibre) B.coefficientSection.tube.radius) :=
    fun q hq ↦ ⟨B.coefficientSection.background_mem (subset_closure (mem_range_self q.1)), hq.2⟩
  have hprincipal : ContDiffOn ℝ ∞ (fun q : Point × Fibre ↦ principal q.1 q.2)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) B.coefficientSection.tube.radius) :=
    B.coefficientSection.principal_smooth.comp hfeatures hmaps
  have hlower : ContDiffOn ℝ ∞ (fun q : Point × Fibre ↦ lower q.1 q.2)
      (Floer.closedStrip ×ˢ ball (0 : Fibre) B.coefficientSection.tube.radius) :=
    B.coefficientSection.residual_smooth.comp hfeatures hmaps
  have hsmall : ‖B.coefficientSection.tube.fullBoundedValue b‖ <
      B.coefficientSection.tube.radius := by
    have h : b ∈ B.coefficientSection.tube.region := hb
    rw [B.coefficientSection.tube.region_eq_fullBoundedValue_preimage,
      mem_preimage, mem_ball_zero_iff] at h
    exact h
  have hWeak := restored_zero_weak G φ B hδ b hb hz
  have hinterior := weak_smooth_interior
    (S := B.coefficientSection.tube) (principal := principal) (lower := lower)
    (r := B.coefficientSection.tube.radius) (hrS := le_rfl)
    (hcoeff := B.coefficientSection.coefficients) (b := b) (hb := hb)
    (hsmall := hsmall) (hWeak := hWeak) hprincipal hlower
  have hboundary (side : Bool) (s : ℝ) :
      ContMDiffWithinAt 𝓘(ℝ, Point) Iₛ ∞ (stripMap (B.coefficientSection.tube.map b)) Floer.closedStrip
        (s, stripBoundaryTime side) := by
    cases side
    · exact weak_physical_smooth_at_boundary
        (IB := (mixedStageBoundaryBrane G φ stage false).model)
        (N := (mixedStageBoundaryBrane G φ stage false).carrier)
        (C := SelectedStageZero.ambientGeometry B.auxiliaryAxes (P.data stage) hH)
        (S := B.coefficientSection.tube) (principal := principal) (lower := lower)
        (r := B.coefficientSection.tube.radius) (hr := B.coefficientSection.tube.radius_pos)
        (hrS := le_rfl) (hcoeff := B.coefficientSection.coefficients)
        (b := b) (hb := hb) (hsmall := hsmall) (hWeak := hWeak)
        hω (SelectedStageZero.boundaryEmbedding G φ stage false)
        (SelectedStageZero.boundaryEmbedding_lagrangian G φ stage false)
        (SelectedStageZero.boundary_half_dimension G φ stage false) false
        (by simpa only [stripBoundaryTime] using restored_support G φ B hδ b hb false) s
    · exact weak_physical_smooth_at_boundary
        (IB := (mixedStageBoundaryBrane G φ stage true).model)
        (N := (mixedStageBoundaryBrane G φ stage true).carrier)
        (C := SelectedStageZero.ambientGeometry B.auxiliaryAxes (P.data stage) hH)
        (S := B.coefficientSection.tube) (principal := principal) (lower := lower)
        (r := B.coefficientSection.tube.radius) (hr := B.coefficientSection.tube.radius_pos)
        (hrS := le_rfl) (hcoeff := B.coefficientSection.coefficients)
        (b := b) (hb := hb) (hsmall := hsmall) (hWeak := hWeak)
        hω (SelectedStageZero.boundaryEmbedding G φ stage true)
        (SelectedStageZero.boundaryEmbedding_lagrangian G φ stage true)
        (SelectedStageZero.boundary_half_dimension G φ stage true) true
        (by simpa only [stripBoundaryTime] using restored_support G φ B hδ b hb true) s
  change ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞
    (stripMap (B.coefficientSection.tube.map b)) Floer.closedStrip
  intro w hw
  rcases w with ⟨s, t⟩
  change 0 ≤ t ∧ t ≤ 1 at hw
  rcases eq_or_lt_of_le hw.1 with h0 | h0
  · subst t
    simpa [stripBoundaryTime] using hboundary false s
  rcases eq_or_lt_of_le hw.2 with h1 | h1
  · subst t
    simpa [stripBoundaryTime] using hboundary true s
  have hi : (s, t) ∈ Floer.openStrip := ⟨h0, h1⟩
  exact ((hinterior.2 _ hi).contMDiffAt
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hi)).contMDiffWithinAt

/-- Every regional zero of every member of the retained uniformly framed
family has its literal smooth physical map, with no additional geometric
premise and no reselected family, neck, radius or positive weight. -/
theorem retainedFrames_zero_smooth
    {hw : StageWeight G φ P δ}
    (W : JainFirst.Unconditional.StageGluing.Frames.RetainedFrames G φ hw u v)
    (R : ℝ) (hR : W.frames.start ≤ R)
    (b : StripW1p δ (W.restored R hR).nativeChart.planes 4)
    (hb : b ∈ (W.restored R hR).nativeChart.region)
    (hz : (W.restored R hR).nativeChart.sectionMap b = 0) :
    ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞
      (stripMap ((W.restored R hR).nativeChart.map b)) Floer.closedStrip := by
  have hH : (P.data stage).hamiltonian =
      (mixedStageRoundData (W.restored R hR).auxiliaryAxes).hamiltonian := by
    rw [(W.restored_framed R hR).1]
    exact W.hamiltonian_eq
  exact restoredPreglue_zero_smooth G φ (W.restored R hR) hw.1 hH b hb hz

end JainFirst.Pairwise.NativeRestoredStage
