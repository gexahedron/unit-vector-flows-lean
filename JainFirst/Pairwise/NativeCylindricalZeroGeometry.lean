module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionOps
public import JainFirst.NativePairedCompletedZeroRegularity
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakCR
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionData
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.StripCore

/-!
# Literal geometry of small zeros of a cylindrical spatial section

The spatial section, its original positive weight and its physical map are
unchanged.  The open neighbourhood below retains a displacement radius
within both the completed spatial tube and its original geometric tube.
No comparison of those two independently exported radii is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalZero

open Floer Floer.V4 NativeInterface.V2 JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance zeroGeometryExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output) (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "Jets" => CobordismFixedBoundarySpatialJets E W
local notation "χ" => cobordismFixedBoundary_physicalFeatures i u.map F.matrix

section LocalRegion

variable {u F}

/-- A radius lying within both original tube domains. -/
def radius : ℝ := min C.S.radius T.radius

theorem radius_pos : 0 < radius C := lt_min C.S.radius_pos T.radius_pos

theorem radius_le_spatial : radius C ≤ C.S.radius := min_le_left _ _

theorem radius_le_geometric : radius C ≤ T.radius := min_le_right _ _

/-- An open neighbourhood in the original state space, without changing
the retained section or its derivative. -/
def region : Set (StripW1p δ planes 4) :=
  C.S.region ∩ {b | ‖C.S.fullBoundedValue b‖ < radius C}

theorem region_open : IsOpen (region C) :=
  C.S.region_isOpen.inter (isOpen_lt C.S.fullBoundedValue.continuous.norm continuous_const)

theorem zero_mem_region : (0 : StripW1p δ planes 4) ∈ region C := by
  refine ⟨C.S.zero_mem_region, ?_⟩
  change ‖C.S.fullBoundedValue 0‖ < radius C
  simpa only [map_zero, norm_zero] using radius_pos C

theorem region_subset : region C ⊆ C.S.region := inter_subset_left

theorem value_mem_radius {b : StripW1p δ planes 4} (hb : b ∈ region C) (w : Point) :
    C.S.fullBoundedValue b w ∈ ball (0 : E) (radius C) := by
  rw [mem_ball_zero_iff]
  exact ((C.S.fullBoundedValue b).norm_coe_le_norm w).trans_lt hb.2

theorem value_mem_geometric {b : StripW1p δ planes 4} (hb : b ∈ region C) (w : Point) :
    C.S.fullBoundedValue b w ∈ ball (0 : E) T.radius :=
  ball_subset_ball (radius_le_geometric C) (value_mem_radius C hb w)

end LocalRegion

include u F in
/-- The retained finite jets are smooth on the entire physical closed strip. -/
theorem background_smooth : ContDiffOn ℝ ∞ (C.background : Point → Jets) closedStrip := by
  have hχ : ContDiffOn ℝ ∞ χ closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hClosed : UniqueDiffOn ℝ closedStrip := by
    rw [show closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 from
      Set.ext (fun z ↦ by simp [closedStrip])]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ χ closedStrip) closedStrip :=
    hχ.fderivWithin (m := ∞) hClosed (by simp)
  exact (hχ.prodMk hd).congr C.background_exact

section Ambient

variable {u F}

/-- The original ambient retraction and compatible structure, with its
actual zero Hamiltonian field. -/
def ambientGeometry (hZero : ∀ t x, A.hamiltonian (t,x) = 0) :
    AmbientGeometry (A := W) A where
  inclusion := i
  inclusion_smooth := i.contMDiff
  domain := C.O
  domain_open := C.O_open
  inclusion_mem := fun x ↦ C.ambientInclusion (mem_range_self x)
  normalize := C.normalize
  normalize_smooth := C.normalize_smooth
  normalize_inclusion := C.normalize_left
  ambientJ := spatialAmbientStructure i C.normalize A.complexStructure
  ambientJ_smooth := contDiffOn_spatialAmbientStructure i C.normalize A.complexStructure
    C.O_open i.contMDiff C.normalize_smooth
  ambientJ_inclusion := spatialAmbientStructure_apply_inclusion i C.normalize A.complexStructure
    C.O_open i.contMDiff C.normalize_smooth
    (fun x _ ↦ C.ambientInclusion (mem_range_self x)) C.normalize_left
  ambientX := fun _ ↦ 0
  ambientX_smooth := contDiffOn_const
  ambientX_inclusion := by
    intro t x
    rw [show (fun y ↦ A.hamiltonian (t,y)) = fun _ ↦ 0 from funext (hZero t),
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]

end Ambient

include u F in
/-- The actual spatial tube and geometric tube agree literally. -/
theorem tube_eq (w : Point) (x : E) :
    C.S.tube (w,x) = T.tube ((stripParameter w.1,chordParameter w.2),x) := by
  rw [← C.S.compactTube_pullback, C.compactTube_eq]

include u F in
/-- The finite formula reads the same physical tube on the retained
geometric displacement ball. -/
theorem readout_eq_tube (w : Point) (x : E) (hx : x ∈ ball (0 : E) T.radius) :
    T.smoothReadout (χ w,x) = i (C.S.tube (w,x)) := by
  rw [tube_eq u F C]
  exact (T.exact_readout _ x hx).symm

include u F in
/-- The exact finite ambient readout of every state in the original local
region, including its genuine vertical left inverse. -/
def physicalReadout (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (b : StripW1p δ planes 4) (hb : b ∈ region C) :
    PhysicalReadout (ambientGeometry C hZero) C.S b Features where
  feature := χ
  feature_smooth := contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  formula := T.smoothReadout
  formula_smooth := T.readout_smooth
  readback := by
    intro w hw
    change i (stripMap (C.S.map b) w) = T.smoothReadout (χ w,C.S.fullBoundedValue b w)
    rw [C.S.stripMap_eq_tube_fullBoundedValue hb.1 hw]
    exact (readout_eq_tube u F C w _ (value_mem_geometric C hb w)).symm
  inverse := by
    intro w _
    refine ⟨cobordismFixedBoundary_globalReadout T.smoothReadout
      (χ w,C.S.fullBoundedValue b w), ?_⟩
    intro v
    have hDom : (χ w,C.S.fullBoundedValue b w) ∈
        cobordismFixedBoundary_readoutDomain T.smoothReadout :=
      T.readout_deriv_injective _ _ (value_mem_geometric C hb w)
    simpa only [fiberDerivative, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      using cobordismFixedBoundary_globalReadout_left hDom v

include u F in
/-- The same compactified physical map keeps every point of both original
ordered chord paths. This needs neither the equation nor regularity. -/
theorem full_ends (b : StripW1p δ planes 4) (t : ChordInterval) :
    C.S.map b (chordStart,t) = output.val t ∧
      C.S.map b (chordFinish,t) = input.val t := by
  constructor
  · rw [C.S.map_at_start, C.compactTube_eq, T.center_eq]
    exact u.atOutput t
  · rw [C.S.map_at_finish, C.compactTube_eq, T.center_eq]
    exact u.atInput t

end JainFirst.Pairwise.NativeCylindricalZero
