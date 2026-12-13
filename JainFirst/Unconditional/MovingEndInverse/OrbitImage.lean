module

public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol
public import JainFirst.Unconditional.MovingEndInverse.PointModel
public import JainFirst.Unconditional.MovingEndInverse.Image
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Pairwise.CobordismFixedBoundaryRetraction

/-! Use the ambient matrix of the chosen autonomous frame on the compact square. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 120000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance endOrbitImageFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance endOrbitImageFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance endOrbitImageFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance endOrbitImageJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance endOrbitImageJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

namespace CobordismFixedBoundarySpatialSectionData

variable (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

open NativeSelectedContinuationReadoutDraft

theorem orbit_frame {z : Point} (hz : z ∈ Floer.closedStrip) (a : E) :
    ((C.S.frame 0 z).symm a : E) =
      (F.frame (stripParameter z.1,chordParameter z.2) a : E) := by
  classical
  have h := C.S.frame_eq_tubeFrame C.S.zero_mem_region hz
  let G (x : E) : E ≃L[ℝ] E :=
    if hx : x ∈ ball 0 C.S.radius then C.S.tube_frame z x hx else ContinuousLinearEquiv.refl ℝ E
  have he (x : E) (hx : x ∈ ball 0 C.S.radius) : G x = C.S.tube_frame z x hx := by
    simp only [G,dite_eq_left hx]
  have hzero : C.S.value 0 (⟨z, hz⟩ : ClosedStripDomain) = 0 := by simp
  rw [h,← he _ (C.S.value_ball C.S.zero_mem_region ⟨z,hz⟩),hzero,
    he 0 (mem_ball_self C.S.radius_pos)]
  exact C.centreFrame z a _

def orbitImage : FrameImage E W Features where
  vertical := fun x ↦ x.2.2
  smooth := contDiff_snd.comp contDiff_snd
  carrier := range (cobordismFixedBoundaryFeature i u₀ F.matrix)
  compact := isCompact_range (cobordismFixedBoundaryFeature i u₀ F.matrix).continuous
  injective := by
    rintro _ ⟨q,rfl⟩ a b h
    change F.matrix q a = F.matrix q b at h
    rw [F.matrix_eq,F.matrix_eq] at h
    exact (F.frame q).injective
      (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _ h)
  bound := ‖C.background‖

theorem orbit_represents (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) Floer.closedStrip) :
    C.orbitImage.Represents i C.S 0 (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) := by
  refine ⟨⟨contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hu,
    fun z _ ↦ mem_range_self (stripParameter z.1,chordParameter z.2),?_⟩,?_⟩
  · intro z hz
    have h := (norm_snd_le (C.background z)).trans (C.background.norm_coe_le_norm z)
    rw [C.background_exact z hz] at h
    exact h
  · intro z hz a
    let d (m : M) : E →L[ℝ] W := mfderiv I 𝓘(ℝ,W) i m
    change F.matrix (stripParameter z.1,chordParameter z.2) a =
      d (stripMap (C.S.map 0) z) ((C.S.frame 0 z).symm a)
    rw [C.orbit_frame hz,C.centre]
    exact F.matrix_eq _ _

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
