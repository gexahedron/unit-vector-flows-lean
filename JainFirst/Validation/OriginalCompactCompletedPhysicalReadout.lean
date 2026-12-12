module

public import JainFirst.Unconditional.SelectedSection.Interfaces
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalReadout
public import JainFirst.Pairwise.NativeSelectedContinuationSectionBackground
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.StripDomain

/-! The two literal directional fields stored by the original completed
section already bound the full first jet. Clamp only its exterior extension:
neither the tube nor the measured coefficient background changes. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Unconditional.ContinuationActualIndexAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance compactMatchedPhysicalReadoutLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open JainFirst.Pairwise.NativeSelectedContinuationSection

private theorem two_axes_norm_bound {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (L : Point →L[ℝ] X)
    {B : ℝ} (hb : 0 ≤ B) (h₁ : ‖L (1,0)‖ ≤ B) (h₂ : ‖L (0,1)‖ ≤ B) :
    ‖L‖ ≤ B + B := by
  refine L.opNorm_le_bound (add_nonneg hb hb) ?_
  intro v
  have he : v = v.1 • ((1,0) : Point) + v.2 • ((0,1) : Point) := by
    ext <;> simp
  have hv := congrArg L he
  rw [map_add,map_smul,map_smul] at hv
  rw [hv,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,mul_comm B]
    exact mul_le_mul (norm_fst_le v) h₁ (norm_nonneg _) (norm_nonneg _)
  rw [norm_smul,mul_comm B]
  exact mul_le_mul (norm_snd_le v) h₂ (norm_nonneg _) (norm_nonneg _)

/-- Physical reader of the exact old tube and frame; its closure
injectivity holds on the true compact square, including both ends. -/
theorem completed_physical_reader {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) :
    Nonempty (PhysicalReadout (cobordismFixedBoundary_sphereProductInclusion D)
      C.tube (RoundGraphSpatialFeature E)) := by
  let χ := mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
  have hd : ContDiffOn ℝ ∞ (stripMap χ) JainFirst.Floer.closedStrip :=
    contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  have hb (z : Point) (hz : z ∈ JainFirst.Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap χ) JainFirst.Floer.closedStrip z‖ ≤ ‖C.background‖ + ‖C.background‖ := by
    have h := (norm_snd_le (C.background z)).trans
      (BoundedContinuousFunction.norm_coe_le_norm C.background z)
    rw [C.background_eq z hz] at h
    let L := fderivWithin ℝ (stripMap χ) JainFirst.Floer.closedStrip z
    change ‖(L (1,0), L (0,1))‖ ≤ ‖C.background‖ at h
    exact two_axes_norm_bound L (norm_nonneg _)
      ((norm_fst_le (L (1,0),L (0,1))).trans h)
      ((norm_snd_le (L (1,0),L (0,1))).trans h)
  obtain ⟨b,_,hjet,hmem⟩ := exists_nativeContinuationJetBackground χ hd hb
  refine ⟨⟨stripMap χ,hd,mixedStageCompatibleCoreSpatialAmbient G φ axes (core u),
    contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes (core u),?_,b,hjet,?_⟩⟩
  · intro z _ v _
    have hi : ⇑(cobordismFixedBoundary_sphereProductInclusion D) =
        sphereProductInclusion D := by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
    rw [hi]
    exact mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes (core u) C.frame
      C.tube C.compactTube_eq z v
  intro p hp
  obtain ⟨q,hq⟩ := hmem p hp
  change Injective (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
    (p.1,0))
  rw [← hq]
  exact mixedStageCompatibleCoreSpatialFiberDerivative_center_injective G φ axes (core u) C.frame q

/-- info: 'JainFirst.Unconditional.SelectedSection.completed_physical_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completed_physical_reader

end JainFirst.Unconditional.SelectedSection
