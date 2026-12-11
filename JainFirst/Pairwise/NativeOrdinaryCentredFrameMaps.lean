module

public import JainFirst.Unconditional.SelectedSection.Interfaces
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameJetBound
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialFrameTrace
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip

/-!
# Actual bounded frame changes between two centred ordinary sections

UNCOMPILED RESEARCH CANDIDATE.

Both sections represent the same original strip at the same numerical
weight. The compact feature images at fibre coordinate zero provide the
coefficient-domain control directly. No stronger whole-tube domain field
or transport-tail certificate is required of either already chosen section.
Both full derivative slots and both physical boundary planes are retained.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Features" => RoundGraphSpatialFeature E
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}

/-- Compact control at the literal centre of an existing section. The
auxiliary feature-domain radius does not replace the section's tube radius. -/
private theorem centredOrdinary_compactDomain
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ K : Set (Features × Fibre), IsCompact K ∧
      K ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) ∧
      MapsTo (fun z : Point ↦
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame z,
          C.tube.fullBoundedValue 0 z)) Floer.closedStrip K ∧
      ContDiffOn ℝ ∞ (C.tube.fullBoundedValue 0) Floer.closedStrip ∧
      ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
        ‖fderivWithin ℝ (C.tube.fullBoundedValue 0) Floer.closedStrip z‖ ≤ B := by
  let K : Set (Features × Fibre) :=
    range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame) ×ˢ {(0 : Fibre)}
  have hK : IsCompact K :=
    (isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame).continuous).prod
      isCompact_singleton
  obtain ⟨U, r, _, hr, hU, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) C.frame
  have hDom : K ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) := by
    rintro ⟨q, x⟩ ⟨hq, hx⟩
    have hx0 : x = 0 := hx
    subst x
    exact hProduct ⟨hU hq, mem_ball_self hr⟩
  have hZero : C.tube.fullBoundedValue 0 = 0 := map_zero _
  refine ⟨K, hK, hDom, ?_, ?_, 0, le_rfl, ?_⟩
  · intro z _
    rw [hZero]
    exact ⟨mem_range_self (stripParameter z.1, chordParameter z.2), mem_singleton _⟩
  · rw [hZero]
    exact contDiff_const.contDiffOn
  · intro z _
    simp [hZero]

variable (C₀ C₁ : CompletedPhysicalSection G φ axes u δ)

local notation "ξ₀" => C₀.tube.fullBoundedValue 0
local notation "ξ₁" => C₁.tube.fullBoundedValue 0
local notation "χ₀" => mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C₀.frame
local notation "χ₁" => mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C₁.frame
local notation "M₀₁" => mixedStageCompatibleCoreSpatialFrameChange G φ axes (core u) (core u)
  C₀.frame C₁.frame ξ₀ ξ₁
local notation "M₁₀" => mixedStageCompatibleCoreSpatialFrameChange G φ axes (core u) (core u)
  C₁.frame C₀.frame ξ₁ ξ₀

/-- The actual forward and reverse frame fields have bounded full first
jets on the closed strip, with coefficient-domain membership derived at
the original centres. -/
theorem centredOrdinary_frameChange_memLp :
    (∀ z ∈ Floer.closedStrip, (χ₀ z, ξ₀ z) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)) ∧
    (∀ z ∈ Floer.closedStrip, (χ₁ z, ξ₁ z) ∈
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)) ∧
    (ContDiffOn ℝ ∞ M₀₁ Floer.closedStrip ∧ MemLp M₀₁ ∞ μ ∧
      MemLp (stripFibreJetField M₀₁) ∞ μ) ∧
    (ContDiffOn ℝ ∞ M₁₀ Floer.closedStrip ∧ MemLp M₁₀ ∞ μ ∧
      MemLp (stripFibreJetField M₁₀) ∞ μ) := by
  obtain ⟨K₀, hK₀, hDom₀, hRange₀, hξ₀, hBound₀⟩ :=
    centredOrdinary_compactDomain G φ axes u C₀
  obtain ⟨K₁, hK₁, hDom₁, hRange₁, hξ₁, hBound₁⟩ :=
    centredOrdinary_compactDomain G φ axes u C₁
  exact ⟨fun _ hz ↦ hDom₀ (hRange₀ hz), fun _ hz ↦ hDom₁ (hRange₁ hz),
    mixedStageCompatibleCoreSpatialFrameChange_memLp G φ axes (core u) (core u)
      C₀.frame C₁.frame ξ₀ ξ₁ hξ₀ hξ₁ C₀.background C₁.background
      C₀.background_eq C₁.background_eq hK₀ hK₁ hDom₁ hRange₀ hRange₁ hBound₀ hBound₁,
    mixedStageCompatibleCoreSpatialFrameChange_memLp G φ axes (core u) (core u)
      C₁.frame C₀.frame ξ₁ ξ₀ hξ₁ hξ₀ C₁.background C₀.background
      C₁.background_eq C₀.background_eq hK₁ hK₀ hDom₀ hRange₁ hRange₀ hBound₁ hBound₀⟩

/-- The literal variable frame fields are inverse bounded fibre maps.
Both moving trace planes are the physical brane tangents of the unchanged
strip. No tail certificate of either frame is added as a premise. -/
theorem exists_centredOrdinary_frameMaps :
    ∃ forward : StripFibreMap C₀.planes C₁.planes,
    ∃ reverse : StripFibreMap C₁.planes C₀.planes,
      forward.toFun = M₀₁ ∧ reverse.toFun = M₁₀ ∧
      (∀ z ∈ Floer.closedStrip, ∀ x, reverse.toFun z (forward.toFun z x) = x) ∧
      (∀ z ∈ Floer.closedStrip, ∀ x, forward.toFun z (reverse.toFun z x) = x) := by
  obtain ⟨hDom₀, hDom₁, ⟨hSmooth₀₁, hValue₀₁, hJet₀₁⟩,
      ⟨hSmooth₁₀, hValue₁₀, hJet₁₀⟩⟩ :=
    centredOrdinary_frameChange_memLp G φ axes u C₀ C₁
  have hδ : 0 ≤ δ := C₀.realized.2.2.2.1.le
  have hR₀ := C₀.tube.zero_mem_region
  have hR₁ := C₁.tube.zero_mem_region
  have hMap : C₀.tube.map 0 = C₁.tube.map 0 := C₀.map_zero.trans C₁.map_zero.symm
  let forward : StripFibreMap C₀.planes C₁.planes :=
    { toFun := M₀₁
      smooth := hSmooth₀₁
      valueBound := hValue₀₁
      jetBound := hJet₀₁
      mapsPlanes := fun s ↦ ⟨fun x hx ↦
          mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube
            G φ axes (core u) (core u) C₀.frame C₁.frame C₀.tube C₁.tube
            C₀.compactTube_eq C₁.compactTube_eq 0 0 hR₀ hR₁ hMap hδ hDom₁ false s x hx,
        fun x hx ↦
          mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube
            G φ axes (core u) (core u) C₀.frame C₁.frame C₀.tube C₁.tube
            C₀.compactTube_eq C₁.compactTube_eq 0 0 hR₀ hR₁ hMap hδ hDom₁ true s x hx⟩ }
  let reverse : StripFibreMap C₁.planes C₀.planes :=
    { toFun := M₁₀
      smooth := hSmooth₁₀
      valueBound := hValue₁₀
      jetBound := hJet₁₀
      mapsPlanes := fun s ↦ ⟨fun x hx ↦
          mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube
            G φ axes (core u) (core u) C₁.frame C₀.frame C₁.tube C₀.tube
            C₁.compactTube_eq C₀.compactTube_eq 0 0 hR₁ hR₀ hMap.symm hδ hDom₀ false s x hx,
        fun x hx ↦
          mixedStageCompatibleCoreSpatialFrameChange_maps_planes_of_compactTube
            G φ axes (core u) (core u) C₁.frame C₀.frame C₁.tube C₀.tube
            C₁.compactTube_eq C₀.compactTube_eq 0 0 hR₁ hR₀ hMap.symm hδ hDom₀ true s x hx⟩ }
  refine ⟨forward, reverse, rfl, rfl, ?_, ?_⟩
  · intro z hz x
    exact mixedStageCompatibleCoreSpatialFrameChange_leftInverse G φ axes (core u) (core u)
      C₀.frame C₁.frame C₀.tube C₁.tube C₀.compactTube_eq C₁.compactTube_eq
      0 0 hR₀ hR₁ hMap hz (hDom₀ z hz) (hDom₁ z hz) x
  · intro z hz x
    exact mixedStageCompatibleCoreSpatialFrameChange_leftInverse G φ axes (core u) (core u)
      C₁.frame C₀.frame C₁.tube C₀.tube C₁.compactTube_eq C₀.compactTube_eq
      0 0 hR₁ hR₀ hMap.symm hz (hDom₁ z hz) (hDom₀ z hz) x

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
