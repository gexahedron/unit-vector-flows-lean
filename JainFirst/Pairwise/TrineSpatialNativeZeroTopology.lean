module

public import JainFirst.Analysis.FredholmValueEstimate
public import JainFirst.Pairwise.TrineSpatialNativeReadoutTopology
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientOperator
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Compact-open inverse continuity on actual trine-strip zeros

Recover the value from the physical compact-open map, then use the actual
Fredholm linearization to recover the Banach topology on the zeros.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 125000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable (f₀ : C(Square, P)) (T : StripProductTransport (trineSpatialIndexedMap f₀))
  (hEdge : ∀ side s, f₀ (trineSpatialEdge side s) ∈ (trineArcBrane side).support)
  {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes f₀ T hEdge))
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "W" => StripW1p δ (trineSpatialPlanes f₀ T hEdge) 4
local notation "Values" => (Point →ᵇ Fibre)

/-- On a neighbourhood of the central strip, the original Banach topology
on the genuine completed zeros equals the topology read from their
actual compactified maps. -/
theorem exists_trineSpatialTube_isEmbedding_sectionMaps
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (g : Z × Fibre → Fibre →L[ℝ] Fibre) (f : Z × Fibre → Fibre)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 S.radius))
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 S.radius))
    (hδ : 0 ≤ δ) (hTube : S.compactTube = trineSpatialCompactTube f₀ T)
    (hmap : S.map 0 = f₀) (hbackground : background ∈ boundedCompositionDomain U)
    (hFredholm : (S.spatialLinearization background U hU g f hg hf).IsFredholm) :
    ∃ N : Set W, IsOpen N ∧ (0 : W) ∈ N ∧ N ⊆ S.region ∧
      IsEmbedding (fun b : {b : W // b ∈ N ∧ S.spatialSection background U hU g f hg hf b = 0} ↦
        S.map b.val) := by
  let : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
  let L : W →L[ℝ] StripLp (E := Fibre) 4 := S.spatialLinearization background U hU g f hg hf
  let B : Values → W →L[ℝ] StripLp (E := Fibre) 4 := S.spatialValueOperator background U hU g f hg hf
  obtain ⟨r, hr, _, hValue⟩ := exists_isEmbedding_value_on_small_zeroSet
    L S.fullBoundedValue hFredholm.isClosed_range hFredholm.finite_ker
    (S.fullBoundedValue_injective hδ).injOn B (ball (0 : Values) S.radius) isOpen_ball
    (mem_ball_self S.radius_pos)
    (S.contDiffOn_spatialValueOperator background U hU g f hg hf hbackground).continuousOn
    (S.spatialValueOperator_zero background U hU g f hg hf hbackground)
  obtain ⟨O, hO, hO₀, R, hR, hRead⟩ := exists_trineSpatialTube_continuous_readout f₀ T hEdge S hTube
  let N : Set W := (S.region ∩ S.map ⁻¹' O) ∩ S.fullBoundedValue ⁻¹' ball (0 : Values) r
  have hN : IsOpen N := (S.continuousOn_map.isOpen_inter_preimage S.region_isOpen hO).inter
    (isOpen_ball.preimage S.fullBoundedValue.continuous)
  have hO₀' : S.map (0 : W) ∈ O := hmap.symm ▸ hO₀
  have hN₀ : (0 : W) ∈ N :=
    ⟨⟨S.zero_mem_region, hO₀'⟩, by simpa only [mem_preimage, _root_.map_zero] using
      (mem_ball_self (x := (0 : Values)) hr)⟩
  refine ⟨N, hN, hN₀, fun _ h ↦ h.1.1, ?_⟩
  let SectionZero : Set W := {b | b ∈ N ∧ S.spatialSection background U hU g f hg hf b = 0}
  let ValueZero : Set W := {b | S.fullBoundedValue b ∈ ball (0 : Values) r ∧ B (S.fullBoundedValue b) b = 0}
  have hSub : SectionZero ⊆ ValueZero := by
    intro b hb
    exact ⟨hb.1.2, (S.spatialSection_eq_spatialValueOperator background U hU g f hg hf b).symm.trans hb.2⟩
  let physical (b : SectionZero) : O := ⟨S.map b.val, b.property.1.1.2⟩
  have hPhys : Continuous physical :=
    (S.continuousOn_map.comp_continuous continuous_subtype_val
      (fun b : SectionZero ↦ b.property.1.1.1)).subtype_mk
      (fun b : SectionZero ↦ b.property.1.1.2)
  have hRecover : R ∘ physical = fun b : SectionZero ↦ S.fullBoundedValue b.val := by
    funext b
    exact hRead b.val b.property.1.1.1 b.property.1.1.2
  have hEmbed : IsEmbedding (R ∘ physical) := hRecover.symm ▸
    hValue.comp (IsEmbedding.inclusion hSub)
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hPhys hR hEmbed)

end JainFirst.Pairwise.TrineAmbient
