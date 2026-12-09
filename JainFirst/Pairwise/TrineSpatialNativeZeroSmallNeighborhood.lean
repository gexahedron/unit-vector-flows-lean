module

public import JainFirst.Pairwise.TrineSpatialNativeZeroTopology
import all JainFirst.NativeInterface.V2.Strips

/-!
# Physical closeness controls the full state of an actual zero

The Fredholm estimate makes the value readout an embedding on a small
value ball. The continuous physical readout then controls membership
in every prescribed state neighbourhood of the centre.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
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

/-- Every regional zero with sufficiently close actual physical map lies
in the prescribed native Banach neighbourhood of the centre. -/
theorem exists_trineSpatialTube_zero_mem_of_map_dist_lt
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (g : Z × Fibre → Fibre →L[ℝ] Fibre) (f : Z × Fibre → Fibre)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 S.radius))
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 S.radius))
    (hδ : 0 ≤ δ) (hTube : S.compactTube = trineSpatialCompactTube f₀ T)
    (hmap : S.map 0 = f₀) (hbackground : background ∈ boundedCompositionDomain U)
    (hFredholm : (S.spatialLinearization background U hU g f hg hf).IsFredholm)
    {N : Set W} (hN : N ∈ 𝓝 (0 : W)) :
    ∃ ε > (0 : ℝ), ∀ b ∈ S.region, S.spatialSection background U hU g f hg hf b = 0 →
      dist (S.map b) f₀ < ε → b ∈ N := by
  let : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
  let L : W →L[ℝ] StripLp (E := Fibre) 4 := S.spatialLinearization background U hU g f hg hf
  let B : Values → W →L[ℝ] StripLp (E := Fibre) 4 := S.spatialValueOperator background U hU g f hg hf
  let R₀ := S.fullBoundedValue
  obtain ⟨r, hr, _, hValue⟩ := exists_isEmbedding_value_on_small_zeroSet L R₀
    hFredholm.isClosed_range hFredholm.finite_ker (S.fullBoundedValue_injective hδ).injOn
    B (ball (0 : Values) S.radius) isOpen_ball (mem_ball_self S.radius_pos)
    (S.contDiffOn_spatialValueOperator background U hU g f hg hf hbackground).continuousOn
    (S.spatialValueOperator_zero background U hU g f hg hf hbackground)
  let Xzero : Set W := {b | R₀ b ∈ ball (0 : Values) r ∧ B (R₀ b) b = 0}
  let read (b : Xzero) : Values := R₀ b.val
  have hEmbed : IsEmbedding read := hValue
  let x₀ : Xzero := ⟨0, by simpa only [_root_.map_zero] using mem_ball_self (x := (0 : Values)) hr,
    _root_.map_zero _⟩
  have hSubN : (Subtype.val ⁻¹' N : Set Xzero) ∈ 𝓝 x₀ :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hN
  rw [hEmbed.isInducing.nhds_eq_comap x₀] at hSubN
  obtain ⟨V₀, hV₀, hIntoN⟩ := Filter.mem_comap.mp hSubN
  have hV₀' : V₀ ∈ 𝓝 (0 : Values) := by
    change V₀ ∈ 𝓝 (R₀ (0 : W)) at hV₀
    rwa [_root_.map_zero] at hV₀
  let good := ball (0 : Values) r ∩ V₀
  have hGood : good ∈ 𝓝 (0 : Values) := inter_mem (ball_mem_nhds _ hr) hV₀'
  obtain ⟨O, hO, huO, R, hR, hRead⟩ := exists_trineSpatialTube_continuous_readout f₀ T hEdge S hTube
  let m₀ : O := ⟨f₀, huO⟩
  have hmapO : S.map (0 : W) ∈ O := hmap.symm ▸ huO
  have hRead₀ : R m₀ = 0 := by
    have hEq : m₀ = ⟨S.map 0, hmapO⟩ := Subtype.ext hmap.symm
    rw [hEq, hRead 0 S.zero_mem_region hmapO, _root_.map_zero]
  have hV : R ⁻¹' good ∈ 𝓝 m₀ :=
    hR.continuousAt.preimage_mem_nhds (hRead₀.symm ▸ hGood)
  obtain ⟨ε₀, hε₀, hεO⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds huO)
  obtain ⟨ε₁, hε₁, hεR⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun b hb hz hnear ↦ ?_⟩
  have hmO : S.map b ∈ O := hεO (mem_ball.mpr (hnear.trans_le (min_le_left _ _)))
  let m : O := ⟨S.map b, hmO⟩
  have hm : m ∈ ball m₀ ε₁ := mem_ball.mpr (hnear.trans_le (min_le_right _ _))
  have hbGood : R₀ b ∈ good := by
    have h := hεR hm
    change R m ∈ good at h
    rwa [hRead b hb hmO] at h
  have hbB : B (R₀ b) b = 0 :=
    (S.spatialSection_eq_spatialValueOperator background U hU g f hg hf b).symm.trans hz
  let x : Xzero := ⟨b, hbGood.1, hbB⟩
  exact hIntoN (show read x ∈ V₀ from hbGood.2)

end JainFirst.Pairwise.TrineAmbient
