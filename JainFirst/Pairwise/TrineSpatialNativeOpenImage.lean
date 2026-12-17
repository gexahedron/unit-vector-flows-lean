module

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import JainFirst.Pairwise.TrineSpatialNativeZeroEmbedding
public import JainFirst.Pairwise.TrineSpatialNativeZeroSmallNeighborhood
public import JainFirst.Pairwise.TrineSpatialNativeZeroCriterion
public import JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
import all JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
import all JainFirst.Floer.Strip

/-! The genuine trine section zeros embed in the original native strip topology, onto a physical map ball. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
  {δ : ℝ} (S : SpatialStripTube I₃ (M := TrineProduct) δ
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))

local notation "planes" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "G" => trineSpatialResidualPrincipal u.map D
local notation "F" => trineSpatialResidualZeroth u.map D

/-- Every prescribed state neighborhood contains a zero chart whose actual
native image is precisely an open map ball about the central strip. -/
theorem exists_trineSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
    (hu : u.Nonstationary)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    (hmap : S.map 0 = u.map)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip, background w = trineSpatialResidualJetAt u.map T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (hFredholm : (S.spatialLinearization background U hU G F hG hF).IsFredholm)
    (N₀ : Set (StripW1p δ planes 4)) (hN₀ : IsOpen N₀) (hN₀₀ : 0 ∈ N₀)
    (hCover : ∃ ε > (0 : ℝ), ∀ w : Strip D input output,
      dist w.map u.map < ε → ∃ b : StripW1p δ planes 4,
        b ∈ S.region ∧ S.map b = w.map) :
    let W := StripW1p δ planes 4
    let sectionMap := S.spatialSection background U hU G F hG hF
    ∃ N : Set W, IsOpen N ∧ (0 : W) ∈ N ∧ N ⊆ N₀ ∩ S.region ∧
      ∃ ε > (0 : ℝ), ∃ r : {b : W // b ∈ N ∧ sectionMap b = 0} →
          {w : Strip D input output // w.Nonstationary},
        IsOpenEmbedding r ∧ range r = {w | dist w.val.map u.map < ε} ∧
          (∀ b, (r b).val.map = S.map b.val) ∧
          ∃ b, b.val = 0 ∧ (r b).val = u := by
  let W := StripW1p δ planes 4
  let J := G
  let rhs := F
  let sec := S.spatialSection background U hU J rhs hG hF
  obtain ⟨N₁, hN₁, hN₁₀, hSub₁, r₁, hEmb₁, hMap₁, _⟩ :=
    exists_trineSpatialSectionZero_nonstationary_embedding u T S hu hTube hmap hCert hγ hDecay a ha
      hδ background hJet U hU hG hF hbackground hFredholm
  let K := N₀ ∩ N₁
  have hK : IsOpen K := hN₀.inter hN₁
  have hK₀ : (0 : W) ∈ K := ⟨hN₀₀, hN₁₀⟩
  have hKR : K ⊆ S.region := fun _ h ↦ hSub₁ h.2
  obtain ⟨ε₁, hε₁, hState⟩ := exists_trineSpatialTube_zero_mem_of_map_dist_lt
    u.map T (trineSpatialStripEdges u) S background U hU J rhs hG hF hδ.le hTube hmap hbackground hFredholm (hK.mem_nhds hK₀)
  obtain ⟨ε₀, hε₀, hCover⟩ := hCover
  let ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  let N := K ∩ S.map ⁻¹' ball u.map ε
  have hN : IsOpen N := (S.continuousOn_map.mono hKR).isOpen_inter_preimage hK isOpen_ball
  have hN₀' : (0 : W) ∈ N := by
    refine ⟨hK₀, ?_⟩
    change S.map 0 ∈ ball u.map ε
    rw [hmap]
    exact mem_ball_self hε
  let Z : Set W := {b | b ∈ N ∧ sec b = 0}
  let Z₁ : Set W := {b | b ∈ N₁ ∧ sec b = 0}
  have hSub : Z ⊆ Z₁ := fun _ h ↦ ⟨h.1.1.2, h.2⟩
  let r := r₁ ∘ Set.inclusion hSub
  have hEmb : IsEmbedding r := hEmb₁.comp (IsEmbedding.inclusion hSub)
  have hMap (b : Z) : (r b).val.map = S.map b.val := hMap₁ (Set.inclusion hSub b)
  have hRange : range r = {w | dist w.val.map u.map < ε} := by
    ext w
    constructor
    · rintro ⟨b, rfl⟩
      change dist (r b).val.map u.map < ε
      rw [hMap b]
      exact mem_ball.mp b.property.1.2
    · intro hw
      change dist w.val.map u.map < ε at hw
      obtain ⟨b, hb, hbmap⟩ := hCover w.val (hw.trans_le (min_le_left _ _))
      have hz : sec b = 0 :=
        (trineSpatialSection_zero_iff_native_strip u T S hTube hmap hCert hγ hDecay a ha
          hδ background hJet U hU hG hF hbackground b hb).2
          ⟨w.val, hbmap.symm, fun w' hw' ↦
            NativeInterface.V2.SpatialStripTube.nativeStrip_map_injective (hw'.trans hbmap)⟩
      have hNear : S.map b ∈ ball u.map ε := by rw [hbmap]; exact mem_ball.mpr hw
      have hbK : b ∈ K := hState b hb hz ((mem_ball.mp hNear).trans_le (min_le_right _ _))
      let z : Z := ⟨b, ⟨hbK, hNear⟩, hz⟩
      exact ⟨z, Subtype.ext (NativeInterface.V2.SpatialStripTube.nativeStrip_map_injective
        ((hMap z).trans hbmap))⟩
  let eval (w : {w : Strip D input output // w.Nonstationary}) := w.val.map
  have hEval : Continuous eval := (continuous_induced_dom :
    Continuous (fun w : Strip D input output ↦ w.map)).comp continuous_subtype_val
  have hIm : IsOpen (range r) := hRange.symm ▸ isOpen_ball.preimage hEval
  refine ⟨N, hN, hN₀', fun _ h ↦ ⟨h.1.1, hKR h.1⟩, ε, hε, r, ⟨hEmb, hIm⟩, hRange, hMap, ?_⟩
  let z₀ : Z := ⟨0, hN₀', S.spatialSection_zero background U hU J rhs hG hF⟩
  exact ⟨z₀, rfl, NativeInterface.V2.SpatialStripTube.nativeStrip_map_injective ((hMap z₀).trans hmap)⟩

end JainFirst.Pairwise.TrineAmbient
