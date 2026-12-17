module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialZeroSmallNeighborhood
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialZeroEmbedding
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialZeroCriterion
import all JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-! The completed zero chart fills a literal open ball in the native strip topology. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Point" => (ℝ × ℝ)

variable (pair : Option V2.Label → Option V2.Label → StripData (I := sphereProductModel (Dart E))
    (sphereProductForm (Dart E)))
  (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (X Y : Option V2.Label)
  (input output : HamiltonianChord (I := sphereProductModel (Dart E)) (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y))
  (u : Strip (pair X Y) input output)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u

variable (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate
  (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d) (T.coords d).matrix)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include hH hRound hCert in
/-- Restricting inside a prescribed open state neighbourhood of zero gives
an open native embedding onto the exact preimage of a physical map ball. -/
theorem exists_roundGraphRelativeSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
    (hu : u.Nonstationary) {δ : ℝ} (hδ : 0 < δ)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u₀ T)
    (hmap : S.map 0 = u.map)
    (background : Point →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u₀ T w)
    (U : Set (RoundGraphSpatialJetFeatures E)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure)
      (U ×ˢ Metric.ball (0 : D → EuclideanSpace ℝ (Fin 2)) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure)
      (U ×ˢ Metric.ball (0 : D → EuclideanSpace ℝ (Fin 2)) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (hFredholm : (S.spatialLinearization background U hU
      (roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure)
      (roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure) hG hF).IsFredholm)
    (N₀ : Set (StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4))
    (hN₀ : IsOpen N₀) (hN₀₀ : 0 ∈ N₀)
    (hCover : ∃ ε > (0 : ℝ), ∀ w : Floer.Strip (pair X Y) input output,
      dist w.map u.map < ε →
      ∃ b : StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4,
        b ∈ S.region ∧ S.map b = w.map) :
    let W := StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4
    let sectionMap := S.spatialSection background U hU
      (roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure)
      (roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure) hG hF
    ∃ N : Set W, IsOpen N ∧ (0 : W) ∈ N ∧ N ⊆ N₀ ∩ S.region ∧
      ∃ ε > (0 : ℝ), ∃ r : {b : W // b ∈ N ∧ sectionMap b = 0} →
          {w : Floer.Strip (pair X Y) input output // w.Nonstationary},
        IsOpenEmbedding r ∧ range r = {w | dist w.val.map u.map < ε} ∧
          (∀ b, (r b).val.map = S.map b.val) ∧
          ∃ b, b.val = 0 ∧ (r b).val = u := by
  let W := StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4
  let J := roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure
  let F := roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure
  let sec := S.spatialSection background U hU J F hG hF
  obtain ⟨N₁, hN₁, hN₁₀, hSub₁, r₁, hEmb₁, hMap₁, _⟩ :=
    exists_roundGraphRelativeSpatialSectionZero_nonstationary_embedding G φ pair hH hRound
      X Y input output u T hCert hu hδ S hTube hmap background hJet U hU hG hF hbackground hFredholm
  let K := N₀ ∩ N₁
  have hK : IsOpen K := hN₀.inter hN₁
  have hK₀ : (0 : W) ∈ K := ⟨hN₀₀, hN₁₀⟩
  have hKR : K ⊆ S.region := fun _ h ↦ hSub₁ h.2
  obtain ⟨ε₁, hε₁, hState⟩ := exists_roundGraphSpatialTube_zero_mem_of_map_dist_lt
    G φ u₀ T S background U hU J F hG hF hδ.le hTube hmap hbackground hFredholm (hK.mem_nhds hK₀)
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
        (roundGraphRelative_spatialSection_zero_iff_native_strip G φ pair hH hRound
          X Y input output u T hCert hδ S hTube hmap background hJet U hU hG hF hbackground b hb).2
          ⟨w.val, hbmap.symm, fun w' hw' ↦
            NativeInterface.V2.SpatialStripTube.nativeStrip_map_injective (hw'.trans hbmap)⟩
      have hNear : S.map b ∈ ball u.map ε := by rw [hbmap]; exact mem_ball.mpr hw
      have hbK : b ∈ K := hState b hb hz ((mem_ball.mp hNear).trans_le (min_le_right _ _))
      let z : Z := ⟨b, ⟨hbK, hNear⟩, hz⟩
      exact ⟨z, Subtype.ext (NativeInterface.V2.SpatialStripTube.nativeStrip_map_injective
        ((hMap z).trans hbmap))⟩
  let eval (w : {w : Floer.Strip (pair X Y) input output // w.Nonstationary}) := w.val.map
  have hEval : Continuous eval := (continuous_induced_dom :
    Continuous (fun w : Floer.Strip (pair X Y) input output ↦ w.map)).comp continuous_subtype_val
  have hIm : IsOpen (range r) := hRange.symm ▸ isOpen_ball.preimage hEval
  refine ⟨N, hN, hN₀', fun _ h ↦ ⟨h.1.1, hKR h.1⟩, ε, hε, r, ⟨hEmb, hIm⟩, hRange, hMap, ?_⟩
  let z₀ : Z := ⟨0, hN₀', S.spatialSection_zero background U hU J F hG hF⟩
  exact ⟨z₀, rfl, NativeInterface.V2.SpatialStripTube.nativeStrip_map_injective ((hMap z₀).trans hmap)⟩

end JainFirst.Floer.V4
