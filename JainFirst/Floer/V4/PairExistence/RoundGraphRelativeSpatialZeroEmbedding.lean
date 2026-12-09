module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialZeroTopology
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialZeroRepresentation
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-! Compact-open embedding of the actual regional relative strip zeros. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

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
/-- Near a nonstationary reference with Fredholm linearization, the completed zero
set embeds in the literal native nonstationary strip space. -/
theorem exists_roundGraphRelativeSpatialSectionZero_nonstationary_embedding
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
      (roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure) hG hF).IsFredholm) :
    let W := StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4
    let sectionMap := S.spatialSection background U hU
      (roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure)
      (roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure) hG hF
    ∃ N : Set W, IsOpen N ∧ (0 : W) ∈ N ∧ N ⊆ S.region ∧
      ∃ r : {b : W // b ∈ N ∧ sectionMap b = 0} →
          {w : Floer.Strip (pair X Y) input output // w.Nonstationary},
        IsEmbedding r ∧ (∀ b, (r b).val.map = S.map b.val) ∧
          ∃ b, b.val = 0 ∧ (r b).val = u := by
  let W := StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4
  let J := roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure
  let F := roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure
  let sec := S.spatialSection background U hU J F hG hF
  obtain ⟨N₁, hN₁, h0₁, hSub₁, r₁, hCont₁, _, hMap₁, b₀, hb₀, hb₀u⟩ :=
    exists_roundGraphRelativeSpatialSectionZero_nonstationary_representation G φ pair hH hRound
      X Y input output u T hCert hu hδ S hTube hmap background hJet U hU hG hF hbackground
  obtain ⟨N₂, hN₂, h0₂, _, hEmb₂⟩ := exists_roundGraphSpatialTube_isEmbedding_sectionMaps
    G φ u₀ T S background U hU J F hG hF hδ.le hTube hmap hbackground hFredholm
  let N := N₁ ∩ N₂
  let Z : Set W := {b | b ∈ N ∧ sec b = 0}
  let Z₁ : Set W := {b | b ∈ N₁ ∧ sec b = 0}
  let Z₂ : Set W := {b | b ∈ N₂ ∧ sec b = 0}
  have h₁ : Z ⊆ Z₁ := fun _ h ↦ ⟨h.1.1, h.2⟩
  have h₂ : Z ⊆ Z₂ := fun _ h ↦ ⟨h.1.2, h.2⟩
  let R := r₁ ∘ Set.inclusion h₁
  let eval (w : {w : Floer.Strip (pair X Y) input output // w.Nonstationary}) := w.val.map
  have hEval : Continuous eval := by
    exact (continuous_induced_dom :
      Continuous (fun w : Floer.Strip (pair X Y) input output ↦ w.map)).comp continuous_subtype_val
  have hMap (b : Z) : eval (R b) = S.map b.val := hMap₁ (Set.inclusion h₁ b)
  have hComp : IsEmbedding (eval ∘ R) := by
    rw [show eval ∘ R = fun b : Z ↦ S.map b.val from funext hMap]
    exact hEmb₂.comp (IsEmbedding.inclusion h₂)
  have hCont : Continuous R := hCont₁.comp (IsEmbedding.inclusion h₁).continuous
  refine ⟨N, hN₁.inter hN₂, ⟨h0₁, h0₂⟩, fun _ h ↦ hSub₁ h.1, R,
    IsEmbedding.of_comp hCont hEval hComp, hMap, ?_⟩
  let b : Z := ⟨0, ⟨h0₁, h0₂⟩, hb₀ ▸ b₀.property.2⟩
  have hb : Set.inclusion h₁ b = b₀ := Subtype.ext hb₀.symm
  exact ⟨b, rfl, by simpa only [R, Function.comp_apply, hb] using hb₀u⟩

end JainFirst.Floer.V4
