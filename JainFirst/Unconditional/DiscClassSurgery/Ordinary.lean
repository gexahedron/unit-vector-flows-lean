module

public import JainFirst.Unconditional.DiscClassSurgery.General
public import JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Unconditional.DiscFaceIndex.Interfaces
public import JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights
public import JainFirst.Pairwise.NativeGraphBreakRetracts
import all JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights

/-!
# The class of native strips close to an ordinary disc-face preglue (every stage)

**(C3)** For a member `P` of `OrdinaryStageFamily`, EVERY stage `s` (the empty stage included), a
chord `z` of `P.data s`, an element `a` of the original Maslov-two evaluation fibre on the vertex
brane at `z(0)` (`LowerFaceFibre`) or on the stage brane at `z(1)` (`UpperFaceFibre`), a node, and
native strips `g n : Strip (P.data s) z z` whose sup-distance on the compact square to the published
preglue `ordinaryPreglue a node (hε n)` tends to zero along scales `ε n → 0⁺`: eventually

    (g n).polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
        (stripLabels G.vertexConstraint (edgeStage s)) side a.1.val,

exactly the hypothesis of `selectedSection_index_eq_two_of_lowerClass` / `…_upperClass`
(`DiscFaceIndex/ClassIndexTwo.lean`, the Props `LowerDiscFaceClassIndexTwo`,
`UpperDiscFaceClassIndexTwo` of `DiscFaceIndex/Interfaces.lean`). Also the uniform neighbourhood
form. No hypothesis beyond the sequence data: the structural inputs of the excision theorem (the
neighbourhood retracts, compact branes, symplectic form, Lagrangian brane embeddings) are
discharged from `exists_stageSquareNeighborhoodRetracts` and `capStageBrane_geometry` as in
`Pairwise/NativeSelectedStageDiscConservation.lean`, and the holomorphicity for the frozen structure
from `ordinaryFibreDisc_physicalHolomorphic`.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscClassSurgery

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue
open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.DiscFaceIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

local notation "𝔛" => TopCat.of (Dart E → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

/-- **(C3), lower side, sequence form.** At every stage `s` (including `∅`), native strips uniformly
close to the ordinary lower preglue of `a` at scales tending to zero eventually have the class of
the stationary strip plus the class of the attached vertex disc. -/
theorem eventually_ordinaryLowerSmoothing_class (s : Finset E)
    (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (P.data s) z z)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ChordInterval × ChordInterval,
      dist ((g n).map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := false)
          a node (hε n) p) < η) :
    ∀ᶠ n in atTop, (g n).polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) false a.1.val := by
  let a' : OrdinaryFaceFibre G φ P s z false := a
  let B₀ := capStageBrane G φ s false
  let B₁ := capStageBrane G φ s true
  obtain ⟨hV₀, hB₀, hK₀, hL₀⟩ := capStageBrane_geometry G φ s false
  obtain ⟨hV₁, hB₁, hK₁, hL₁⟩ := capStageBrane_geometry G φ s true
  let : B₀.model.Boundaryless := hB₀
  let : B₁.model.Boundaryless := hB₁
  let : CompactSpace B₀.carrier := hK₀
  let : CompactSpace B₁.carrier := hK₁
  let : IsManifold B₀.model ∞ B₀.carrier := hV₀.1
  let : IsManifold B₁.model ∞ B₁.carrier := hV₁.1
  have hC₀ : IsCompact G.vertexConstraint := by
    rw [show G.vertexConstraint = range B₀.embedding from hL₀]
    exact isCompact_range hV₀.2.1.isEmbedding.continuous
  have hC₁ : IsCompact (edgeStage s) := by
    rw [show edgeStage s = range B₁.embedding from hL₁]
    exact isCompact_range hV₁.2.1.isEmbedding.continuous
  obtain ⟨ret⟩ := exists_stageSquareNeighborhoodRetracts G φ s
  have h := eventually_lowerDisc_class_of_close (IN := B₀.model) (j := B₀.embedding)
    ret hC₀ hC₁ hσ hV₀.2.1 hL₀ (fibreDisc a') (ordinaryFibreDisc_physicalHolomorphic a')
    node ε hε hε₀ g hclose
  filter_upwards [h] with n hn
  rw [fibreDisc_class a'] at hn
  exact hn

/-- **(C3), upper side, sequence form.** The same at the upper (stage-brane) face, every stage. -/
theorem eventually_ordinaryUpperSmoothing_class (s : Finset E)
    (z : mixedStageChord G (P.data s) s) (a : UpperFaceFibre G φ z) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (P.data s) z z)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ChordInterval × ChordInterval,
      dist ((g n).map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := true)
          a node (hε n) p) < η) :
    ∀ᶠ n in atTop, (g n).polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) true a.1.val := by
  let a' : OrdinaryFaceFibre G φ P s z true := a
  let B₀ := capStageBrane G φ s false
  let B₁ := capStageBrane G φ s true
  obtain ⟨hV₀, hB₀, hK₀, hL₀⟩ := capStageBrane_geometry G φ s false
  obtain ⟨hV₁, hB₁, hK₁, hL₁⟩ := capStageBrane_geometry G φ s true
  let : B₀.model.Boundaryless := hB₀
  let : B₁.model.Boundaryless := hB₁
  let : CompactSpace B₀.carrier := hK₀
  let : CompactSpace B₁.carrier := hK₁
  let : IsManifold B₀.model ∞ B₀.carrier := hV₀.1
  let : IsManifold B₁.model ∞ B₁.carrier := hV₁.1
  have hC₀ : IsCompact G.vertexConstraint := by
    rw [show G.vertexConstraint = range B₀.embedding from hL₀]
    exact isCompact_range hV₀.2.1.isEmbedding.continuous
  have hC₁ : IsCompact (edgeStage s) := by
    rw [show edgeStage s = range B₁.embedding from hL₁]
    exact isCompact_range hV₁.2.1.isEmbedding.continuous
  obtain ⟨ret⟩ := exists_stageSquareNeighborhoodRetracts G φ s
  have h := eventually_upperDisc_class_of_close (IN := B₁.model) (j := B₁.embedding)
    ret hC₀ hC₁ hσ hV₁.2.1 hL₁ (fibreDisc a') (ordinaryFibreDisc_physicalHolomorphic a')
    node ε hε hε₀ g hclose
  filter_upwards [h] with n hn
  rw [fibreDisc_class a'] at hn
  exact hn

/-- **(C3), lower side, neighbourhood form.** At every stage there are `ε₁, r > 0` such that every
native strip within `r` (sup-distance on the compact square) of the ordinary lower preglue at a
scale `ε < ε₁` has the class of the stationary strip plus the attached vertex disc. -/
theorem exists_ordinaryLowerSmoothing_class_nhd (s : Finset E)
    (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z) (node : ℝ) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) z z,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := false)
          a node hε p) < r) →
      g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
        PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) false a.1.val :=
  exists_uniform_of_sequential (fun g : Strip (P.data s) z z ↦ ⇑g.map)
    (fun _ hε ↦ ⇑(ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := false)
      a node hε))
    (fun g ↦ g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) false a.1.val)
    (fun ε hε hε₀ g hclose ↦
      eventually_ordinaryLowerSmoothing_class G φ P s z a node ε hε hε₀ g hclose)

/-- **(C3), upper side, neighbourhood form.** -/
theorem exists_ordinaryUpperSmoothing_class_nhd (s : Finset E)
    (z : mixedStageChord G (P.data s) s) (a : UpperFaceFibre G φ z) (node : ℝ) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) z z,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p)
        (ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := true)
          a node hε p) < r) →
      g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
        PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) true a.1.val :=
  exists_uniform_of_sequential (fun g : Strip (P.data s) z z ↦ ⇑g.map)
    (fun _ hε ↦ ⇑(ordinaryPreglue (G := G) (φ := φ) (P := P) (s := s) (x := z) (upper := true)
      a node hε))
    (fun g ↦ g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) true a.1.val)
    (fun ε hε hε₀ g hclose ↦
      eventually_ordinaryUpperSmoothing_class G φ P s z a node ε hε hε₀ g hclose)

end JainFirst.Unconditional.DiscClassSurgery
