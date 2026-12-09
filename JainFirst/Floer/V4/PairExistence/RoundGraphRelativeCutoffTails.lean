module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeHilbertPair
public import JainFirst.Floer.V4.PairExistence.SpatialRelativeWindow
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip

/-! Actual compact chord graphs give one window for the same physical cutoff. -/

public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Native.Slice.Block.F3 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {U : Set (Dart E → UnitSphere)}
  (A : RoundGraphRelativeHilbertPair G φ X Y U) (p : HilbertParameters)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "i" => sphereProductInclusion D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "R" => roundGraphHeightPairData G φ X Y
local notation "hσ" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)
local notation "L" Z => V2.decoratedLabels G Z
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}

/-- The unchanged Hamiltonian makes the original and selected chord
subtypes equivalent by the identical compact chord map. -/
def roundGraphRelativeHilbertPair_chordEquiv :
    HamiltonianChord R (L X) (L Y) ≃ HamiltonianChord (A.data p) (L X) (L Y) where
  toFun g := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    rw [A.sameHamiltonian p]
    exact g.property.2.2.2 t ht⟩
  invFun g := ⟨g.val, g.property.1, g.property.2.1, g.property.2.2.1, fun t ht ↦ by
    rw [← A.sameHamiltonian p]
    exact g.property.2.2.2 t ht⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem roundGraphRelativeHilbertPair_chordEquiv_val (g : HamiltonianChord R (L X) (L Y)) :
    (roundGraphRelativeHilbertPair_chordEquiv G φ A p g).val = g.val := by
  unfold roundGraphRelativeHilbertPair_chordEquiv
  rfl

/-- The same physical open neighborhood contains every fixed chord graph
and has the round operator for all Hilbert-family parameters. -/
theorem exists_roundGraphRelativeHilbertPair_frozenOpenChords
    (hInterior : ∀ g : HamiltonianChord R (L X) (L Y), g.val chordStart ∈ interior U) :
    ∃ N : Set (ℝ × Mₛ), IsOpen N ∧
      (∀ (g : HamiltonianChord R (L X) (L Y)) (t : ChordInterval), ((t : ℝ), g.val t) ∈ N) ∧
      ∀ q ∈ N, q ∉ chordFlowFreeTarget R U := by
  let f (q : ℝ × Mₛ) := chordFlow R q.1 0 q.2
  have hf : Continuous f := (chordFlow_contMDiff R hσ).continuous.comp
    ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  refine ⟨f ⁻¹' interior U, isOpen_interior.preimage hf, ?_, ?_⟩
  · intro g t
    change chordFlow R t 0 (g.val t) ∈ interior U
    rw [← chord_eq_flow R hσ g t, chordFlow_trans R hσ, chordFlow_self]
    exact hInterior g
  · intro q hq hFree
    exact hFree.2 (interior_subset hq)

/-- The actual zero displacement of the native tube is the full real-plane
reading of its own compactified center map. -/
theorem roundGraphSpatialTube_center_eq_stripMap
    (S : SpatialStripTube Iₛ (M := Mₛ) δ planes) :
    (fun w : Point ↦ S.tube (w, 0)) = Floer.stripMap (M := Mₛ) (SpatialStripTube.map S 0) := by
  funext w
  let q : ChordInterval × ChordInterval := (stripParameter w.1, chordParameter w.2)
  calc
    S.tube (w, 0) = S.compactTube (q, 0) := (S.compactTube_pullback w 0).symm
    _ = S.map 0 q := (S.map_zero q).symm
    _ = _ := rfl

/-- The physical cutoff vanishes on both actual longitudinal tails, uniformly
in the closed transverse interval. The chord endpoints are interior points
of the selected moving collars. -/
theorem exists_roundGraphRelativeHilbertPair_cutoffWindow
    {input output : HamiltonianChord (A.data p) (L X) (L Y)}
    (S : SpatialStripTube Iₛ (M := Mₛ) δ planes)
    (u : Strip (A.data p) input output)
    (hmap : SpatialStripTube.map S 0 = u.map)
    (hInterior : ∀ g : HamiltonianChord R (L X) (L Y), g.val chordStart ∈ interior U) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ w ∈ closedStrip, T ≤ |w.1| →
      A.cutoff (w.2, i (S.tube (w, 0))) = 0 := by
  obtain ⟨N, hN, hChords, hOff⟩ := exists_roundGraphRelativeHilbertPair_frozenOpenChords G φ hInterior
  have hChord (g : HamiltonianChord (A.data p) (L X) (L Y)) (t : ChordInterval) :
      ((t : ℝ), g.val t) ∈ N := hChords ((roundGraphRelativeHilbertPair_chordEquiv G φ A p).symm g) t
  have hEnd (t : ChordInterval) :
      ((t : ℝ), S.map 0 (chordStart, t)) ∈ N ∧ ((t : ℝ), S.map 0 (chordFinish, t)) ∈ N := by
    rw [hmap, u.atOutput, u.atInput]
    exact ⟨hChord output t, hChord input t⟩
  obtain ⟨T, r, hT, hr, hTail⟩ := exists_spatialStripTube_uniformEndWindow S hN hEnd
  refine ⟨T, hT, fun w hw hTw ↦ ?_⟩
  have h0 := hTail 0 S.zero_mem_region (by simpa using hr) w hw hTw
  have hCentre := congrFun (roundGraphSpatialTube_center_eq_stripMap S) w
  change S.tube (w, 0) = stripMap (S.map 0) w at hCentre
  rw [hCentre]
  by_contra hχ
  exact hOff _ h0 ((A.cutoff_support _).1 hχ)

end JainFirst.Floer.V4
