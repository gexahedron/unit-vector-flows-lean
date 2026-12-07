module

public import JainFirst.Unconditional.DiscAlignedPreglue.Geometry
public import JainFirst.Unconditional.DiscRightInverse.Disc
public import JainFirst.Unconditional.DiscClassSurgery.Uniform
import all JainFirst.Pairwise.NativeGraphBoundaryDiscCapWeights

/-!
# Original integral classes near the chart-aligned disc preglues

For every ordinary stage, including the empty stage, fix a native disc chart of
an original marked evaluation-fibre element. Native strips close to the literal
preglue built from that chart's representative have the original stationary
class plus the original fibre's labelled disc class. The scale and distance
thresholds are chosen before the boundary node.

The proof applies the geometric excision theorem to the SAME attached disc used
by `DiscFaceChart.alignedPreglue`. It does not replace this map by the earlier
`ordinaryPreglue`, whose separately chosen quotient representative need not be
the chart representative. No correction or smoothing existence is assumed or
asserted.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscAlignedPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue
  JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.DiscFaceIndex
  JainFirst.Unconditional.DiscRightInverse JainFirst.Unconditional.DiscClassSurgery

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
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "J₀" => potentialProductStructure (Dart E)

/-- At every ordinary lower face, all native strips sufficiently close to the
chart's own preglue have the stationary class plus the SAME original disc
class. The two positive thresholds work for every node, and the empty stage
is included. -/
theorem exists_ordinaryAlignedLowerSmoothing_class_nhd_uniform
    {s : Finset E} {z : mixedStageChord G (P.data s) s}
    {a : OrdinaryFaceFibre G φ P s z false} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : DiscFaceChart (faceBrane G φ s false) J₀ a q) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) z z,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) (c.alignedPreglue hω node hε p) < r) →
      g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
        PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) false a.1.val := by
  let B₀ := JainFirst.Pairwise.GraphCoefficients.capStageBrane G φ s false
  let B₁ := JainFirst.Pairwise.GraphCoefficients.capStageBrane G φ s true
  obtain ⟨hV₀, hB₀, hK₀, hL₀⟩ :=
    JainFirst.Pairwise.GraphCoefficients.capStageBrane_geometry G φ s false
  obtain ⟨hV₁, hB₁, hK₁, hL₁⟩ :=
    JainFirst.Pairwise.GraphCoefficients.capStageBrane_geometry G φ s true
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
  obtain ⟨ret⟩ := JainFirst.Pairwise.GraphCoefficients.exists_stageSquareNeighborhoodRetracts G φ s
  obtain ⟨ε₁, hε₁, r, hr, hclass⟩ :=
    exists_lowerDisc_class_nhd_uniform (IN := B₀.model) (j := B₀.embedding)
      ret hC₀ hC₁ hσ hV₀.2.1 hL₀ c.attachedDisc
      c.attachedDisc_ordinaryPhysicalHolomorphic
  refine ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦ ?_⟩
  have h := hclass node ε hε hεlt g hg
  rw [c.attachedDisc_class] at h
  exact h

/-- At every ordinary upper face, the SAME chart-aligned preglue gives the
stationary class plus the original stage-disc class. The thresholds are
uniform in the boundary node, including at the empty stage. -/
theorem exists_ordinaryAlignedUpperSmoothing_class_nhd_uniform
    {s : Finset E} {z : mixedStageChord G (P.data s) s}
    {a : OrdinaryFaceFibre G φ P s z true} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : DiscFaceChart (faceBrane G φ s true) J₀ a q) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) z z,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) (c.alignedPreglue hω node hε p) < r) →
      g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
        PolygonClass.disc (X := 𝔛) (stripLabels G.vertexConstraint (edgeStage s)) true a.1.val := by
  let B₀ := JainFirst.Pairwise.GraphCoefficients.capStageBrane G φ s false
  let B₁ := JainFirst.Pairwise.GraphCoefficients.capStageBrane G φ s true
  obtain ⟨hV₀, hB₀, hK₀, hL₀⟩ :=
    JainFirst.Pairwise.GraphCoefficients.capStageBrane_geometry G φ s false
  obtain ⟨hV₁, hB₁, hK₁, hL₁⟩ :=
    JainFirst.Pairwise.GraphCoefficients.capStageBrane_geometry G φ s true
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
  obtain ⟨ret⟩ := JainFirst.Pairwise.GraphCoefficients.exists_stageSquareNeighborhoodRetracts G φ s
  obtain ⟨ε₁, hε₁, r, hr, hclass⟩ :=
    exists_upperDisc_class_nhd_uniform (IN := B₁.model) (j := B₁.embedding)
      ret hC₀ hC₁ hσ hV₁.2.1 hL₁ c.attachedDisc
      c.attachedDisc_ordinaryPhysicalHolomorphic
  refine ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦ ?_⟩
  have h := hclass node ε hε hεlt g hg
  rw [c.attachedDisc_class] at h
  exact h

end JainFirst.Unconditional.DiscAlignedPreglue
