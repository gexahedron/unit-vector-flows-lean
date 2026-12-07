module

public import JainFirst.Unconditional.DiscAlignedPreglue.Class
public import JainFirst.Unconditional.DiscFaceIndex.Main

/-!
# Retained full index of native smoothings of the aligned preglues

For a proper ordinary stage and its unchanged positive weight, genuine native
strips near the preglue of a fixed disc chart have retained full Fredholm index
two. The class theorem is re-applied to this exact representative and map;
the older smoothing predicate based on `ordinaryPreglue` is not used.

The scale and distance thresholds are uniform in the boundary node. This is
an index theorem for every supplied native strip in that neighbourhood, not
an existence theorem for a Floer correction.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscAlignedPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue
  JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.DiscFaceIndex
  JainFirst.Unconditional.DiscRightInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

local instance alignedIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "J₀" => potentialProductStructure (Dart E)

/-- Every genuine native smoothing of the SAME chart-aligned preglue has
retained full index two at each proper stage. The original member, weight,
face, representative and full chord are retained, and one pair of positive
thresholds works for every boundary node. -/
theorem exists_ordinaryAlignedSmoothing_index_nhd_uniform {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {z : mixedStageChord G (P.data s) s} {upper : Bool}
    {a : OrdinaryFaceFibre G φ P s z upper} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (c : DiscFaceChart (faceBrane G φ s upper) J₀ a q) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) z z,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) (c.alignedPreglue hω node hε p) < r) →
      (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2 := by
  cases upper
  · obtain ⟨ε₁, hε₁, r, hr, hclass⟩ :=
      exists_ordinaryAlignedLowerSmoothing_class_nhd_uniform G φ P c
    exact ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦
      lowerDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a g
        (hclass node ε hε hεlt g hg)⟩
  · obtain ⟨ε₁, hε₁, r, hr, hclass⟩ :=
      exists_ordinaryAlignedUpperSmoothing_class_nhd_uniform G φ P c
    exact ⟨ε₁, hε₁, r, hr, fun node ε hε hεlt g hg ↦
      upperDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a g
        (hclass node ε hε hεlt g hg)⟩

end JainFirst.Unconditional.DiscAlignedPreglue
