module

public import JainFirst.Unconditional.DiscAlignedPreglue.Index
public import JainFirst.Unconditional.DiscResidual.Faces

/-!
# One index neighbourhood for the complete aligned face carrier

An arbitrary disc-chart family is fixed once over the complete finite carrier
of a proper ordinary stage: every full chord, both boundary sides and every
original Maslov-two evaluation-fibre element. One positive scale threshold and
one positive sup-distance threshold then work for all those faces and for every
boundary node. Neither the charts nor their representatives are selected again.

Finiteness is derived from the original carrier theorem. The positive lower
bounds below also exist for an empty carrier, so there is no nonemptiness
hypothesis and no chosen face is needed.

The conclusion concerns the retained full index of every supplied native strip
in the stated neighbourhood. It does not construct a strip or assert a uniform
right inverse for the inserted operators.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscAlignedPreglue

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue
  JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.DiscRightInverse
  JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

local instance alignedUniformIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Positive finite families have a common positive lower bound, including
the empty family. Boundedness of the reciprocals avoids choosing a member. -/
private theorem finite_positive_lower_bound {ι : Type*} [Finite ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > (0 : ℝ), ∀ i, r ≤ f i := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i ↦ 1 / f i).bddAbove
  have hden : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨1 / max M 1, one_div_pos.mpr hden, fun i ↦ ?_⟩
  exact (one_div_le hden (hf i)).2 ((hM ⟨i, rfl⟩).trans (le_max_left M 1))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local notation "J₀" => potentialProductStructure (Dart E)

/-- Once a chart is fixed at every face, one pair of positive thresholds
works simultaneously for the COMPLETE finite carrier and for every node.
Every sufficiently close genuine native strip has retained full index two
at the unchanged ordinary datum and original weight. -/
theorem exists_common_ordinaryAlignedSmoothing_index_nhd {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (chart : ∀ b : OrdinaryFaceCarrier P s,
      DiscFaceChart (faceBrane G φ s b.2.1) J₀ b.2.2 q) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ b : OrdinaryFaceCarrier P s,
      ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) b.1 b.1,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) ((chart b).alignedPreglue hω node hε p) < r) →
      (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2 := by
  have := finite_ordinaryFaceCarrier (P := P) s
  have hex := fun b : OrdinaryFaceCarrier P s ↦
    exists_ordinaryAlignedSmoothing_index_nhd_uniform G φ hw hs (chart b)
  choose scale hscale radius hradius hindex using hex
  obtain ⟨ε₁, hε₁, hsmall⟩ := finite_positive_lower_bound scale hscale
  obtain ⟨r, hr, hclose⟩ := finite_positive_lower_bound radius hradius
  refine ⟨ε₁, hε₁, r, hr, fun b node ε hε hεlt g hg ↦ ?_⟩
  exact hindex b node ε hε (hεlt.trans_le (hsmall b)) g
    (fun p ↦ (hg p).trans_le (hclose b))

end JainFirst.Unconditional.DiscAlignedPreglue
