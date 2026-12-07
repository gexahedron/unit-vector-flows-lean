module

public import JainFirst.Unconditional.DiscAlignedPreglue.Residual
public import JainFirst.Unconditional.DiscRightInverse.Canonical

/-!
# One initial disc choice for the physical preglue and the nodal inverse

Every original ordinary-stage face receives one actual marked analytic chart.  This choice is
made before the strip weight, node assignments and insertion scales.  The physical preglue uses
the literal centre of that chart.  On every proper stage, the existing nodal construction gives
the inverse on precisely this same chart, at the retained original strip weight and node.

The common inverse bound below is chosen AFTER an assignment of node positions.  It bounds the
whole finite face carrier for that assignment.  It is not a scale-dependent inverse for the
preglued operator, nor a bound uniform over arbitrary node assignments.  Those analytic gluing
obligations remain separate.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Unconditional.DiscAlignedPreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise NativeDiscFacePreglue
open OrdinaryStage SelectedWeight DiscRightInverse DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance selectedAlignedExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

local notation "J₀" => potentialProductStructure (Dart E)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-- Choose the actual chart once for each original face, including every empty-stage face.
Neither a strip weight, a node position nor an insertion scale is an argument of this choice. -/
def selectedChart (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (face : OrdinaryFaceCarrier P s) :
    DiscFaceChart (faceBrane G φ s face.2.1) J₀ face.2.2 discExponent :=
  Classical.choice (nonempty_discFaceChart_face G φ P s face.1 face.2.1 face.2.2
    (q := 4) (by norm_num))

/-- The actual native-square preglue at the SAME initially selected analytic representative. -/
def selectedPreglue (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (face : OrdinaryFaceCarrier P s) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, Dart E → UnitSphere) :=
  (selectedChart G φ P s face).alignedPreglue hω node hε

/-- The defining physical equality records the common choice used downstream. -/
theorem selectedPreglue_eq (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (face : OrdinaryFaceCarrier P s) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    selectedPreglue G φ P s face node hε =
      compactifiedMap hω (selectedChart G φ P s face).attachedDisc node hε := rfl

/-- One constant controls the actual residual on the complete original carrier, chosen before
the node, scale and weight.  No stage is removed and no chart is reselected. -/
theorem exists_selectedResidualControl (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E) :
    ∃ C : ℝ, ∀ face : OrdinaryFaceCarrier P s,
      ResidualControl (P.data s) face.2.1
        (fun node _ hε ↦ selectedPreglue G φ P s face node hε) C :=
  exists_common_ordinary_alignedResidualControl (selectedChart G φ P s)

/-- For every prescribed node assignment at a proper stage, construct the actual nodal inverse
on the SAME initially selected charts.  One bound serves the full original finite face carrier;
the associated preglue is literally the same physical family at every positive scale. -/
theorem exists_selectedNodalInverse (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (node : OrdinaryFaceCarrier P s → ℝ) :
    ∃ (C : ℝ) (data : ∀ face : OrdinaryFaceCarrier P s,
        NodalFaceInverse G φ P hw hs face.1 face.2.1 face.2.2 (node face)),
      0 ≤ C ∧ ∀ face,
        (data face).disc = selectedChart G φ P s face ∧
        (data face).nodal.bound ≤ C ∧ (data face).inverseNorm ≤ C ∧
        ∀ (ε : ℝ) (hε : 0 < ε),
          (data face).disc.alignedPreglue hω (node face) hε =
            selectedPreglue G φ P s face (node face) hε := by
  have := finite_ordinaryFaceCarrier (P := P) s
  have hex : ∀ face : OrdinaryFaceCarrier P s,
      ∃ N : NodalFaceInverse G φ P hw hs face.1 face.2.1 face.2.2 (node face),
        N.disc = selectedChart G φ P s face :=
    fun face ↦ DiscFaceChart.exists_nodalFaceInverse G φ P hw hs
      face.1 face.2.1 face.2.2 (node face) (selectedChart G φ P s face)
  choose data hdata using hex
  obtain ⟨M, hM⟩ := (Set.finite_range fun face ↦ (data face).nodal.bound).bddAbove
  refine ⟨max M 0, data, le_max_right M 0, fun face ↦ ?_⟩
  have hb : (data face).nodal.bound ≤ max M 0 :=
    (hM ⟨face, rfl⟩).trans (le_max_left M 0)
  refine ⟨hdata face, hb, (data face).nodal.inverseNorm_le_bound.trans hb, ?_⟩
  intro ε hε
  change (data face).disc.alignedPreglue hω (node face) hε =
    (selectedChart G φ P s face).alignedPreglue hω (node face) hε
  rw [hdata face]

end JainFirst.Unconditional.DiscAlignedPreglue
