module

public import JainFirst.Unconditional.DiscAlignedPreglue.Selection
public import JainFirst.Unconditional.DiscAlignedPreglue.UniformIndex
public import JainFirst.Unconditional.DiscAlignedPreglue.UniformNodal

/-!
# Consumer checks for the original selected aligned-disc family

These are applications of the implementation at its original consumer types,
not copies of the geometric or finite-carrier proofs. The actual selected
preglue, original face carrier and retained strip derivative appear in the
conclusions. Compilation of this file is separate from the implementation
and exhaustive-origin audit.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscAlignedPreglue.Referee

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise JainFirst.NativeDiscFacePreglue
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.DiscRightInverse
  JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

local instance consumerExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-- The selected base-stage family has the actual residual estimate without
a proper-stage hypothesis, a strip-weight input or a replacement face carrier. -/
theorem selected_base_residual :
    ∃ C : ℝ, ∀ face : OrdinaryFaceCarrier P ∅,
      ResidualControl (P.data ∅) face.2.1
        (fun node _ hε ↦ selectedPreglue G φ P ∅ face node hε) C :=
  exists_selectedResidualControl G φ P ∅

/-- One residual constant is fixed BEFORE arbitrary node assignments. The
actual nodal inverses then retain the initially selected chart, and that
chart's preglue agrees with the selected physical map at EVERY node and scale.
The inverse norm bound is still chosen after each node assignment. -/
theorem selected_residual_and_original_nodal_chart {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) :
    ∃ C_residual : ℝ, ∀ node : OrdinaryFaceCarrier P s → ℝ,
      ∃ (C_inverse : ℝ) (data : ∀ face : OrdinaryFaceCarrier P s,
        NodalFaceInverse G φ P hw hs face.1 face.2.1 face.2.2 (node face)),
      0 ≤ C_inverse ∧ ∀ face,
        (data face).disc = selectedChart G φ P s face ∧
        ResidualControl (P.data s) face.2.1
          (fun node' _ hε ↦ (data face).disc.alignedPreglue hω node' hε) C_residual ∧
        (data face).inverseNorm ≤ C_inverse ∧
        ∀ (node' ε : ℝ) (hε : 0 < ε),
          (data face).disc.alignedPreglue hω node' hε =
            selectedPreglue G φ P s face node' hε := by
  obtain ⟨C_residual, hresidual⟩ := exists_selectedResidualControl G φ P s
  refine ⟨C_residual, fun node ↦ ?_⟩
  obtain ⟨C_inverse, data, hC, hdata⟩ := exists_selectedNodalInverse G φ P hw hs node
  refine ⟨C_inverse, data, hC, fun face ↦ ?_⟩
  have hchart := (hdata face).1
  refine ⟨hchart, ?_, (hdata face).2.2.1, ?_⟩
  · rw [hchart]
    exact hresidual face
  · intro node' ε hε
    rw [hchart]
    rfl

/-- The once-selected physical family itself has one positive scale/distance
neighbourhood for the full original carrier and all nodes. The conclusion is
the retained derivative's full index, with no supplied class or index premise. -/
theorem selectedPreglue_common_index_two {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ face : OrdinaryFaceCarrier P s,
      ∀ (node ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (P.data s) face.1 face.1,
      (∀ p : ChordInterval × ChordInterval,
        dist (g.map p) (selectedPreglue G φ P s face node hε p) < r) →
      (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2 :=
  exists_common_ordinaryAlignedSmoothing_index_nhd G φ hw hs (selectedChart G φ P s)

/-- Both constants precede EVERY assignment of longitudinal nodes. At those
nodes the retained operators have actual matched right inverses with the
common bound, while their retained discs have the same residual estimate
and generate the original selected physical family at every node and scale.
The inverse equation is for each face's assigned node, in its original norms. -/
theorem selected_residual_and_original_nodal_chart_uniform_node {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) :
    ∃ C_residual C_inverse : ℝ, 0 ≤ C_inverse ∧
      ∀ node : OrdinaryFaceCarrier P s → ℝ,
      ∃ data : ∀ face : OrdinaryFaceCarrier P s,
        NodalFaceInverse G φ P hw hs face.1 face.2.1 face.2.2 (node face),
      ∀ face,
        (data face).disc = selectedChart G φ P s face ∧
        ResidualControl (P.data s) face.2.1
          (fun node' _ hε ↦ (data face).disc.alignedPreglue hω node' hε) C_residual ∧
        (data face).matchedOperator.comp (data face).inverse =
          ContinuousLinearMap.id ℝ _ ∧
        (data face).nodal.bound ≤ C_inverse ∧
        (data face).inverseNorm ≤ C_inverse ∧
        ∀ (node' ε : ℝ) (hε : 0 < ε),
          (data face).disc.alignedPreglue hω node' hε =
            selectedPreglue G φ P s face node' hε := by
  obtain ⟨C_residual, hresidual⟩ := exists_selectedResidualControl G φ P s
  obtain ⟨C_inverse, hC, hfamily⟩ :=
    exists_selectedNodalInverse_uniform_node G φ P hw hs
  refine ⟨C_residual, C_inverse, hC, fun node ↦ ?_⟩
  obtain ⟨data, hdata⟩ := hfamily node
  refine ⟨data, fun face ↦ ?_⟩
  have hchart := (hdata face).1
  refine ⟨hchart, ?_, (data face).matchedOperator_comp_inverse,
    (hdata face).2.1, (hdata face).2.2.1, (hdata face).2.2.2⟩
  rw [hchart]
  exact hresidual face

end JainFirst.Unconditional.DiscAlignedPreglue.Referee
