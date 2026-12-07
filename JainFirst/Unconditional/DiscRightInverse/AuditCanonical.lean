module

public import JainFirst.Unconditional.DiscRightInverse.Canonical

/-!
# Audit of `Canonical.lean` (lane `disc_right_inverse`)

* Enforced axiom guards (`#guard_msgs`) for EVERY public declaration of
  `JainFirst.Unconditional.DiscRightInverse.Canonical` (list generated from the environment: all its
  constants except private, auxiliary `_proof_` and compiler ones): only `propext`,
  `Classical.choice`, `Quot.sound`.
* `example`s: the summary isomorphism theorem and the fixed-chart carrier theorem with exactly their
  hypotheses.
-/

@[expose] public noncomputable section

open Function
open scoped ENNReal

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.DiscResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

/-! ## Axiom guards -/

/-- info: 'JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_reparametrization_fibreRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.DiscFaceChart.exists_reparametrization_fibreRepresentative

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.centre_eq_lowerBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.centre_eq_lowerBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.centre_eq_upperBasePoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.centre_eq_upperBasePoint

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.discEvaluation_injective_ker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.discEvaluation_injective_ker

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.finrank_ker_discOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.finrank_ker_discOperator

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.inverse_comp_matchedOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.inverse_comp_matchedOperator

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator_eq_nodal_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator_eq_nodal_matched

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matchedOperator_injective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matched_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.matched_bijective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.nodeEvaluation_canonical_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.nodeEvaluation_canonical_lower

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.nodeEvaluation_canonical_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.nodeEvaluation_canonical_upper

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.stripInverse_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalFaceInverse.stripInverse_eq

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.bound_feeds_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.bound_feeds_splice

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.feeds_nodal_splice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.feeds_nodal_splice

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_comp_matched_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.inverse_comp_matched_of_injective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.NodalInverseData.isomorphism_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.NodalInverseData.isomorphism_of_injective

/-- info: 'JainFirst.Unconditional.DiscRightInverse.canonicalStripExponentInst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.canonicalStripExponentInst

/-- info: 'JainFirst.Unconditional.DiscRightInverse.canonicalSubmoduleNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.canonicalSubmoduleNormedSpace

/-- info: 'JainFirst.Unconditional.DiscRightInverse.exists_fixed_charts_common_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.exists_fixed_charts_common_bound

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.matched_injective_of_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.matched_injective_of_leftInverse

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nodeEvaluation_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.nonempty_nodalInverseData_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.nonempty_nodalInverseData_iff

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_unique

/-! ## Statements -/

section Statements

local instance auditCanonicalSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

local instance auditCanonicalStripExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}

/-- The node-matched operator of every bundle is a bijection with two-sided inverse `R`. -/
example (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) (upper : Bool)
    (a : OrdinaryFaceFibre G φ P s z upper) (s₀ : ℝ)
    (N : NodalFaceInverse G φ P hw hs z upper a s₀) :
    Bijective N.matchedOperator ∧
      N.nodal.inverse.comp N.matchedOperator = ContinuousLinearMap.id ℝ _ :=
  ⟨N.matched_bijective.1, N.matched_bijective.2.2.1⟩

/-- Fixed charts, chosen before the nodes: no hypothesis beyond the member, the weight with
`StageWeight` and `s ≠ ∅`. -/
example (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) :
    ∃ chart : ∀ c : OrdinaryFaceCarrier P s,
        DiscFaceChart (faceBrane G φ s c.2.1) (potentialProductStructure (Dart E)) c.2.2
          discExponent,
      ∀ node : OrdinaryFaceCarrier P s → ℝ,
        ∃ (C : ℝ) (data : ∀ c : OrdinaryFaceCarrier P s,
            NodalFaceInverse G φ P hw hs c.1 c.2.1 c.2.2 (node c)),
          0 ≤ C ∧ ∀ c, (data c).disc = chart c ∧ (data c).nodal.bound ≤ C ∧
            (data c).inverseNorm ≤ C :=
  exists_fixed_charts_common_bound G φ P hw hs

end Statements

end JainFirst.Unconditional.DiscRightInverse
