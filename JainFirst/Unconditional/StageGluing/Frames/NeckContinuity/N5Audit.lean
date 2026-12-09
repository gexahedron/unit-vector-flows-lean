module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.FixedJets
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Jets
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Spliced
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Assembly

/-!
# Audit of packages N5a and N5 (agent `n5`)

* N5a `FixedJetTranslationContinuous` (`FixedJets.lean`) and N5 `SplicedJetsContinuous`
  (`Jets.lean`): the frozen Props of `Packages.lean` hold with no hypothesis (the `example`s below).
  N5 discharges N3a (`literalPreglueJointlySmooth`), N3 (`originalConstructionContinuous`) and N4
  (`splicedMatricesContinuous`) inside its proof; it carries no package hypothesis.
* With N2 (`existsSplicedFormulaFamily`) and the N6 assembly (`existsNeckContinuousRetainedFrames_of_packages`)
  the frozen existence statement `ExistsNeckContinuousRetainedFrames G φ` holds with no hypothesis.
* One enforced three-axiom guard per public theorem of the two modules.
-/

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

/-! ## The frozen package Props hold with no hypothesis -/

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : FixedJetTranslationContinuous G φ :=
  fixedJetTranslationContinuous G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : SplicedJetsContinuous G φ :=
  splicedJetsContinuous G φ

/-- The campaign's existence statement, from N2, N3, N4, N5 and the N6 assembly. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExistsNeckContinuousRetainedFrames G φ :=
  existsNeckContinuousRetainedFrames_of_packages G φ (existsSplicedFormulaFamily G φ)
    (originalConstructionContinuous G φ) (splicedMatricesContinuous G φ) (splicedJetsContinuous G φ)

/-! ## Axioms: N5a (`FixedJets.lean`) -/

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.exists_translation_dist_le_of_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_translation_dist_le_of_tails

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.stripMap_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripMap_tails

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.jet_translation_of_derivativeTails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jet_translation_of_derivativeTails

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.exists_jet_bound_of_derivativeTails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_jet_bound_of_derivativeTails

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.jetDerivativeTails_of_raw_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetDerivativeTails_of_raw_tails

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.jetDerivativeTails_of_chart_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetDerivativeTails_of_chart_tails

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.fixedStrip_jetDerivativeTails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedStrip_jetDerivativeTails

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.exists_fixedJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_fixedJet_bound

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.fixedJetTranslationContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedJetTranslationContinuous

/-! ## Axioms: N5 (`Jets.lean`) -/

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.alignFeatureCLM_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms alignFeatureCLM_apply

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.norm_alignFeature_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_alignFeature_sub_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.norm_alignJet_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_alignJet_sub_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.jetAt_eq_alignJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetAt_eq_alignJet

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.eventually_norm_alignJet_sub_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_norm_alignJet_sub_lt

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.uniqueDiffOn_ray_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniqueDiffOn_ray_band

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.jetAt_eq_jointJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jetAt_eq_jointJet

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.eventually_dist_jointJet_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eventually_dist_jointJet_lt

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.stripParameter_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stripParameter_zero

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.chordParameter_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chordParameter_half

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.jointFeature_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jointFeature_spec

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.splicedJetsContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms splicedJetsContinuous

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
