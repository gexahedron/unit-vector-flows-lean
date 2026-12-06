module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.PreglueSmooth
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.PreglueContinuous

/-!
# Audit of packages N3a and N3 (agent `n3`)

Enforced three-axiom guards for every public theorem of `NeckContinuity/PreglueSmooth.lean` (N3a) and
`NeckContinuity/PreglueContinuous.lean` (N3), and `example`s that the two frozen package Props
`LiteralPreglueJointlySmooth G φ` and `OriginalConstructionContinuous G φ` hold with no hypothesis.
-/

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

/-! ## N3a -/

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.contDiffOn_chordPreglueCoordinate_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.contDiffOn_chordPreglueCoordinate_neck

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.band_subset_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.band_subset_buffer

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.literalPreglueJointlySmooth_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.literalPreglueJointlySmooth_height

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.literalPreglueJointlySmooth_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.literalPreglueJointlySmooth_base

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.literalPreglueJointlySmooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.literalPreglueJointlySmooth

/-! ## N3 -/

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.isInducing_rawPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.isInducing_rawPoint

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.map_eq_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.map_eq_left

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.map_eq_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.map_eq_right

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.finiteStripParameter_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.finiteStripParameter_middle

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.originalConstructionContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.originalConstructionContinuous

/-! ## The frozen package Props hold with no hypothesis -/

/-- N3a: `LiteralPreglueJointlySmooth` holds for every graph and vertex labelling. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : LiteralPreglueJointlySmooth G φ :=
  literalPreglueJointlySmooth G φ

/-- N3: `OriginalConstructionContinuous` holds for every graph and vertex labelling. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : OriginalConstructionContinuous G φ :=
  originalConstructionContinuous G φ

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
