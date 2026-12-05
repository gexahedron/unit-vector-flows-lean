module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Main

/-!
# Audit of packages O5 (`Onto/Base.lean`) and C4 (`Main.lean`)

One enforced axiom guard per public theorem of `Onto/Base.lean` and `Main.lean`, and `example`s showing that the
frozen statements `BaseSectionOnto`, `BasePairCorrection`, `StageCompletedCorrection` and
`StageCompletedCorrectionOrder` (`InterfacesBase.lean`) hold with no hypothesis.
-/

@[expose] public section

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.MainAudit

open JainFirst JainFirst.Floer JainFirst.Pairwise
open JainFirst.Unconditional.StageGluing.BaseCorrection

/-- Package O5, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : BaseSectionOnto G φ :=
  Onto.baseSectionOnto G φ

/-- Package C2, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : BasePairCorrection G φ :=
  basePairCorrection G φ

/-- The action, hypothesis form, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageCompletedCorrection G φ :=
  stageCompletedCorrection G φ

/-- The action, order-of-choices form, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageCompletedCorrectionOrder G φ :=
  stageCompletedCorrectionOrder G φ

end JainFirst.Unconditional.StageGluing.BaseCorrection.MainAudit

/-! ## `Onto/Base.lean` -/

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.hamiltonian_slice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.hamiltonian_slice_eq

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.spatialAmbientHeightField_baseHamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.spatialAmbientHeightField_baseHamiltonian

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.contDiffAt_roundSpatialAmbientStructure_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.contDiffAt_roundSpatialAmbientStructure_inclusion

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.baseSectionOnto_of_chartIndependence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.baseSectionOnto_of_chartIndependence

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.baseSectionOnto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.baseSectionOnto

/-! ## `Main.lean` -/

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrectionOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.stageCompletedCorrectionOrder

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.surjective_baseExteriorLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.surjective_baseExteriorLeft

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.surjective_baseExteriorRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.surjective_baseExteriorRight

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.baseRetainedRightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.baseRetainedRightInverse

/-- info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.basePairCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.basePairCorrection
