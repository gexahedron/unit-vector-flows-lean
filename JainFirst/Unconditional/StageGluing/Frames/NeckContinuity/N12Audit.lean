module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Unique
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Spliced
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Matrices

/-!
# Audit of packages N1, N2, N4 (agent `n12`)

* N1 `OriginalConstructionUnique` (`Unique.lean`), N2 `ExistsSplicedFormulaFamily` (`Spliced.lean`),
  N4 `SplicedMatricesContinuous` (`Matrices.lean`): the frozen Props of `Packages.lean` hold with no
  hypothesis (the `example`s below).
* One enforced three-axiom guard per public theorem of the three modules.
-/

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

/-! ## The frozen package Props hold with no hypothesis -/

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : OriginalConstructionUnique G φ :=
  originalConstructionUnique G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExistsSplicedFormulaFamily G φ :=
  existsSplicedFormulaFamily G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : SplicedMatricesContinuous G φ :=
  splicedMatricesContinuous G φ

/-! ## Axioms: N1 (`Unique.lean`) -/

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.exists_basePregluePacket_of_originalConstruction'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_basePregluePacket_of_originalConstruction'

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.basePregluePacket_map_eq'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms basePregluePacket_map_eq'

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.originalConstruction_map_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originalConstruction_map_unique

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.originalConstructionUnique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originalConstructionUnique

/-! ## Axioms: N2 (`Spliced.lean`) -/

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.existsSplicedFormulaFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsSplicedFormulaFamily

/-! ## Axioms: N4 (`Matrices.lean`) -/

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.continuous_straightened_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms continuous_straightened_family

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.splicedMatricesContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms splicedMatricesContinuous

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
