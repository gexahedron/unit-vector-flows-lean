module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Main
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Assembly

/-!
# Audit of package XD (`ExteriorModelsExist`, `ExteriorModelInverses`)

Enforced three-axiom checks for every public theorem of `Retained/Exterior/`, and `example`s
showing that the two frozen package statements of `Retained/Interfaces.lean` are proved with no
hypothesis, and that with them the action reduces to packages B and C1/C2 only.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.axes_eq_of_roundHamiltonian_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.axes_eq_of_roundHamiltonian_eq

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.retainedFrames_axes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.retainedFrames_axes_eq

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.exists_stageEnd_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.exists_stageEnd_geometry

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.exists_compactJetBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.exists_compactJetBackground

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.exists_completedPhysicalSection_with_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.exists_completedPhysicalSection_with_frame

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.surjective_linearization_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.surjective_linearization_transfer

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.surjective_exteriorLeft' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.surjective_exteriorLeft

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.surjective_exteriorRight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.surjective_exteriorRight

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.slice_norm_le_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.slice_norm_le_of_open

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.isFredholm_sectionDirectional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.isFredholm_sectionDirectional

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.exists_sectionDirectional_rightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Exterior.exists_sectionDirectional_rightInverse

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exteriorModelsExist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exteriorModelsExist

/-- info: 'JainFirst.Unconditional.StageGluing.RightInverse.Retained.exteriorModelInverses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exteriorModelInverses

/-- Package X, exactly the frozen statement, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExteriorModelsExist G φ :=
  exteriorModelsExist G φ

/-- Package D, exactly the frozen statement, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExteriorModelInverses G φ :=
  exteriorModelInverses G φ

/-- With XD proved, the action needs only packages B and C2 (`retainedUniformRightInverse_of_packages`). -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hB : ExteriorComparison G φ)
    (hC : MiddleComparison G φ) : RetainedUniformRightInverse G φ :=
  retainedUniformRightInverse_of_packages G φ (exteriorModelsExist G φ)
    (exteriorModelInverses G φ) hB hC

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
