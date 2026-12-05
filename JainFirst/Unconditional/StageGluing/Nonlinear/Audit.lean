module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Interfaces

/-!
# Audit of the nonlinear-remainder statement file

The three compiled assemblies use only the standard axioms, and the composite of the action with
the open frame action follows from the package statements with no further hypothesis. No package
statement is proved here; the action itself is proved in `Main.lean` and audited in
`MainAudit.lean`.
-/

namespace JainFirst.Unconditional.StageGluing.Nonlinear

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.framedRestoredPreglueExists_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms framedRestoredPreglueExists_of_packages

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.nonlinearEstimatesProperStage_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonlinearEstimatesProperStage_of_packages

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.nonlinearEstimatesProperStage_of_allPackages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonlinearEstimatesProperStage_of_allPackages

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (h₁ : UniformPreglueJets G φ) (h₂ : UniformFramedCoefficientSections G φ)
    (h₃ : FramedRemainderEstimate G φ) : NonlinearEstimatesProperStage G φ :=
  nonlinearEstimatesProperStage_of_allPackages G φ h₁ h₂ h₃

end JainFirst.Unconditional.StageGluing.Nonlinear
