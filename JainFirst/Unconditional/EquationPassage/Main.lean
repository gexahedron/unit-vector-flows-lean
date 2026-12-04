module

public import JainFirst.Unconditional.EquationPassage.Members

/-!
# Action `equation-convergence`: the statement holds for every member

`principalEquationPassage` proves `PrincipalEquationPassage` (`Interfaces.lean`) with no hypothesis:
for every member `P` of the ordinary-stage class the threshold is half the small-energy threshold of
`P` (`member_equationPassageAt`, `Members.lean`), and the windows are read through the translated
strips `(u m).longitudinalShift (c m)` of the same original strips.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- **Action `equation-convergence`.** For every member of the class, with the threshold `δ₀ / 2` of
its small-energy estimate: on every window without concentration, every locally uniform limit of the
same translated strips is a principal limit, and some subsequence has one. -/
theorem principalEquationPassage : PrincipalEquationPassage G φ a F aL := by
  intro P
  obtain ⟨δ, hδ, h⟩ := member_equationPassageAt G φ P
  refine ⟨δ, hδ, ?_⟩
  intro s x y u c Z hwin
  exact h s x y (fun m ↦ (u m).longitudinalShift (c m)) Z hwin

end JainFirst.Unconditional.EquationPassage
