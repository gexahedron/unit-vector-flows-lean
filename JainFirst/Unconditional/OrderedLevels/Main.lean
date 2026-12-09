module

public import JainFirst.Unconditional.OrderedLevels.Assembly
public import JainFirst.Unconditional.OrderedLevels.Nondegenerate
public import JainFirst.Unconditional.OrderedLevels.NoConcentration

/-!
# Ordered principal levels: the action `ordered-levels`

Blueprint action `ordered-levels` ("Order required ordinary principal levels"), statements in
`OrderedLevels/Interfaces.lean`. Everything is proved with no hypothesis beyond the binders of the Props:

* `memberOrderedLevels : MemberOrderedLevels G φ a F aL` — every member, every stage (the base stage included),
  every sequence of original strips with energy at most `B`: finitely many principal levels in full order on one
  subsequence, exhausting it, with their selected profiles and `N χ ≤ B`. From the assembly
  `memberOrderedLevels_of_parts` with package P1 (`stageNondegenerate`, `Nondegenerate.lean`) and package P2
  (`profileNoConcentration`, `NoConcentration.lean`); the assembly uses the general selected extraction on the
  literal stage pair, `chordFiniteness` (node `ordinary-stage-data--chord-finiteness`) and
  `principalEquationPassage` (node `equation-convergence`).
* `orderedSelectedProfiles : OrderedSelectedProfiles G φ a F aL` — the consumer export: for every weight `δ` with
  `StageWeight G φ P δ` and every retained index `k`, the energy bound of `degree-energy-bound`
  (`nativeSelectedStage_fixedIndex_uniform_energy_bound`) is chosen before the stage, chords and sequence, and the
  levels are given together with the same selected profiles (same `σ`, same centres, `Z i` the concentration set
  and `v i` the filled strip of profile `i`).
* `orderedPrincipalLevels : OrderedPrincipalLevels G φ a F aL` — the action, as the projection of the consumer
  export (forget the profiles).
-/

@[expose] public noncomputable section

open TauCeti

namespace JainFirst.Unconditional.OrderedLevels

open JainFirst.Floer JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- **General extraction for every member and every stage**, with no hypothesis. -/
theorem memberOrderedLevels : MemberOrderedLevels G φ a F aL :=
  memberOrderedLevels_of_parts G φ a F aL (stageNondegenerate G φ a F aL) (profileNoConcentration G)

/-- **Consumer export of `ordered-levels`**, with no hypothesis: the ordered principal levels of every
required fixed-index sequence together with their selected profiles. -/
theorem orderedSelectedProfiles : OrderedSelectedProfiles G φ a F aL :=
  orderedSelectedProfiles_of_member G φ a F aL (memberOrderedLevels G φ a F aL)

/-- **Action `ordered-levels`**, with no hypothesis. -/
theorem orderedPrincipalLevels : OrderedPrincipalLevels G φ a F aL :=
  orderedPrincipalLevels_of_selectedProfiles G φ a F aL (orderedSelectedProfiles G φ a F aL)

end JainFirst.Unconditional.OrderedLevels
