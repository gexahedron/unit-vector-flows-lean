module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.Pairwise.GraphNativeCount
public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.NativeLabelEquiv

/-!
# The protected base stage of every ordinary-stage family

For every member `P` of `OrdinaryStageFamily G φ a F aL` the empty stage is, by the field `base`,
the literal vertex product `vertexProductStripData G φ (fun _ ↦ F.data aL)` of the selected local
datum. This module reads off, for the same `P`,

* `baseHamiltonian` (`joint--base-hamiltonian`): the premise `hH` of `GraphNativeCount.lean` with
  constant `c = 0`;
* `baseComplexStructure` (`joint--base-complex-structure`): the premise `hJ` of the same module;
* `baseNonempty` (`joint--base-nonempty`): the base chord carrier is nonempty, from the four
  constant local chords of the first-sphere height (`prescribedHeightChordEquiv`, valid for
  `0 < ε < π`, both fields of the class) and the product chord equivalence.

No regularity, finiteness or genericity is assumed.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryStage

open JainFirst.Floer JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- Node `joint--base-hamiltonian`: the base Hamiltonian of every member is the literal sum of the
reindexed local Hamiltonians, with constant `0`. -/
theorem baseHamiltonian : BaseHamiltonian G φ a F aL := by
  intro P t x
  rw [P.base, GraphCoefficients.vertexProductStripData_hamiltonian, zero_add]

/-- Node `joint--base-complex-structure`: the base complex structure of every member reads the
reindexed local structure on every vertex block. -/
theorem baseComplexStructure : BaseComplexStructure G φ a F aL := by
  intro P t x w v i
  rw [P.base]
  exact GraphCoefficients.vertexProductStripData_structure G φ (fun _ ↦ F.data aL) t x w v i

/-- The selected local datum has a chord between the literal native boundary labels: one of the
four constant chords of the first-sphere height (`0 < ε < π`). -/
theorem localNativeChord_nonempty (hε : 0 < ε) (hπ : ε < Real.pi) :
    Nonempty (HamiltonianChord (F.data aL) (NativeTorusWeights.nativeLabels false)
      (NativeTorusWeights.nativeLabels true)) :=
  ⟨TrineAmbient.nativeLabelChordEquiv
    (TrineAmbient.prescribedHeightChordEquiv (F.data aL) ε (F.height aL) hε hπ (false, false))⟩

/-- Node `joint--base-nonempty`: the empty-stage chord carrier of every member is nonempty. -/
theorem baseNonempty : BaseNonempty G φ a F aL := by
  intro P
  exact GraphCoefficients.nonempty_nativeBase_chords G φ (fun _ ↦ F.data aL) (P.data ∅)
    (baseHamiltonian G φ a F aL P)
    (fun _ ↦ localNativeChord_nonempty F aL P.local_pos P.local_lt_pi)

end JainFirst.Unconditional.OrdinaryStage
