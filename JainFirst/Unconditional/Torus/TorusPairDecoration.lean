module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The four selected torus pairs are one pair

The universal torus `none` and the critical torus `some .torus` have the same support
`cliffordTorus (Dart E)`. The selected height pair `V4.roundGraphHeightPairData G φ X Y` reads
its labels only through `V2.decoration`, so on the four torus pairs it is literally one strip
datum: same height axes, same Hamiltonian, same `J₀`, hence the same chord type. This is the
fact behind requirement R0/R1 of `research/agents/gate7/REQUIREMENTS_ON_D.md`; it identifies the
mixed chords `none → some .torus` with the source chords `some .torus → some .torus` and with the
universal-torus self chords, shared by M2 and M4.
-/

public noncomputable section

open JainFirst.Floer

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [Fintype V] in
/-- The two decorations of the torus label have the same support. -/
theorem decoratedLabels_none_eq_torus :
    V2.decoratedLabels G none = V2.decoratedLabels G (some .torus) := by
  rfl

/-- The selected height axes agree on the four torus pairs (here: with the universal self
pair). -/
theorem roundGraphHeightAxes_torus_eq :
    V4.roundGraphHeightAxes G φ none (some .torus) = V4.roundGraphHeightAxes G φ none none ∧
      V4.roundGraphHeightAxes G φ (some .torus) none = V4.roundGraphHeightAxes G φ none none ∧
      V4.roundGraphHeightAxes G φ (some .torus) (some .torus) =
        V4.roundGraphHeightAxes G φ none none :=
  ⟨rfl, rfl, rfl⟩

/-- The selected height pair is one and the same strip datum on the four torus pairs. -/
theorem roundGraphHeightPairData_torus_eq :
    V4.roundGraphHeightPairData G φ none (some .torus) = V4.roundGraphHeightPairData G φ none none ∧
      V4.roundGraphHeightPairData G φ (some .torus) none =
        V4.roundGraphHeightPairData G φ none none ∧
      V4.roundGraphHeightPairData G φ (some .torus) (some .torus) =
        V4.roundGraphHeightPairData G φ none none :=
  ⟨rfl, rfl, rfl⟩

/-- Membership form: any two torus label pairs carry the same selected strip datum. -/
theorem roundGraphHeightPairData_eq_of_torus {X Y X' Y' : Option V2.Label}
    (hX : X = none ∨ X = some .torus) (hY : Y = none ∨ Y = some .torus)
    (hX' : X' = none ∨ X' = some .torus) (hY' : Y' = none ∨ Y' = some .torus) :
    V4.roundGraphHeightPairData G φ X Y = V4.roundGraphHeightPairData G φ X' Y' := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;>
    rcases hX' with rfl | rfl <;> rcases hY' with rfl | rfl <;> rfl

/-- Consequently the four torus chord types coincide literally (same strip datum, same
boundary supports). -/
theorem torusChord_type_eq {X Y : Option V2.Label}
    (hX : X = none ∨ X = some .torus) (hY : Y = none ∨ Y = some .torus) :
    HamiltonianChord (V4.roundGraphHeightPairData G φ X Y) (V2.decoratedLabels G X)
        (V2.decoratedLabels G Y) =
      HamiltonianChord (V4.roundGraphHeightPairData G φ none none) (V2.decoratedLabels G none)
        (V2.decoratedLabels G none) := by
  rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> rfl

end JainFirst.Unconditional.Torus
