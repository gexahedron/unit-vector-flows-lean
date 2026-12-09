module

public import JainFirst.Unconditional.CylindricalEndData.Escape.Main

/-!
# Audit of `JainFirst/Unconditional/CylindricalEndData/Escape` (agent `esc`)

Enforced axiom checks for every public theorem of `Neighbourhood.lean` and `Main.lean`; examples showing that the
two statements of `Interfaces.lean` hold with no further hypothesis, and one example with content: at the retained
collar, every nonstationary strip of every member at an outgoing-image end, at the stage `∅` and at the full stage
has a point of the open strip whose time–target value lies in the permitted region, and an open nonempty set of
regular time-slice-injective points there.
-/

namespace JainFirst.Unconditional.CylindricalEndData.Escape.Audit

open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Escape

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Escape.endPair_nondegenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Escape.endPair_nondegenerate

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Escape.exists_endEscapeNeighbourhood_of_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Escape.exists_endEscapeNeighbourhood_of_hamiltonian

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Escape.endEscape_endVisits_of_straightened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Escape.endEscape_endVisits_of_straightened

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Escape.exists_endEscapeNeighbourhood_visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Escape.exists_endEscapeNeighbourhood_visits

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Escape.escapeNeighbourhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Escape.escapeNeighbourhood

/-- info: 'JainFirst.Unconditional.CylindricalEndData.Escape.retainedEscapeCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalEndData.Escape.retainedEscapeCollar

section Examples

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalOriginalEnds
open scoped Topology Manifold

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

example : EscapeNeighbourhood G φ edge hRef upper hUpper hR :=
  escapeNeighbourhood G φ edge hRef upper hUpper hR

example : RetainedEscapeCollar G φ edge hRef upper hUpper hR :=
  retainedEscapeCollar G φ edge hRef upper hUpper hR

/-- At one height, one collar and one end family with `EndMembers` over it: for every parameter `p` and every stage
`s`, every nonstationary strip of the member at the outgoing-image end `(insert edge s, true)`, at the stage
`(∅, false)` and at the full stage `(univ, false)` has a point `(s', t)`, `t ∈ (0, 1)`, whose time–target value lies
in the permitted region; and the member at `(insert edge s, true)` has the visits. -/
example : ∃ (a : Dart E → Vec3) (U : Set (Dart E → UnitSphere)) (Q : EndFamily hRef upper hUpper a U),
    EndMembers G φ edge hRef upper hUpper hR a U Q ∧
    ∀ (p : JainFirst.Analysis.HilbertParameters) (s : Finset E),
      (∀ i ∈ ({(insert edge s, true), (∅, false), (Finset.univ, false)} : Set (Finset E × Bool)),
        ∀ (input output : EndChord G edge hR (Q.data p i) i) (u : Strip (Q.data p i) input output),
          u.Nonstationary →
          ∃ z ∈ Floer.openStrip, (z.2, stripMap u.map z) ∈ endFreeRegion hRef upper hUpper a U) ∧
      EndVisits G edge hRef upper hUpper hR a U (Q.data p (insert edge s, true)) (insert edge s, true) := by
  obtain ⟨a, -, -, -, -, -, U, -, -, -, Q, hQ, h⟩ := retainedEscapeCollar G φ edge hRef upper hUpper hR
  exact ⟨a, U, Q, hQ, fun p s ↦ ⟨fun i _ ↦ (h p i).1, (h p (insert edge s, true)).2⟩⟩

end Examples

end JainFirst.Unconditional.CylindricalEndData.Escape.Audit
