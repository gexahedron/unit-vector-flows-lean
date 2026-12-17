module

public import JainFirst.Unconditional.CylindricalEndData.Escape.Neighbourhood
public import JainFirst.Unconditional.CylindricalEndData.Main

/-!
# A common collar that the nonstationary end strips escape (closing theorems of `esc`)

* `escapeNeighbourhood : EscapeNeighbourhood …` (item 1, `Neighbourhood.lean`), no hypothesis.
* `retainedEscapeCollar : RetainedEscapeCollar …` (item 2), no hypothesis: at the selected common height of
  `exists_height_smallCollar_endFamilies` (one invocation of the proved selector
  `exists_nativeCylindricalEnds_aligned_references`, with its `hEnd` and `hFinite`), the escape neighbourhood `N`
  of item 1 at that height, one collar `U ⊆ N` (package K, `smallCollars`) and one end family `Q` over `U` with
  `EndMembers` (`endPerturbations`); every member `Q.data p i`, every parameter `p` and every end index `i` (in
  particular the outgoing-image ends `(insert edge s, true)` and the stages `∅` and full) has `EndEscape` and
  `EndVisits`, and so does every other end family over `U` (`CollarEscapes`).

Order of the consult (022, "order of work", item 2): the collar is fixed inside the proved escape neighbourhood
first; the family is constructed over that collar afterwards.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Escape

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

/-- **Item 2 (`RetainedEscapeCollar`).** First the height and its escape neighbourhood, then a collar inside it,
then an end family over that collar. -/
theorem retainedEscapeCollar : RetainedEscapeCollar G φ edge hRef upper hUpper hR := by
  obtain ⟨a, hEnd, hFinite, hSmall⟩ :=
    exists_height_smallCollar_endFamilies G φ edge hRef upper hUpper hR
  obtain ⟨N, hN, hEsc⟩ := escapeNeighbourhood G φ edge hRef upper hUpper hR a hEnd hFinite
  obtain ⟨U, hUN, hU, Q, hQ⟩ := hSmall N hN
  have hCE := hEsc U hUN hU
  exact ⟨a, hEnd, hFinite, N, hN, hEsc, U, hUN, hU, hCE, Q, hQ, fun p i ↦ hCE Q p i⟩

end JainFirst.Unconditional.CylindricalEndData.Escape
