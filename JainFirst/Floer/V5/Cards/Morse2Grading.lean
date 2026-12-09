module

public import JainFirst.Floer.V5.Cards.MorseMinimum
import all JainFirst.Floer.V5.Geometry

/-!
# Choosing the actual Morse grading

The degree is a coordinate of `HybridFloerGeometry`, independent of its Morse and polygon
data. This module chooses the Morse index modulo two on every same-support generator,
including the pair of different torus decorations. Degrees at transverse intersections
are retained. The resulting geometry satisfies `MorseGrading` without an additional
grading hypothesis. Compatibility of intersection degrees with the native index theorem
remains a separate obligation.
-/

public noncomputable section

open TauCeti
open scoped Manifold

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)

/-- Set same-support degrees to the actual Morse index and retain all intersection degrees. -/
@[expose]
def HybridFloerGeometry.withMorseGrading : HybridFloerGeometry G g :=
  { D with
    degree := fun X Y a ↦ match a with
      | .inl p =>
        (manifoldMorseIndex (braneModel V E (V2.decoration X))
          (D.morse.function _) p.val.val : ZMod 2)
      | .inr p => D.degree X Y (.inr p) }

/-- Choosing the degree coordinate discharges the precise same-support grading predicate. -/
theorem morseGrading_withMorseGrading : MorseGrading D.withMorseGrading := by
  intro X Y p h
  rfl

/-- The grading choice preserves the literal degree of each transverse intersection. -/
@[simp]
theorem withMorseGrading_degree_inr (X Y : Option V2.Label)
    (p : {_p : ↥(decoratedLabels G g X ∩ decoratedLabels G g Y) //
      V2.decoration X ≠ V2.decoration Y}) :
    D.withMorseGrading.degree X Y (.inr p) = D.degree X Y (.inr p) := by
  rfl

/-- A geometry whose Morse degrees are already correct is unchanged by the grading choice. -/
theorem withMorseGrading_eq_self (hD : MorseGrading D) : D.withMorseGrading = D := by
  have hdegree : D.withMorseGrading.degree = D.degree := by
    funext X Y a
    cases a with
    | inl p => exact (hD X Y p.val p.property).symm
    | inr p => rfl
  cases D
  unfold HybridFloerGeometry.withMorseGrading
  congr 1

/-- The literal minimum generator is even for the constructed grading, on every decoration. -/
theorem minimumGenerator_degree_withMorseGrading (hm : MorseAdmissible D.morse)
    (X : Option V2.Label) :
    D.withMorseGrading.degree X X (minimumGenerator G g D.morse hm X) = 0 :=
  minimumGenerator_degree D.withMorseGrading hm (morseGrading_withMorseGrading D) X

end JainFirst.Floer.V5
