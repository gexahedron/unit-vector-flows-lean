module

public import JainFirst.BarCohomologyRealization
public import JainFirst.Floer.V3.Envelope
import all JainFirst.BarCohomologyRealization
import all JainFirst.Floer.V3.Envelope

/-!
# Bar evaluation and intrinsic torus split generation

The strict-unit realization of the finite bar factorization is the even cohomology
category used in the intrinsic envelope. Its canonical Karoubi embedding sends a
singleton to `original`. Mapping the bar retract along this embedding proves split
generation directly, without a triangulated structure.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V3

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (U : C.StrictUnits)

/-- The canonical embedding of the bar realization into the intrinsic split envelope.
The cohomological units here are exactly those induced by the original strict units. -/
abbrev cohomologyRealizationToSplitEnvelope :
    CohomologyRealization C U ⥤ SplitEnvelope C (twistedUnits C U) :=
  toKaroubi _

/-- The bar realization of a singleton maps to the original object of the split envelope. -/
@[simp]
theorem cohomologyRealizationToSplitEnvelope_single (X : O) :
    (cohomologyRealizationToSplitEnvelope C U).obj
      (cohomologyRealize C U (single C X 0)) = original C (twistedUnits C U) X :=
  rfl

/-- A unit in the image of bar evaluation gives exactly the retract used by the intrinsic
split-generation interface, after the canonical Karoubi embedding. -/
theorem retract_twisted_of_unit_mem_image (A X : O)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A X)]
    (hUnit : originalUnitClass C U X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X)) :
    ∃ T : C.OneSidedTwistedComplex, T.BuiltFrom A ∧
      Nonempty (Retract (original C (twistedUnits C U) X) ((toKaroubi _).obj ⟨T⟩)) := by
  obtain ⟨T, hT, ⟨r⟩⟩ := retract_of_unit_mem_image C U A X hUnit
  exact ⟨T, hT, ⟨r.map (cohomologyRealizationToSplitEnvelope C U)⟩⟩

/-- Strict units, finite Hom modules out of the candidate generator, and the unit-in-image
criterion for every original object imply intrinsic torus split generation. -/
theorem torusSplitGenerates_of_unit_mem_image (A : O)
    [∀ X, Module.Finite K (Q.hom A X)]
    (hUnit : ∀ X, originalUnitClass C U X ∈
      Set.range (TwoSidedBar.evaluateHomology C X A X)) :
    TorusSplitGenerates C (twistedUnits C U) A := by
  apply (torusSplitGenerates_iff_retract_twisted C (twistedUnits C U) A).mpr
  intro X
  exact retract_twisted_of_unit_mem_image C U A X (hUnit X)

end JainFirst.Floer.V3
