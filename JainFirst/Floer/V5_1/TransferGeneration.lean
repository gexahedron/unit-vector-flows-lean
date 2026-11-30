module

public import JainFirst.BarCohomologicalGeneration
public import JainFirst.Floer.V4.Cards.AlgebraUnits
public import JainFirst.Floer.V4.Cards.Algebra3UnitCorrection
import all JainFirst.BarCohomologicalGeneration
import all JainFirst.Floer.V4.Envelope

/-!
# Generation with cohomological units

BF8 supplies the intrinsic generation theorem. Its all-length corrected factorizations
are retained as a precise open algebraic input; BF7's binary homotopies and BF9's closed
obstructions do not prove their existence. Neither original strict units nor a freely
chosen realization category is required. The actual twisted functor's unit homotopy
remains explicit as well.
-/

public noncomputable section

open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5_1

universe u v u' v' w

variable {k : Type w} [Field k] [CharP k 2] {O : Type u} {O' : Type u'}
  {Q : ParityLinearQuiver.{u, v, w} k O} {Q' : ParityLinearQuiver.{u', v', w} k O'}
  (C : AInfinityCategory Q) (B : AInfinityCategory Q')

/-- Exact finite corrected factorization demanded by BF8, in every bar length. -/
def FiniteBarCorrections (T : O) : Prop :=
  ∀ (X : O) (N : ℕ) (z : TwoSidedBar.cyclesZero C X T X),
    z.val ∈ TwoSidedBar.lengthFiltration X T X N →
      ∃ A : C.OneSidedTwistedComplex, A.BuiltFrom T ∧
        ∃ (f : TwoSidedBar.closedEven C (single C X 0) A)
          (g : TwoSidedBar.closedEven C A (single C X 0)),
          TwoSidedBar.composeThrough C X X A f.val g.val -
            TwoSidedBar.evaluate C X T X z.val ∈ LinearMap.range (C.m.differential X X)

/-- BF8 gives generation from cohomological units and actual finite corrected bar data. -/
theorem torusSplitGenerates_of_cohomologicalUnits
    (U : C.CohomologicalUnits) (UT : (twistedCategory C).CohomologicalUnits) (T : O)
    (hbar : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X T X))
    (hcorr : FiniteBarCorrections C T) : V3.TorusSplitGenerates C UT T :=
  V3.torusSplitGenerates_of_unit_mem_image_of_finiteBarCorrections C U UT T hbar hcorr

/-- Homotopy units and corrected bar data give the exact intrinsic V4 extension.
All-length corrections and the twisted unit homotopy are open inputs, not consequences
of binary unit homotopies alone. -/
theorem exactCountExtension_of_cohomologicalUnits
    (F : C.ParityFunctor B) (U : C.CohomologicalUnits)
    (UT : (twistedCategory C).CohomologicalUnits)
    (WT : (twistedCategory B).CohomologicalUnits) (T : O)
    (hF : V4.UnitPreservingHomotopy (twistedCategory C) (twistedCategory B)
      (twistedFunctor C B F) UT WT)
    (hbar : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X T X))
    (hcorr : FiniteBarCorrections C T) : V4.ExactCountExtension C B F T :=
  ⟨UT, WT, hF, torusSplitGenerates_of_cohomologicalUnits C U UT T hbar hcorr⟩

end JainFirst.Floer.V5_1
