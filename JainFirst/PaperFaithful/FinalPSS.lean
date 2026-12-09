module

public import JainFirst.PaperFaithful.RootPSSCounted
public import JainFirst.PaperFaithful.RootPSSNonvacuity
import all JainFirst.PaperFaithful.RootPSSCounted
import all JainFirst.PaperFaithful.Pearl.CountedMaps
import all JainFirst.PSSComparison

/-!
# Fixed source PSS maps and their actual counted comparisons

LI06 is asserted on separately specified source maps. AD05/AD07 identifies the
actual counted maps with them, retains both homotopy degree conditions, and identifies
the actual chord homotopy with the sum of the source and continuation homotopies.
Zapolsky 5.7 ends at continuation. The correction is explicitly retained.
No periodic-comparison or local self-nonvanishing conclusion is a premise.
-/

public noncomputable section

open CategoryTheory HomologicalComplex

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R]
  (P F : CochainComplex (ModuleCat.{0} R) (ZMod 2))

/-- T15/S04, CE04: the specified capped source PSS, reverse, continuation and
family-count maps. This contains only maps; all source and adaptation equations
are separate Props. Geometric/capping realization is open construction work. -/
structure FinalPSSData where
  /-- The specified source forward count. -/
  forward : ∀ i, P.X i ⟶ F.X i
  /-- The specified source reverse count. -/
  reverse : ∀ i, F.X i ⟶ P.X i
  /-- The specified source continuation count. -/
  continuation : ∀ i, F.X i ⟶ F.X i
  /-- The specified source pearl inverse homotopy. -/
  pearlHomotopy : ∀ i j, P.X i ⟶ P.X j
  /-- The specified source Floer composite-to-continuation homotopy. -/
  sourceHomotopy : ∀ i j, F.X i ⟶ F.X j
  /-- The actual continuation-to-identity homotopy. -/
  continuationHomotopy : ∀ i j, F.X i ⟶ F.X j

variable (s : FinalPSSData P F)

/-- LI06/S04: Zapolsky, arXiv:1507.02253v2, Theorems 5.7 and 5.8,
PDF pp.106--107, on the fixed capped source maps. The first endpoint is
continuation; only the second endpoint is the identity. -/
def FinalPSSSourceAssertion : Prop :=
  (∀ i, s.reverse i ≫ s.forward i - s.continuation i =
    dNext i s.sourceHomotopy + prevD i s.sourceHomotopy) ∧
  ∀ i, s.forward i ≫ s.reverse i - 𝟙 (P.X i) =
    dNext i s.pearlHomotopy + prevD i s.pearlHomotopy

variable {Λ : Type} [AddCommMonoid Λ] {GP GF : ZMod 2 → Type}
  [∀ i, Fintype (GP i)] [∀ i, Fintype (GF i)]
  (D : Pearl.ComparisonData (Λ := Λ) P F GP GF) (hf : D.FiniteFibres)
  (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)

/-- T17/T18/T19/T20, AD05/AD06/AD07: the two actual counted chain equations,
both degree conditions, source/native map identifications, continuation identity,
and the componentwise SUM identification of the actual chord homotopy. -/
def FinalPSSAdaptation : Prop :=
  (∀ i j, D.forwardMap hf φ i ≫ F.d i j = P.d i j ≫ D.forwardMap hf φ j) ∧
  (∀ i j, D.reverseMap hf φ i ≫ P.d i j = F.d i j ≫ D.reverseMap hf φ j) ∧
  (∀ i j, ¬ (ComplexShape.up (ZMod 2)).Rel j i → D.pearlHomotopyMap hf φ i j = 0) ∧
  (∀ i j, ¬ (ComplexShape.up (ZMod 2)).Rel j i → s.sourceHomotopy i j = 0) ∧
  (∀ i j, ¬ (ComplexShape.up (ZMod 2)).Rel j i → s.continuationHomotopy i j = 0) ∧
  (∀ i, D.forwardMap hf φ i = s.forward i) ∧
  (∀ i, D.reverseMap hf φ i = s.reverse i) ∧
  (∀ i j, D.pearlHomotopyMap hf φ i j = s.pearlHomotopy i j) ∧
  (∀ i, s.continuation i - 𝟙 (F.X i) =
    dNext i s.continuationHomotopy + prevD i s.continuationHomotopy) ∧
  ∀ i j, D.chordHomotopyMap hf φ i j = s.sourceHomotopy i j + s.continuationHomotopy i j

/-- LI06/AD05/AD07: wiring the fixed source assertions and the displayed actual-map
identifications proves all six old counted PSS acceptance clauses. -/
theorem comparisonBoundaryAcceptance_of_finalPSS
    (hlit : FinalPSSSourceAssertion P F s)
    (ha : FinalPSSAdaptation P F s D hf φ) : D.BoundaryAcceptance hf φ := by
  rcases ha with ⟨hfwd, hrev, hdegP, hdegS, hdegC, hsameF, hsameR, hsameP, hcont, hsum⟩
  apply comparisonBoundaryAcceptance_of_sourceContinuation D hf φ s.continuation
    s.sourceHomotopy s.continuationHomotopy hfwd hrev hdegP hdegS hdegC
  · intro i
    rw [hsameR, hsameF]
    exact hlit.1 i
  · intro i
    have hp : D.pearlHomotopyMap hf φ = s.pearlHomotopy :=
      funext fun j ↦ funext fun l ↦ hsameP j l
    simpa only [hsameF, hsameR, hp] using hlit.2 i
  · exact hcont
  · exact hsum

end JainFirst.PaperFaithful
