module

public import JainFirst.PaperFaithful.Pearl.SourceStatements
public import JainFirst.PaperFaithful.Pearl.Evaluation
import all JainFirst.PaperFaithful.Pearl.SourceStatements
import all JainFirst.PaperFaithful.Pearl.Evaluation

/-!
# Fixed source data for the remaining literature inventory

LI02 and LI04 are retained explicitly in the five-family literature inventory.
The direct local count proof uses the stronger class-refined adaptations instead
of minimal-model/first-page arguments. Thus these two source assertions are
redundant for that chosen proof, rather than extra native conclusions.

All source objects and arrows below are construction data. Identifying them with
the generic geometric source models, including their coefficient conventions,
remains source-model construction work. No assertion is stored in a structure.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful

/-- LI02/CE04: the positive full-class coefficient ring of the trine source model. -/
abbrev FinalBC12Ring :=
  Pearl.BC12PositiveCoefficients trineRelativeMaslov.hom.toAddMonoidHom

/-- LI04/CE04: the integral first homology carrier for the source's marked cycles.
In particular its two-torsion is not discarded. -/
abbrev FinalTrineIntegralH1 :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of TrineLevel))

/-- S03/S06, CE04: specified BC12/Buhovsky source-model data and integral
evaluation cycles. These are fixed by construction before source assertions are
stated. The structure contains maps and objects, not theorem fields. -/
structure FinalLiteratureData where
  /-- S06: the source total pearl module over the positive class ring. -/
  total : ModuleCat.{0} FinalBC12Ring
  /-- S06: its actual counted unary operator. -/
  differential : Module.End FinalBC12Ring total
  /-- S06: the source pearl chain complex. -/
  pearl : ChainComplex (ModuleCat.{0} FinalBC12Ring) ℤ
  /-- S06: the source minimal complex. -/
  minimal : ChainComplex (ModuleCat.{0} FinalBC12Ring) ℤ
  /-- S06: the positive-class augmentation at the Morse level. -/
  augmentation : FinalBC12Ring →+* ZMod 2
  /-- S06: BC12's specified structural map to the minimal model. -/
  phi : pearl ⟶ minimal
  /-- S06: its specified reverse structural map. -/
  psi : minimal ⟶ pearl
  /-- S06: the three specified total modules for Buhovsky's product. -/
  Vf : ModuleCat.{0} Pearl.BuhovskyCoefficients
  /-- S06: the second source total module. -/
  Vg : ModuleCat.{0} Pearl.BuhovskyCoefficients
  /-- S06: the output source total module. -/
  Vh : ModuleCat.{0} Pearl.BuhovskyCoefficients
  /-- S06: the first source unary operator. -/
  df : Module.End Pearl.BuhovskyCoefficients Vf
  /-- S06: the second source unary operator. -/
  dg : Module.End Pearl.BuhovskyCoefficients Vg
  /-- S06: the output source unary operator. -/
  dh : Module.End Pearl.BuhovskyCoefficients Vh
  /-- S06: the source's binary pearl product. -/
  product : Vf →ₗ[Pearl.BuhovskyCoefficients] Vg →ₗ[Pearl.BuhovskyCoefficients] Vh
  /-- S06: the source first-page product after its classical cohomology identification. -/
  firstPage : ∀ i j l : ℕ, i + j = l →
    SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) i →
    SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) j →
    SingularCohomologyOver (ZMod 2) (TopCat.of TrineLevel) l
  /-- S03: the integral one-marked evaluation degrees in the three positive classes. -/
  degree : Fin 3 → ℤ
  /-- S03: the actual integral two-marked evaluation pushforwards in those classes. -/
  cycle : Fin 3 → FinalTrineIntegralH1

/-- LI02/S06: BC12, journal PDF pp.6--8 (printed pp.968--970), Section 2.2
and Proposition 2.2.1; Buhovsky math/0608063v3, Theorems 4--5, PDF pp.13--14.
These are the source differential, structural, Morse-positivity, Leibniz and first-page
cup assertions on the specified models. They do not assert native all-arity Stasheff. -/
def FinalBC12Assertions (d : FinalLiteratureData) : Prop :=
  Pearl.BC12DifferentialAssertion d.differential ∧
  Pearl.BC12MinimalStructuralAssertion d.augmentation d.phi d.psi ∧
  Pearl.BC12MinimalPositivity d.augmentation d.minimal ∧
  Pearl.BuhovskyLeibnizAssertion d.df d.dg d.dh d.product ∧
  Pearl.BuhovskyFirstPageCupAssertion (TopCat.of TrineLevel) d.firstPage

/-- LI04/S03: BC12 equation (17), journal PDF p.16 (printed p.978), for
the actual integral two-marked evaluation cycles in the three trine classes.
Native mod-two marked-cycle identification is a separate AD03/T08 obligation. -/
def FinalBC12BoundaryAssertions (d : FinalLiteratureData) : Prop :=
  ∀ i : Fin 3, Pearl.BC12IntegralBoundaryCycle 3 (d.degree i)
    ((trinePair.singularHomologyδ (ModuleCat.of ℤ ℤ) 2 1).hom (trineDiagonalBasis i))
    (d.cycle i)

end JainFirst.PaperFaithful
