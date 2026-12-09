module

public import JainFirst.PaperFaithful.Pearl2.ZeroClass
public import JainFirst.PaperFaithful.Pearl2.Nullary
public import JainFirst.PaperFaithful.Pearl2.ClassicalProducts
public import JainFirst.PaperFaithful.Pearl2.RegularityEvaluation
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
public import JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl2.ZeroClass
import all JainFirst.PaperFaithful.Pearl.LocalConstruction
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.Evaluation

/-!
# The explicit geometry adapter for the existing local-model acceptance

The native pearl family, index theorem, compactification/gluing, and counted
comparison are still supplied by their original interfaces. This adapter removes
`PositiveClasses` as an independent premise, and replaces the zero-class weighted
Morse/cup identities by parity statements on the actual empty-disc fibres.

The ordinary cup multiplication table in the fixed coherent bases is proved.
The native pure-flow parity statements are not inferred from topology alone.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2

open Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace OperationFamily

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
  (D : Pearl.OperationFamily (Fin 4) IntegralTrineRelativeSecondHomology)
  (discs : ∀ n x z, D.moduli n x z →
    List (HolomorphicDisc triangleModel triangle J))

/-- LI02/AD04, adaptation. Only the pure-flow unary fibres need have even parity.
All nonconstant-disc contributions to class zero have already been excluded geometrically. -/
theorem trineMorseParity_of_emptyDiscs (hf : D.FiniteFibres)
    (hJ : trineProductForm.Tames J) (hclass : DiscClassAccounting D discs)
    (hnc : NonconstantDiscs D discs)
    (hMorse : ∀ i z, (Nat.card
      {c : D.moduli 1 ![i] z // discs 1 ![i] z c = []} : ZMod 2) = 0) :
    TrineMorseParity D hf := by
  intro i z
  rw [zeroClassCoefficient_eq_emptyDiscs D discs hf hJ hclass hnc]
  exact hMorse i z

/-- LI02/AD04, adaptation. Odd parity of each degree-compatible pure-flow Y-tree
fibre gives the exact classical cup identification in the previously fixed bases.
Its ordinary singular-cohomology coefficient is proved to be one. -/
theorem trineCupAtZeroClass_of_emptyDiscs (hf : D.FiniteFibres)
    (hJ : trineProductForm.Tames J) (hclass : DiscClassAccounting D discs)
    (hnc : NonconstantDiscs D discs)
    (hCup : ∀ (i j z : Fin 4), i.val + j.val = z.val →
      (Nat.card {c : D.moduli 2 ![i, j] z // discs 2 ![i, j] z c = []} : ZMod 2) = 1) :
    TrineCupAtZeroClass D hf (trineCohomologyBasis (k := K)) := by
  intro i j z h
  rw [zeroClassCoefficient_eq_emptyDiscs D discs hf hJ hclass hnc, hCup i j z h, map_one]
  exact (trineCohomologyBasis_cup i j z h).symm

end OperationFamily

/-- CE01/CE04/AD03/AD04, adaptation. The geometric component list discharges the
positive-class premise of the predecessor's exact acceptance. The remaining inputs are
the actual rigid index and boundary realization, exhaustive nullary enumeration, actual
marked-cycle and unary-incidence realization, and pure-flow Morse/Y-tree parities.
No weighted vanishing or self-Floer nonvanishing conclusion is assumed. -/
theorem triangleAccepted_of_discComponents
    (T : TriangleData) (hf : T.family.FiniteFibres) (p : triangle)
    (discs : ∀ n x z, T.family.moduli n x z →
      List (HolomorphicDisc triangleModel triangle triangleProductStructure))
    (hclass : OperationFamily.DiscClassAccounting T.family discs)
    (hindex : T.family.RigidIndex FloerCountData.trinePearlDegree
      trineRelativeMaslov.hom.toAddMonoidHom)
    (hboundary : T.boundary.Accepted)
    (e : T.family.moduli 0 ![] 0 ≃ Fin 3)
    (he : ∀ u, T.family.relClass 0 ![] 0 u = trineDiagonalBasis (e u))
    (hcycle : ∀ B, T.markedCycle B = triangleClasswiseSecondEvaluationCycle p B)
    (hincidence : TriangleFirstIncidence T.family triangleDegreeOne T.markedCycle)
    (hMorse : ∀ i z, (Nat.card
      {c : T.family.moduli 1 ![i] z //
        nonconstantTriangleDiscs (discs 1 ![i] z c) = []} : ZMod 2) = 0)
    (hCup : ∀ (i j z : Fin 4), i.val + j.val = z.val →
      (Nat.card {c : T.family.moduli 2 ![i, j] z //
        nonconstantTriangleDiscs (discs 2 ![i, j] z c) = []} : ZMod 2) = 1) :
    TriangleAccepted T hf p := by
  let reduced := fun n x z c ↦ nonconstantTriangleDiscs (discs n x z c)
  have hclass' : OperationFamily.DiscClassAccounting T.family reduced :=
    OperationFamily.discClassAccounting_nonconstantDiscs T.family discs hclass
  have hnc : OperationFamily.NonconstantDiscs T.family reduced :=
    OperationFamily.nonconstantDiscs_filtered T.family discs
  refine ⟨hindex, hboundary,
    OperationFamily.positiveClasses_of_discComponents T.family
      triangleProductStructure_tames discs hclass,
    triangleNullaryComparison_of_enumeration T.family p
      (OperationFamily.nullary_other_isEmpty T.family hindex) e he, ?_, hincidence,
    OperationFamily.trineMorseParity_of_emptyDiscs T.family reduced hf
      triangleProductStructure_tames
      hclass' hnc hMorse,
    OperationFamily.trineCupAtZeroClass_of_emptyDiscs T.family reduced hf
      triangleProductStructure_tames
      hclass' hnc hCup⟩
  intro B
  rw [hcycle B]
  exact triangleMarkedCycleComparison_secondEvaluationCycle p B

end JainFirst.PaperFaithful.Pearl2
