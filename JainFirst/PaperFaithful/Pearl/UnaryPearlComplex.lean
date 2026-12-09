module

public import JainFirst.UnaryCountComplex
public import JainFirst.PaperFaithful.Pearl.CountedMaps
public import JainFirst.LocalPearlCounts
import all JainFirst.PaperFaithful.Pearl.CountedMaps

/-!
# Specializing an actual unary pearl family

All differential entries count the supplied solutions and their full integral
classes. The complex uses only the unary problem.
-/

public noncomputable section

open CategoryTheory
open JainFirst.FloerCountData

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false

namespace MapFamily

variable {I J Λ : Type} (D : MapFamily I J Λ) (hf : D.FiniteFibres)

/-- The finite count in the full relative-class algebra, before any weighting. -/
@[expose] def integralClassCount (i : I) (j : J) : AddMonoidAlgebra (ZMod 2) Λ :=
  letI := hf i j
  Floer.modTwoClassCount (D.relClass i j)

theorem integralClassCount_coeff (i : I) (j : J) (B : Λ) :
    (D.integralClassCount hf i j).coeff B =
      (Nat.card {a : D.moduli i j // D.relClass i j a = B} : ZMod 2) := by
  let := hf i j
  exact Floer.modTwoClassCount_apply _ _

end MapFamily

variable {K I Λ : Type} [Field K] [CharP K 2] [Finite I] [AddCommMonoid Λ]
  (D : MapFamily I I Λ) (hf : D.FiniteFibres) (w : Λ →+ Additive Kˣ)

/-- The fixed character applied to the actual unary count. -/
abbrev weightedUnaryCount (i j : I) : K :=
  weightSpecialization w (D.integralClassCount hf i j)

/-- The periodic complex with this specified unary count as differential. -/
abbrev unaryPearlComplex (degree : I → ZMod 2) (hd : ∀ i j, weightedUnaryCount D hf w i j = 0) :
    FloerTensor.PeriodicComplex K :=
  vanishingUnaryCountComplex degree (weightedUnaryCount D hf w) hd

theorem unaryPearlComplex_entry
    (degree : I → ZMod 2) (hd : ∀ i j, weightedUnaryCount D hf w i j = 0)
    (p : ZMod 2) (i : {i : I // degree i = p}) (j : {j : I // degree j = p + 1}) :
    (show UnaryCountModule (R := K) degree (p + 1) from
      (unaryPearlComplex D hf w degree hd).d p (p + 1) (Finsupp.single i 1)) j =
      weightSpecialization w (D.integralClassCount hf i.val j.val) :=
  unaryCountComplex_entry _ _ _ p i j

theorem unaryPearlComplex_homology_nontrivial
    (degree : I → ZMod 2) (hd : ∀ i j, weightedUnaryCount D hf w i j = 0)
    {p : ZMod 2} (i : I) (hi : degree i = p) :
    Nontrivial ((unaryPearlComplex D hf w degree hd).homology p) :=
  vanishingUnaryCount_homology_nontrivial degree _ hd i hi

end JainFirst.PaperFaithful.Pearl
