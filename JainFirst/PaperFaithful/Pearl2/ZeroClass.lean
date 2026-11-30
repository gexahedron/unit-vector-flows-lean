module

public import JainFirst.PaperFaithful.Pearl2.Positivity
import all JainFirst.PaperFaithful.Pearl.Classical
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Removing discs from the zero-class pearl stratum

The pearl components before compactification are nonconstant holomorphic discs.
The geometric positivity theorem therefore identifies the whole zero-class fibre
with the whole fibre having an empty disc list. This is an equivalence of fibres,
before parity or twisting, and is independent of the Morse trajectory model.

Native flow edges and their Morse/cup identification are not constructed here.
For any supplied native pearl carrier, the adapter asks only for its complete list
of actual discs, nonconstancy of those components, and exact integral class accounting.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer
open scoped BigOperators LaurentPolynomial

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

/-- LI02/AD04, adaptation. Retain precisely the nonconstant actual disc components.
Constant central discs and stabilizers are discarded only from the class list. -/
def nonconstantTriangleDiscs (discs : List (HolomorphicDisc triangleModel triangle J)) :
    List (HolomorphicDisc triangleModel triangle J) := by
  classical
  exact discs.filter fun u ↦ decide u.val.Nonconstant

/-- AD04, adaptation. Every component retained by the geometric filter is nonconstant. -/
theorem nonconstantTriangleDiscs_nonconstant
    (discs : List (HolomorphicDisc triangleModel triangle J))
    (u : HolomorphicDisc triangleModel triangle J) (hu : u ∈ nonconstantTriangleDiscs discs) :
    u.val.Nonconstant := by
  classical
  have h : u ∈ discs ∧ u.val.Nonconstant := by
    simpa only [nonconstantTriangleDiscs, List.mem_filter, decide_eq_true_eq] using hu
  exact h.2

/-- AD04, adaptation. Deleting constant disc maps does not alter the full integral
class. This uses the proved constant-disc relative homology theorem and needs no tameness. -/
theorem nonconstantTriangleDiscs_sum_class
    (discs : List (HolomorphicDisc triangleModel triangle J)) :
    (∑ i : Fin (nonconstantTriangleDiscs discs).length,
      ((nonconstantTriangleDiscs discs).get i).val.relClass) =
        ∑ i : Fin discs.length, (discs.get i).val.relClass := by
  classical
  have hsum (l : List (HolomorphicDisc triangleModel triangle J)) :
      (∑ i : Fin l.length, (l.get i).val.relClass) =
        (l.map fun v ↦ v.val.relClass).sum :=
    Fin.sum_univ_fun_getElem l (fun v ↦ v.val.relClass)
  rw [hsum, hsum]
  induction discs with
  | nil => simp [nonconstantTriangleDiscs]
  | cons u us ih =>
    by_cases h : u.val.Nonconstant
    · simpa [nonconstantTriangleDiscs, h] using congrArg (u.val.relClass + ·) ih
    · have hz := Floer.V4.disc_relClass_eq_zero_of_not_nonconstant u.val h
      simpa [nonconstantTriangleDiscs, h, hz] using ih

/-- LI02/AD04, adaptation. A list of actual nonconstant tame trine discs has total
class zero exactly when it is empty. In particular cancelling Maslov-kernel classes
cannot contribute to the zero-class pearl differential or product. -/
theorem triangleDiscList_class_zero_iff_nil (hJ : trineProductForm.Tames J)
    (discs : List (HolomorphicDisc triangleModel triangle J))
    (hnc : ∀ u ∈ discs, u.val.Nonconstant) :
    (∑ i : Fin discs.length, (discs.get i).val.relClass) = 0 ↔ discs = [] := by
  constructor
  · intro h
    have hc := (triangleDiscFamily_class_zero_iff_constant
      (fun i ↦ discs.get i) hJ).mp h
    cases discs with
    | nil => rfl
    | cons u us =>
      exact (hc ⟨0, by simp⟩ (hnc u (by simp))).elim
  · rintro rfl
    simp

namespace OperationFamily

variable {I : Type} (D : Pearl.OperationFamily I IntegralTrineRelativeSecondHomology)
  (discs : ∀ n x z, D.moduli n x z →
    List (HolomorphicDisc triangleModel triangle J))

/-- CE01/CE04/AD04, adaptation. Exact class accounting for the supplied native pearl
carrier: its full relative class is the sum of the classes of its actual disc maps.
Flow edges carry no relative two-class. This is not a positivity or count hypothesis. -/
def DiscClassAccounting : Prop :=
  ∀ n x z (c : D.moduli n x z), D.relClass n x z c =
    ∑ i : Fin (discs n x z c).length, ((discs n x z c).get i).val.relClass

/-- LI02/AD04, adaptation. Every disc in a pearl component list is nonconstant.
Pure Morse configurations have an empty list; constant tree stabilizers are not discs
in the uncompactified pearl carrier. -/
def NonconstantDiscs : Prop :=
  ∀ n x z (c : D.moduli n x z) u, u ∈ discs n x z c → u.val.Nonconstant

/-- CE01/CE04/AD04, adaptation. Constant components can be removed from the supplied
actual disc list without introducing another class-accounting premise. -/
theorem discClassAccounting_nonconstantDiscs (hclass : DiscClassAccounting D discs) :
    DiscClassAccounting D (fun n x z c ↦ nonconstantTriangleDiscs (discs n x z c)) := by
  intro n x z c
  rw [nonconstantTriangleDiscs_sum_class]
  exact hclass n x z c

/-- AD04, adaptation. Nonconstancy is automatic for the filtered component list. -/
theorem nonconstantDiscs_filtered :
    NonconstantDiscs D (fun n x z c ↦ nonconstantTriangleDiscs (discs n x z c)) := by
  intro n x z c u hu
  exact nonconstantTriangleDiscs_nonconstant _ u hu

/-- AD04, adaptation. The full zero-class stratum is precisely the empty-disc stratum.
The remaining hypotheses specify actual component maps and their class accounting. -/
theorem class_zero_iff_empty_discs (hJ : trineProductForm.Tames J)
    (hclass : DiscClassAccounting D discs) (hnc : NonconstantDiscs D discs)
    {n : ℕ} (x : Fin n → I) (z : I) (c : D.moduli n x z) :
    D.relClass n x z c = 0 ↔ discs n x z c = [] := by
  rw [hclass n x z c]
  exact triangleDiscList_class_zero_iff_nil hJ _ (hnc n x z c)

/-- AD04, adaptation. Exhaustive zero-class fibre equivalence, with underlying native
configuration unchanged. No cardinality, cobordism, or cancellation assertion is assumed. -/
def zeroClassEquivEmptyDiscs (hJ : trineProductForm.Tames J)
    (hclass : DiscClassAccounting D discs) (hnc : NonconstantDiscs D discs)
    {n : ℕ} (x : Fin n → I) (z : I) :
    {c : D.moduli n x z // D.relClass n x z c = 0} ≃
      {c : D.moduli n x z // discs n x z c = []} :=
  Equiv.subtypeEquivRight fun c ↦ class_zero_iff_empty_discs D discs hJ hclass hnc x z c

/-- LI02/AD04, adaptation. The actual zero-class coefficient counts only pure-flow
configurations, before the relative character is applied. -/
theorem zeroClassCoefficient_eq_emptyDiscs (hf : D.FiniteFibres)
    (hJ : trineProductForm.Tames J) (hclass : DiscClassAccounting D discs)
    (hnc : NonconstantDiscs D discs) {n : ℕ} (x : Fin n → I) (z : I) :
    ((D.counts hf).singleCoeff x z).coeff 0 =
      (Nat.card {c : D.moduli n x z // discs n x z c = []} : ZMod 2) := by
  rw [D.counts_coefficient hf, Nat.card_congr
    (zeroClassEquivEmptyDiscs D discs hJ hclass hnc x z)]

/-- LI03/AD04, adaptation. For every twist, the constant Laurent coefficient is the
mod-two count of exactly the configurations with no disc components. Positivity and
the elimination of Maslov-kernel contributions are proved, rather than assumed. -/
theorem weightedLaurentCoefficient_zero_eq_emptyDiscs
    {k : Type} [Field k] [CharP k 2]
    (w : IntegralTrineRelativeSecondHomology →+ Additive kˣ) (hf : D.FiniteFibres)
    (hJ : trineProductForm.Tames J) (hclass : DiscClassAccounting D discs)
    (hnc : NonconstantDiscs D discs) {n : ℕ} (x : Fin n → I) (z : I) :
    (FloerCountData.weightedLaurentSpecialization w trineMaslovExponent
      ((D.counts hf).singleCoeff x z)).coeff 0 =
        ZMod.castHom (dvd_refl 2) k
          (Nat.card {c : D.moduli n x z // discs n x z c = []} : ZMod 2) := by
  have hp := positiveClasses_of_discComponents D hJ discs hclass
  rw [Pearl.weightedLaurent_coeff_zero _ _ _
    (D.zeroExponentSupport_of_positiveClasses hf _ trineMaslovExponent 2
      trineRelativeMaslov_eq_exponent hp x z),
    zeroClassCoefficient_eq_emptyDiscs D discs hf hJ hclass hnc x z]

/-- LI02/AD04, adaptation. An exhaustive equivalence of the actual empty-disc unary
fibre with a specified finite Morse trajectory fibre transfers its parity to the
unweighted zero-class coefficient. The Morse identification is the sole open comparison. -/
theorem zeroClassUnaryCoefficient_eq_morseCount (hf : D.FiniteFibres)
    (hJ : trineProductForm.Tames J) (hclass : DiscClassAccounting D discs)
    (hnc : NonconstantDiscs D discs) (i z : I) (Morse : Type)
    (e : {c : D.moduli 1 ![i] z // discs 1 ![i] z c = []} ≃ Morse) :
    ((D.counts hf).singleCoeff ![i] z).coeff 0 = (Nat.card Morse : ZMod 2) := by
  rw [zeroClassCoefficient_eq_emptyDiscs D discs hf hJ hclass hnc ![i] z,
    Nat.card_congr e]

end OperationFamily

end JainFirst.PaperFaithful.Pearl2
