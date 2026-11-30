module

public import JainFirst.EquatorTorusWeights
public import JainFirst.FloerTensor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import all JainFirst.EquatorTorusWeights

/-!
# The critical Clifford pearl differential from its exact incidence formula

The two weights below are the already constructed hemisphere background evaluations
and boundary holonomies. Their cancellation is proved individually in each factor.
No invertibility of a Hessian is used in characteristic two.

`CliffordUnaryIncidence` is an AD08 adaptation on the actual chosen pearl differential,
in its product-Morse generator basis. It requires the full matrix formula, including
absence of additional positive-Maslov contributions. The J0 hemisphere classification
alone does not establish that incidence statement. The native pearl realization,
incidence proof and counted comparison to the chord complex remain open. Lane C owns
the closed--open and completed universal-torus comparisons; this file asserts neither.
-/

public noncomputable section

open CategoryTheory HomologicalComplex TauCeti
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [CharP k 2] {n : ℕ}

/-- AD08, adaptation. The two actual hemisphere weights in one factor cancel at the
critical local system. Their winding and background evaluations are the integrated ones. -/
theorem criticalHemispherePair_zero (q roots : Fin n → kˣ)
    (hroot : ∀ i, (roots i : k) ^ 2 = (q i : k)) (i : Fin n) :
    equatorHemisphereWeight q roots (i, false) +
      equatorHemisphereWeight q roots (i, true) = 0 := by
  simp only [equatorHemisphereWeight, equatorHemisphereHolonomy, Bool.false_eq_true,
    ite_false, ite_true, zpow_one, zpow_neg_one, one_mul, Units.val_mul,
    Units.val_inv_eq_inv_val]
  rw [← hroot i, pow_two, mul_inv_cancel_right₀ (roots i).ne_zero]
  exact CharTwo.add_self_eq_zero _

/-- CE01/AD08, construction-existence. The product-Morse generators in a fixed parity.
The empty subset is the even generator also when there are no sphere factors. -/
abbrev CliffordGenerator (n : ℕ) (p : ZMod 2) :=
  {S : Finset (Fin n) // (S.card : ZMod 2) = p}

variable (q roots : Fin n → kˣ) (C : FloerTensor.PeriodicComplex k)
  (basis : ∀ p, Module.Basis (CliffordGenerator n p) k (C.X p))

/-- AD08, adaptation. The exact weighted unary incidence matrix for the chosen
Clifford pearl model. Each removal of a Morse circle generator has the two actual
hemisphere weights. This is an input about counted maps, not a self-HF conclusion. -/
def CliffordUnaryIncidence : Prop :=
  ∀ p r (S : CliffordGenerator n p) (T : CliffordGenerator n r),
    (basis r).repr (C.d p r ((basis p) S)) T =
      ∑ i ∈ S.val, if T.val = S.val.erase i then
        equatorHemisphereWeight q roots (i, false) +
          equatorHemisphereWeight q roots (i, true) else 0

/-- AD08, adaptation. The precise hemisphere incidence formula proves the entire actual
differential zero at the critical local system. No higher-disc vanishing is hidden:
it is part of the full incidence formula in the hypothesis. -/
theorem cliffordDifferential_zero_of_incidence
    (hroot : ∀ i, (roots i : k) ^ 2 = (q i : k))
    (h : CliffordUnaryIncidence q roots C basis) : ∀ p r, C.d p r = 0 := by
  intro p r
  apply ModuleCat.hom_ext
  apply (basis p).ext
  intro S
  apply (basis r).repr.injective
  ext T
  have he := h p r S T
  simp only [criticalHemispherePair_zero q roots hroot, ite_self, Finset.sum_const_zero] at he
  simpa only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, Finsupp.zero_apply] using he

/-- AD08, adaptation. A periodic complex with zero differential has its actual cochain
space as its cohomology. This uses the chain-level zero statement, not nonflat base change. -/
def homologyEquivOfZeroDifferential (C : FloerTensor.PeriodicComplex k)
    (hd : ∀ p r, C.d p r = 0) (p : ZMod 2) : C.homology p ≃ₗ[k] C.X p :=
  (ShortComplex.HomologyData.ofZeros (C.sc p) (hd _ _) (hd _ _)).left.homologyIso.toLinearEquiv

/-- AD08, adaptation. The actual critical Clifford pearl cohomology is free on the
product-Morse generators, conditional only on their exact unary incidence formula. -/
def cliffordHomologyEquiv_of_incidence
    (hroot : ∀ i, (roots i : k) ^ 2 = (q i : k))
    (h : CliffordUnaryIncidence q roots C basis) (p : ZMod 2) :
    C.homology p ≃ₗ[k] (CliffordGenerator n p →₀ k) :=
  (homologyEquivOfZeroDifferential C
    (cliffordDifferential_zero_of_incidence q roots C basis hroot h) p).trans (basis p).repr

/-- AD08, adaptation. The empty product-Morse generator proves nonzero even self-cohomology
of the actual critical pearl complex, including in zero variables. Chord transport requires
the separately specified counted PSS comparison. -/
theorem cliffordEven_nonzero_of_incidence
    (hroot : ∀ i, (roots i : k) ^ 2 = (q i : k))
    (h : CliffordUnaryIncidence q roots C basis) : Nontrivial (C.homology 0) := by
  let S : CliffordGenerator n 0 := ⟨∅, by simp⟩
  let e := cliffordHomologyEquiv_of_incidence q roots C basis hroot h 0
  have hz : Finsupp.single S (1 : k) ≠ 0 := by simp
  exact nontrivial_of_ne _ _ (fun he ↦ hz (e.symm.injective he))

end JainFirst.PaperFaithful.Pearl
