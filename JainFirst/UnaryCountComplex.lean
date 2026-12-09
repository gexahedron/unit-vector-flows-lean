module

public import JainFirst.FloerTensor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A two-periodic complex from a unary count matrix

The count matrix supplies the actual differential between the two generator modules.
-/

public noncomputable section

open CategoryTheory

namespace JainFirst.FloerCountData

set_option backward.isDefEq.respectTransparency false

variable {R I : Type} [CommRing R] [Finite I]
  (degree : I → ZMod 2) (count : I → I → R)

/-- The basis module in the indicated parity. -/
abbrev UnaryCountModule (degree : I → ZMod 2) (p : ZMod 2) :=
  {i : I // degree i = p} →₀ R

/-- The actual count matrix, restricted to the two adjacent parity pieces. -/
@[expose] def unaryCountDifferential (p : ZMod 2) :
    UnaryCountModule (R := R) degree p →ₗ[R] UnaryCountModule (R := R) degree (p + 1) :=
  Finsupp.linearCombination R (fun i ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ count i.val j.val))

@[simp] theorem unaryCountDifferential_entry (p : ZMod 2)
    (i : {i : I // degree i = p}) (j : {j : I // degree j = p + 1}) :
    unaryCountDifferential degree count p (Finsupp.single i 1) j = count i.val j.val := by
  simp [unaryCountDifferential, Finsupp.linearCombination_single]

theorem unaryCountDifferential_eq_zero (h : ∀ i j, count i j = 0) (p : ZMod 2) :
    unaryCountDifferential degree count p = 0 := by
  apply Finsupp.basisSingleOne.ext
  intro i
  ext j
  simp [h]

/-- The two-periodic complex of the actual unary counts. -/
@[expose] def unaryCountComplex
    (hsq : ∀ p, (unaryCountDifferential degree count (p + 1)).comp
      (unaryCountDifferential degree count p) = 0) :
    CochainComplex (ModuleCat.{0} R) (ZMod 2) :=
  CochainComplex.of (fun p ↦ ModuleCat.of R (UnaryCountModule (R := R) degree p))
    (fun p ↦ ModuleCat.ofHom (unaryCountDifferential degree count p))
    (fun p ↦ ModuleCat.hom_ext (hsq p))

private theorem unaryCountComplex_d
    (hsq : ∀ p, (unaryCountDifferential degree count (p + 1)).comp
      (unaryCountDifferential degree count p) = 0)
    (p : ZMod 2) :
    (unaryCountComplex degree count hsq).d p (p + 1) =
      ModuleCat.ofHom (unaryCountDifferential degree count p) := by
  change CochainComplex.of.d (fun q ↦ ModuleCat.of R (UnaryCountModule (R := R) degree q))
    (fun q ↦ ModuleCat.ofHom (unaryCountDifferential degree count q)) p (p + 1) = _
  exact CochainComplex.of_d _ _ p

/-- Its differential entries are the corresponding counts, including their
specified coefficient specialization. -/
theorem unaryCountComplex_entry
    (hsq : ∀ p, (unaryCountDifferential degree count (p + 1)).comp
      (unaryCountDifferential degree count p) = 0)
    (p : ZMod 2) (i : {i : I // degree i = p}) (j : {j : I // degree j = p + 1}) :
    (show UnaryCountModule (R := R) degree (p + 1) from
      (unaryCountComplex degree count hsq).d p (p + 1) (Finsupp.single i 1)) j = count i.val j.val := by
  rw [unaryCountComplex_d]
  exact unaryCountDifferential_entry degree count p i j

theorem unaryCountDifferential_sq_of_zero (h : ∀ i j, count i j = 0) (p : ZMod 2) :
    (unaryCountDifferential degree count (p + 1)).comp (unaryCountDifferential degree count p) = 0 := by
  rw [unaryCountDifferential_eq_zero degree count h (p + 1), LinearMap.zero_comp]

/-- The complex defined by the specified count matrix once the vanishing calculation
has proved its square-zero relation. -/
abbrev vanishingUnaryCountComplex (h : ∀ i j, count i j = 0) :=
  unaryCountComplex degree count (unaryCountDifferential_sq_of_zero degree count h)

/-- When the count vanishes, the homology is free on the indicated parity generators. -/
def vanishingUnaryCountHomologyEquiv (h : ∀ i j, count i j = 0) (p : ZMod 2) :
    (vanishingUnaryCountComplex degree count h).homology p ≃ₗ[R]
      UnaryCountModule (R := R) degree p := by
  let P := vanishingUnaryCountComplex degree count h
  have hd (p q : ZMod 2) : P.d p q = 0 := by
    change (unaryCountComplex degree count _).d p q = 0
    by_cases hpq : p + 1 = q
    · subst q
      rw [unaryCountComplex_d, unaryCountDifferential_eq_zero degree count h]
      rfl
    · exact P.shape p q hpq
  let H := ShortComplex.HomologyData.ofZeros (P.sc p) (hd _ _) (hd _ _)
  exact H.left.homologyIso.toLinearEquiv

/-- Any generator in that parity gives nonzero homology. -/
theorem vanishingUnaryCount_homology_nontrivial [Nontrivial R]
    (h : ∀ i j, count i j = 0) {p : ZMod 2} (i : I) (hi : degree i = p) :
    Nontrivial ((vanishingUnaryCountComplex degree count h).homology p) := by
  let e := vanishingUnaryCountHomologyEquiv degree count h p
  have hne : (Finsupp.single (⟨i, hi⟩ : {j : I // degree j = p}) 1 :
    UnaryCountModule (R := R) degree p) ≠ 0 := by simp
  exact nontrivial_of_ne _ _ (fun hz ↦ hne (e.symm.injective hz))

end JainFirst.FloerCountData
