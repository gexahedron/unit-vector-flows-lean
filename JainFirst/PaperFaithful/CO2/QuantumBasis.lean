module

public import JainFirst.CliffordQuantumJacobian
public import JainFirst.KoszulJacobianRegular
import all JainFirst.CliffordQuantumJacobian
import all JainFirst.KoszulJacobianRegular
import all JainFirst.Floer.CliffordTorus

/-!
# The normalized quantum incidence basis

The products of distinct factor point classes form a basis of the sphere quantum
presentation. The proof uses the existing weighted exponent reduction, over every field
and for arbitrary weights. It constructs the source presentation required by the counted
closed--open layer; no geometric sphere count or closed--open comparison is assumed.
-/

public noncomputable section

open MvPolynomial Finset
open JainFirst.EquatorJacobian JainFirst.CliffordClosedOpen JainFirst.Floer

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

/-- The exponent of the squarefree monomial indexed by a set of sphere factors. -/
def squarefreeExponent (s : Finset ι) : ι →₀ ℕ := ∑ i ∈ s, Finsupp.single i 1

omit [Fintype ι] in
/-- A squarefree exponent is the indicator of its indexing set. -/
@[simp] theorem squarefreeExponent_apply (s : Finset ι) (i : ι) :
    squarefreeExponent s i = if i ∈ s then 1 else 0 := by
  simp [squarefreeExponent, Finsupp.single_apply]

omit [Fintype ι] in
/-- The support recovers the indexing set of a squarefree exponent. -/
@[simp] theorem support_squarefreeExponent (s : Finset ι) :
    (squarefreeExponent s).support = s := by
  ext i
  simp [Finsupp.mem_support_iff]

omit [Fintype ι] in
private theorem squarefreeExponent_injective :
    Function.Injective (squarefreeExponent (ι := ι)) := by
  intro s t h
  simpa only [support_squarefreeExponent] using congrArg Finsupp.support h

omit [Fintype ι] in
/-- Products of distinct variables are the corresponding squarefree monomials. -/
theorem prod_X_eq_monomial (s : Finset ι) :
    (∏ i ∈ s, X i : MvPolynomial ι k) = monomial (squarefreeExponent s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [squarefreeExponent]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih]
    simp only [squarefreeExponent, Finset.sum_insert hi]
    simp only [X, monomial_mul_monomial, one_mul]

omit [DecidableEq ι] in
private theorem quadraticIdeal_univ (q : ι → k) :
    Koszul.quadraticIdeal q univ = criticalIdeal q := by
  simp [Koszul.quadraticIdeal, criticalIdeal, Set.image_univ]

private theorem reduceExponent_squarefree (s : Finset ι) :
    Koszul.reduceExponent univ (squarefreeExponent s) = squarefreeExponent s := by
  ext i
  simp only [Koszul.reduceExponent_apply, mem_univ, ite_true, squarefreeExponent_apply]
  split_ifs <;> decide

private theorem reduceCoefficient_squarefree (q : ι → k) (s : Finset ι) :
    Koszul.reduceCoefficient q univ (squarefreeExponent s) = 1 := by
  apply Finset.prod_eq_one
  intro i _
  simp only [squarefreeExponent_apply]
  split_ifs <;> simp

private theorem normalForm_squarefree (q : ι → k) (s : Finset ι) :
    Koszul.normalForm q univ (monomial (squarefreeExponent s) 1) =
      monomial (squarefreeExponent s) 1 := by
  rw [Koszul.normalForm_monomial, reduceExponent_squarefree,
    reduceCoefficient_squarefree, mul_one]

private theorem reduced_eq_squarefree (a : ι →₀ ℕ) :
    Koszul.reduceExponent univ a =
      squarefreeExponent (Koszul.reduceExponent univ a).support := by
  ext i
  have hi : Koszul.reduceExponent univ a i < 2 := by
    simp only [Koszul.reduceExponent_apply, mem_univ, ite_true]
    exact Nat.mod_lt _ (by decide)
  rw [squarefreeExponent_apply]
  split_ifs with h
  · have hn := Finsupp.mem_support_iff.mp h
    omega
  · have hz := Finsupp.notMem_support_iff.mp h
    exact hz

/-- The squarefree point product in the quantum presentation. -/
def quantumMonomial (q : ι → k) (s : Finset ι) : SphereQuantumPresentation q :=
  ∏ i ∈ s, pointClass q i

omit [Fintype ι] in
/-- A point product is the quotient of the corresponding squarefree monomial. -/
theorem quantumMonomial_eq_mk (q : ι → k) (s : Finset ι) :
    quantumMonomial q s =
      Ideal.Quotient.mk (criticalIdeal q) (monomial (squarefreeExponent s) 1) := by
  rw [← prod_X_eq_monomial]
  simp [quantumMonomial, pointClass, map_prod]

private theorem quantumMonomial_linearIndependent (q : ι → k) :
    LinearIndependent k (quantumMonomial q) := by
  let b : Finset ι → MvPolynomial ι k := fun s ↦ monomial (squarefreeExponent s) 1
  have hb : LinearIndependent k b :=
    (basisMonomials ι k).linearIndependent.comp squarefreeExponent
      squarefreeExponent_injective
  have he : quantumMonomial q =
      (Ideal.Quotient.mkₐ k (criticalIdeal q)).toLinearMap ∘ b := by
    funext s
    exact quantumMonomial_eq_mk q s
  rw [he]
  apply hb.map
  rw [Submodule.disjoint_def]
  intro p hp hpker
  have hnormal : Koszul.normalForm q univ p = p := by
    clear hpker
    induction hp using Submodule.span_induction with
    | mem p hp => obtain ⟨s, rfl⟩ := hp; exact normalForm_squarefree q s
    | zero => exact map_zero _
    | add p t _ _ hp ht => rw [map_add, hp, ht]
    | smul c p _ hp => rw [map_smul, hp]
  have hmem : p ∈ criticalIdeal q := Ideal.Quotient.eq_zero_iff_mem.mp hpker
  rw [← quadraticIdeal_univ q, Koszul.mem_quadraticIdeal_iff, hnormal] at hmem
  exact hmem

private theorem quantumMonomial_span (q : ι → k) :
    Submodule.span k (Set.range (quantumMonomial q)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    have h := Koszul.sub_normalForm_mem (q := q) (U := univ) (monomial a c)
    rw [quadraticIdeal_univ] at h
    have he := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr h
    rw [he, Koszul.normalForm_monomial, reduced_eq_squarefree]
    have hm : quantumMonomial q (Koszul.reduceExponent univ a).support ∈
        Submodule.span k (Set.range (quantumMonomial q)) :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [quantumMonomial_eq_mk] at hm
    have hm' := Submodule.smul_mem _ (c * Koszul.reduceCoefficient q univ a) hm
    change (c * Koszul.reduceCoefficient q univ a) •
      (Ideal.Quotient.mkₐ k (criticalIdeal q))
        (monomial (squarefreeExponent (Koszul.reduceExponent univ a).support) 1) ∈ _ at hm'
    rw [← map_smul, smul_monomial, smul_eq_mul, mul_one] at hm'
    exact hm'
  | add p t hp ht => simpa only [map_add] using Submodule.add_mem _ hp ht

/-- The quantum incidence basis is normalized on every subset, including the empty one. -/
def quantumBasis (q : ι → k) : Module.Basis (Finset ι) k (SphereQuantumPresentation q) :=
  Module.Basis.mk (quantumMonomial_linearIndependent q)
    (by rw [quantumMonomial_span])

/-- The constructed basis consists of the literal products of factor point classes. -/
@[simp] theorem quantumBasis_apply (q : ι → k) (s : Finset ι) :
    quantumBasis q s = ∏ i ∈ s, pointClass q i := by
  simp [quantumBasis, quantumMonomial]

/-- The canonical source presentation for the counted quantum incidence cells. -/
def quantumPresentation (q : ι → k) :
    SphereQuantumPresentation q ≃ₗ[k] (Finset ι →₀ k) := (quantumBasis q).repr

/-- Every squarefree point product has precisely its own incidence coefficient. -/
@[simp] theorem quantumPresentation_prod (q : ι → k) (s : Finset ι) :
    quantumPresentation q (∏ i ∈ s, pointClass q i) = Finsupp.single s 1 := by
  simpa only [quantumPresentation, quantumBasis_apply] using (quantumBasis q).repr_self s

/-- The incidence source has the expected dimension, including the empty sphere product. -/
theorem quantumPresentation_finrank (q : ι → k) :
    Module.finrank k (SphereQuantumPresentation q) = 2 ^ Fintype.card ι := by
  simpa only [Fintype.card_finset] using Module.finrank_eq_card_basis (quantumBasis q)

end JainFirst.PaperFaithful.CO2
