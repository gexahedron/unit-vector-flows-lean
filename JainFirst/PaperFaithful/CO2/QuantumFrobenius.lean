module

public import JainFirst.PaperFaithful.CO2.QuantumPairing
import all JainFirst.PaperFaithful.CO2.QuantumBasis
import all JainFirst.PaperFaithful.CO2.QuantumPairing
import all JainFirst.CliffordQuantumJacobian

/-!
# Frobenius normalization of the quantum pairing

The complementary-cell pairing is the coefficient of the top point product in
quantum multiplication. Hence the constructed perfect pairing is the Frobenius
pairing of the actual polynomial quantum presentation, rather than an arbitrarily
chosen vector-space duality. The proof works for all weights and all fields.
-/

public noncomputable section

open Finset
open JainFirst.Floer JainFirst.CliffordClosedOpen

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false

variable {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- Multiplication in the incidence basis removes repeated point classes using
the relation `x_i^2 = q_i`. -/
theorem quantumMonomial_mul (q : ι → k) (s t : Finset ι) :
    quantumMonomial q s * quantumMonomial q t =
      (∏ i ∈ s ∩ t, q i) • quantumMonomial q (symmDiff s t) := by
  let f := pointClass q
  have hs := prod_inter_mul_prod_sdiff s t f
  have ht := prod_inter_mul_prod_sdiff t s f
  rw [inter_comm t s] at ht
  have hd : Disjoint (s \ t) (t \ s) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have he : symmDiff s t = (s \ t) ∪ (t \ s) := by
    ext i
    simp [mem_symmDiff]
  have hsq : (∏ i ∈ s ∩ t, f i) ^ 2 =
      algebraMap k (SphereQuantumPresentation q) (∏ i ∈ s ∩ t, q i) := by
    rw [← Finset.prod_pow, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    exact pointClass_sq q i
  change (∏ i ∈ s, f i) * (∏ i ∈ t, f i) = _
  rw [← hs, ← ht]
  calc
    _ = (∏ i ∈ s ∩ t, f i) ^ 2 *
        ((∏ i ∈ s \ t, f i) * ∏ i ∈ t \ s, f i) := by ring
    _ = _ := by
      rw [hsq, ← Finset.prod_union hd, ← he]
      exact (Algebra.smul_def _ _).symm

/-- The normalized quantum trace is the coefficient of the top incidence class. -/
def quantumTrace (q : ι → k) : Module.Dual k (SphereQuantumPresentation q) :=
  (quantumBasis q).coord univ

/-- The trace reads the top point product with coefficient one. -/
@[simp] theorem quantumTrace_monomial (q : ι → k) (s : Finset ι) :
    quantumTrace q (quantumMonomial q s) = if s = univ then 1 else 0 := by
  change (quantumBasis q).repr (quantumMonomial q s) univ = _
  have he : quantumMonomial q s = quantumBasis q s := (quantumBasis_apply q s).symm
  rw [he, Module.Basis.repr_self]
  simp only [Finsupp.single_apply]

private theorem symmDiff_eq_univ_iff (s t : Finset ι) :
    symmDiff s t = univ ↔ t = sᶜ := by
  constructor
  · intro h
    ext i
    have hi := Finset.ext_iff.mp h i
    simp only [mem_symmDiff, mem_univ, iff_true] at hi
    simp only [mem_compl]
    tauto
  · rintro rfl
    ext i
    simp only [mem_symmDiff, mem_compl, mem_univ, iff_true]
    tauto

/-- The trace pairing is the complementary-cell pairing on basis elements. -/
theorem quantumTrace_mul_monomials (q : ι → k) (s t : Finset ι) :
    quantumTrace q (quantumMonomial q s * quantumMonomial q t) =
      if sᶜ = t then 1 else 0 := by
  rw [quantumMonomial_mul, map_smul, quantumTrace_monomial]
  by_cases h : sᶜ = t
  · subst t
    simp
  · have hn : symmDiff s t ≠ univ := by
      intro hst
      exact h ((symmDiff_eq_univ_iff s t).mp hst).symm
    simp [hn, h]

/-- The perfect quantum pairing is precisely the Frobenius trace of multiplication. -/
theorem quantumPairing_eq_trace_mul (q : ι → k) (a b : SphereQuantumPresentation q) :
    quantumPairing q a b = quantumTrace q (a * b) := by
  let tr : SphereQuantumPresentation q →ₗ[k] Module.Dual k (SphereQuantumPresentation q) :=
    (LinearMap.mul k (SphereQuantumPresentation q)).compr₂ (quantumTrace q)
  have h : (quantumPairing q).toLinearMap = tr := by
    apply (quantumBasis q).ext
    intro s
    apply (quantumBasis q).ext
    intro t
    change quantumPairing q (quantumBasis q s) (quantumBasis q t) = _
    rw [quantumBasis_apply, quantumBasis_apply, quantumPairing_basis]
    exact (quantumTrace_mul_monomials q s t).symm
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) b

end JainFirst.PaperFaithful.CO2
