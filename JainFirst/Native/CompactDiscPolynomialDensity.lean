module

public import JainFirst.Native.CompactDiscPolynomialSolutions
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.Push

/-!
# Ordinary polynomial density for compactly supported finite measures

Polynomials in a complex coordinate and its conjugate are dense in `Lp` for
every finite regular measure concentrated on a compact subset of the complex
plane, and every finite exponent `p ≥ 1`. The measure may be supported on the
open unit disc: no identification of open-disc and closed-disc Sobolev spaces
is needed. Uniform approximation takes place on a compact containing set.
-/

@[expose] public noncomputable section

open Complex ComplexConjugate MeasureTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff

namespace JainFirst.Native.CompactDiscPolynomial

set_option backward.isDefEq.respectTransparency false

/-- Evaluation of a polynomial in the coordinate and its complex conjugate. -/
def polynomialValue (P : MvPolynomial Bool ℂ) (z : ℂ) : ℂ :=
  MvPolynomial.eval (Bool.rec z (conj z)) P

theorem polynomialValue_continuous (P : MvPolynomial Bool ℂ) :
    Continuous (polynomialValue P) := by
  apply P.continuous_eval.comp
  apply continuous_pi
  intro i
  cases i
  · exact continuous_id
  · exact continuous_star

/-- Restriction of these polynomials to any subset, as an algebra homomorphism. -/
def polynomialOn (K : Set ℂ) : MvPolynomial Bool ℂ →ₐ[ℂ] C(K, ℂ) where
  toFun P := ⟨fun z ↦ polynomialValue P z, (polynomialValue_continuous P).comp continuous_subtype_val⟩
  map_zero' := by ext z; simp [polynomialValue]
  map_one' := by ext z; simp [polynomialValue]
  map_add' P Q := by ext z; simp [polynomialValue]
  map_mul' P Q := by ext z; simp [polynomialValue]
  commutes' c := by ext z; simp [polynomialValue, MvPolynomial.algebraMap_eq]

@[simp] theorem polynomialOn_apply (K : Set ℂ) (P : MvPolynomial Bool ℂ) (z : K) :
    polynomialOn K P z = polynomialValue P z := rfl

/-- The representation is a finite sum of exactly the monomials already solved. -/
theorem polynomialValue_eq_sum (P : MvPolynomial Bool ℂ) (z : ℂ) :
    polynomialValue P z =
      ∑ d ∈ P.support, P.coeff d * z ^ d false * (conj z) ^ d true := by
  rw [polynomialValue, MvPolynomial.eval_eq']
  apply Finset.sum_congr rfl
  intro d _
  simp only [Fintype.prod_bool]
  ring

private theorem starClosure_le_polynomialOn_range (K : Set ℂ) :
    ((polynomialFunctions K).starClosure : Set C(K, ℂ)) ⊆ Set.range (polynomialOn K) := by
  intro f hf
  rw [polynomialFunctions.starClosure_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    push _ ∈ _ at hf
    rw [star_eq_iff_star_eq, eq_comm (b := f)] at hf
    obtain (rfl | rfl) := hf
    · refine ⟨MvPolynomial.X false, ?_⟩
      ext z
      simp [polynomialValue]
    · refine ⟨MvPolynomial.X true, ?_⟩
      ext z
      simp [polynomialValue]
  | algebraMap c =>
    exact ⟨algebraMap ℂ (MvPolynomial Bool ℂ) c, (polynomialOn K).commutes c⟩
  | add f g _ _ hf hg =>
    rcases hf with ⟨P, rfl⟩
    rcases hg with ⟨Q, rfl⟩
    exact ⟨P + Q, map_add _ _ _⟩
  | mul f g _ _ hf hg =>
    rcases hf with ⟨P, rfl⟩
    rcases hg with ⟨Q, rfl⟩
    exact ⟨P * Q, map_mul _ _ _⟩

/-- Ordinary Stone--Weierstrass approximation by coordinate-conjugate polynomials. -/
theorem polynomialOn_denseRange (K : Set ℂ) [CompactSpace K] :
    DenseRange (polynomialOn K) := by
  have hd : Dense ((polynomialFunctions K).starClosure : Set C(K, ℂ)) := by
    rw [dense_iff_closure_eq, ← StarSubalgebra.topologicalClosure_coe,
      polynomialFunctions.starClosure_topologicalClosure]
    rfl
  exact hd.mono (starClosure_le_polynomialOn_range K)

variable (K : Set ℂ) [CompactSpace K] (μ : Measure ℂ) [IsFiniteMeasure μ]
  (p : ℝ≥0∞) (hK : ∀ᵐ z ∂μ, z ∈ K)

include hK in
/-- Compact support of the measure suffices for every polynomial to belong to `Lp`. -/
theorem polynomialValue_memLp (P : MvPolynomial Bool ℂ) :
    MemLp (polynomialValue P) p μ := by
  apply MemLp.of_bound (polynomialValue_continuous P).aestronglyMeasurable
    ‖polynomialOn K P‖
  filter_upwards [hK] with z hz
  exact (polynomialOn K P).norm_coe_le_norm ⟨z, hz⟩

/-- The actual `Lp` class of a global coordinate-conjugate polynomial. -/
def polynomialToLp (P : MvPolynomial Bool ℂ) : Lp ℂ p μ :=
  (polynomialValue_memLp K μ p hK P).toLp (polynomialValue P)

theorem polynomialToLp_coeFn (P : MvPolynomial Bool ℂ) :
    polynomialToLp K μ p hK P =ᵐ[μ] polynomialValue P :=
  MemLp.coeFn_toLp _

/-- Density is in the actual finite measure, even when its support is an open subset
of the compact set used for uniform approximation. -/
theorem polynomialToLp_denseRange [Fact (1 ≤ p)] [μ.WeaklyRegular] (hp : p ≠ ⊤) :
    DenseRange (polynomialToLp K μ p hK) := by
  have hsub : Set.range (BoundedContinuousFunction.toLp p μ ℂ :
      (ℂ →ᵇ ℂ) →L[ℂ] Lp ℂ p μ) ⊆ closure (Set.range (polynomialToLp K μ p hK)) := by
    rintro _ ⟨f, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let C : ℝ := measureUnivNNReal μ ^ p.toReal⁻¹
    have hC : 0 ≤ C := by positivity
    let δ : ℝ := ε / (C + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let fK : C(K, ℂ) := f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨P, hP⟩ := (polynomialOn_denseRange K).exists_dist_lt fK hδ
    refine ⟨polynomialToLp K μ p hK P, ⟨P, rfl⟩, ?_⟩
    have hb : ∀ᵐ z ∂μ,
        ‖(BoundedContinuousFunction.toLp p μ ℂ f - polynomialToLp K μ p hK P) z‖ ≤ δ := by
      filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp p μ ℂ f)
          (polynomialToLp K μ p hK P),
        BoundedContinuousFunction.coeFn_toLp p μ ℂ f,
        polynomialToLp_coeFn K μ p hK P, hK] with z hsub hf hpoly hz
      rw [hsub]
      change ‖(BoundedContinuousFunction.toLp p μ ℂ f) z -
        polynomialToLp K μ p hK P z‖ ≤ δ
      rw [hf, hpoly]
      exact ((fK - polynomialOn K P).norm_coe_le_norm ⟨z, hz⟩).trans
        (by simpa only [dist_eq_norm] using hP.le)
    rw [dist_eq_norm]
    refine (Lp.norm_le_of_ae_bound hδ.le hb).trans_lt ?_
    change C * δ < ε
    have heq : (C + 1) * δ = ε := by
      dsimp [δ]
      field_simp
    nlinarith
  intro f
  exact closure_minimal hsub isClosed_closure
    ((BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ hp) f)

/-- The polynomial right-hand sides supplied by density have the already constructed
global smooth rotating-line solutions. -/
theorem exists_polynomial_solution (k : ℤ) (hk : -1 ≤ k) (P : MvPolynomial Bool ℂ) :
    ∃ ξ : ℂ → ℂ, ContDiff ℝ ∞ ξ ∧
      (∀ z, TauCeti.conjWirtingerDeriv ξ z 1 = polynomialValue P z) ∧
      (∀ z ∈ Metric.sphere (0 : ℂ) 1, ξ z = z ^ k * conj (ξ z)) := by
  obtain ⟨ξ, hξ, hD, hB⟩ := exists_finite_sum_solution P.support k hk P.coeff
    (fun d ↦ d false) (fun d ↦ d true)
  refine ⟨ξ, hξ, ?_, hB⟩
  intro z
  rw [hD, polynomialValue_eq_sum]

end JainFirst.Native.CompactDiscPolynomial
