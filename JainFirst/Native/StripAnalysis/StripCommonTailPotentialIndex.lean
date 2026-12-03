module

public import JainFirst.Native.StripAnalysis.StripJetCompactPotentialIndex
public import JainFirst.Native.StripAnalysis.Rellich
import all JainFirst.Native.StripAnalysis.Rellich

/-!
# Equal asymptotic potentials in the weighted strip index

A Hamiltonian linearization can have a nonzero limiting zeroth-order term.
It is the difference of two potentials with the same end models that is
compact on the growing-weight completion.  Neither potential is required
to vanish or to be compact individually.

The common model below may depend on the longitudinal coordinate.  In
particular it can choose different, nonzero operators at the two ends.
The index comparison still concerns the literal completed jet operators.
-/

public noncomputable section

open Filter MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- Common, possibly nonzero and different, end models cancel before applying
Rellich compactness to the actual growing-weight value component. -/
theorem isCompactOperator_stripPotential_sub_of_common_tails
    (δ : ℝ) (hδ : 0 ≤ δ) (P : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (S T : Lp (V →L[ℝ] V) ∞ μ)
    (B : (ℝ × ℝ) → V →L[ℝ] V)
    (εS εT : ℕ → ℝ) (hεS : ∀ n, 0 ≤ εS n) (hεT : ∀ n, 0 ≤ εT n)
    (hlimS : Tendsto εS atTop (𝓝 0)) (hlimT : Tendsto εT atTop (𝓝 0))
    (hS : ∀ n : ℕ, ∀ᵐ z ∂μ, (n : ℝ) < |z.1| → ‖S z - B z‖ ≤ εS n)
    (hT : ∀ n : ℕ, ∀ᵐ z ∂μ, (n : ℝ) < |z.1| → ‖T z - B z‖ ≤ εT n) :
    IsCompactOperator ((Lp.operatorMultiplication p (S - T)).comp
      (stripGrowingValueL δ P p)) := by
  apply isCompactOperator_stripGrowingValue_mul_of_vanishing δ hδ P hp (S - T)
    (fun n ↦ εS n + εT n) (fun n ↦ add_nonneg (hεS n) (hεT n))
    (by simpa only [add_zero] using hlimS.add hlimT)
  intro n
  filter_upwards [Lp.coeFn_sub S T, hS n, hT n] with z hsub hs ht
  intro hz
  rw [hsub]
  calc
    ‖S z - T z‖ = ‖(S z - B z) - (T z - B z)‖ := by congr 1; abel
    _ ≤ ‖S z - B z‖ + ‖T z - B z‖ := norm_sub_le _ _
    _ ≤ εS n + εT n := add_le_add (hs hz) (ht hz)

/-- Equal asymptotic potentials preserve the complete integer Fredholm index.
The reference operator can itself have a nonzero end potential. -/
theorem fredholm_index_stripJetOperator_of_common_tail_potentials
    (δ : ℝ) (hδ : 0 ≤ δ) (P : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (M N : Lp (V × V × V →L[ℝ] V) ∞ μ)
    (S T : Lp (V →L[ℝ] V) ∞ μ)
    (hcoeff : ∀ᵐ z ∂μ, ∀ q : V × V × V,
      M z q = N z q + (S z - T z) q.1)
    (B : (ℝ × ℝ) → V →L[ℝ] V)
    (εS εT : ℕ → ℝ) (hεS : ∀ n, 0 ≤ εS n) (hεT : ∀ n, 0 ≤ εT n)
    (hlimS : Tendsto εS atTop (𝓝 0)) (hlimT : Tendsto εT atTop (𝓝 0))
    (hS : ∀ n : ℕ, ∀ᵐ z ∂μ, (n : ℝ) < |z.1| → ‖S z - B z‖ ≤ εS n)
    (hT : ∀ n : ℕ, ∀ᵐ z ∂μ, (n : ℝ) < |z.1| → ‖T z - B z‖ ≤ εT n)
    (hFred : (stripJetOperator δ P p N).IsFredholm) :
    (stripJetOperator δ P p M).IsFredholm ∧
      (stripJetOperator δ P p M).index = (stripJetOperator δ P p N).index := by
  apply fredholm_index_stripJetOperator_of_compact_potential_difference δ P p M N (S - T)
  · filter_upwards [hcoeff, Lp.coeFn_sub S T] with z hc hz
    intro q
    simpa only [hz, Pi.sub_apply] using hc q
  · simpa only [stripGrowingValueL] using
      isCompactOperator_stripPotential_sub_of_common_tails δ hδ P hp S T B
        εS εT hεS hεT hlimS hlimT hS hT
  · exact hFred

/-- Pointwise identification of the two actual zeroth-order slots suffices;
the compactness premise is derived from their shared asymptotic model. -/
theorem fredholm_index_stripJetOperator_of_common_principal_and_tails
    (δ : ℝ) (hδ : 0 ≤ δ) (P : Bool → ℝ → Submodule ℝ V)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (M N : Lp (V × V × V →L[ℝ] V) ∞ μ)
    (J : (ℝ × ℝ) → V →L[ℝ] V) (S T : Lp (V →L[ℝ] V) ∞ μ)
    (hM : ∀ᵐ z ∂μ, ∀ q : V × V × V, M z q = q.2.1 + J z q.2.2 + S z q.1)
    (hN : ∀ᵐ z ∂μ, ∀ q : V × V × V, N z q = q.2.1 + J z q.2.2 + T z q.1)
    (B : (ℝ × ℝ) → V →L[ℝ] V)
    (εS εT : ℕ → ℝ) (hεS : ∀ n, 0 ≤ εS n) (hεT : ∀ n, 0 ≤ εT n)
    (hlimS : Tendsto εS atTop (𝓝 0)) (hlimT : Tendsto εT atTop (𝓝 0))
    (hS : ∀ n : ℕ, ∀ᵐ z ∂μ, (n : ℝ) < |z.1| → ‖S z - B z‖ ≤ εS n)
    (hT : ∀ n : ℕ, ∀ᵐ z ∂μ, (n : ℝ) < |z.1| → ‖T z - B z‖ ≤ εT n)
    (hFred : (stripJetOperator δ P p N).IsFredholm) :
    (stripJetOperator δ P p M).IsFredholm ∧
      (stripJetOperator δ P p M).index = (stripJetOperator δ P p N).index := by
  apply fredholm_index_stripJetOperator_of_common_tail_potentials δ hδ P hp M N S T
    ?_ B εS εT hεS hεT hlimS hlimT hS hT hFred
  filter_upwards [hM, hN] with z hm hn
  intro q
  rw [hm q, hn q, sub_apply]
  abel

end JainFirst.Native.StripAnalysis
