module

public import JainFirst.Pairwise.TrineHeightIsolatedEnergy

/-!
# Finite coefficients of a single-degree native fibre

When a complete isolated native fibre is finite and has one canonical
degree, its existing completed count is a single Laurent monomial. The
coefficient is the ordinary finite sum of its original field-valued
weights. This does not evaluate arbitrary Laurent series at one.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct DiscreteLaurentCounts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] {D : StripData trineProductForm}
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The coherent integer-character coefficient differs from the original
native field-valued weight by one unit on each complete endpoint fibre. -/
theorem exists_nativeIsolatedCoefficient_nativeModuli_scalar (lambda : Fin 3 → Kˣ) :
    ∃ c : Kˣ, ∀ q : IsolatedStrip input output,
      nativeIsolatedCoefficient lambda q = c * nativeModuliWeight lambda q.val := by
  classical
  cases isEmpty_or_nonempty (IsolatedStrip input output) with
  | inl he =>
    let := he
    exact ⟨1, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : IsolatedStrip input output := Classical.choice hn
    refine ⟨nativeIsolatedCoefficient lambda q₀ / nativeModuliWeight lambda q₀.val, fun q ↦ ?_⟩
    have h := nativeModuliEvaluation_ratio_same_chords lambda
      (nativeDegreeEvaluation lambda) (nativeDegreeEvaluation_disc lambda) q.val q₀.val
    exact div_eq_iff_eq_mul.mp h

/-- Vanishing of the original finite native count also annihilates the
coherent coefficient used by the completed count. -/
theorem nativeFiniteCoefficient_eq_zero_of_native_count_zero
    [Fintype (IsolatedStrip input output)] (lambda : Fin 3 → Kˣ)
    (hzero : (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0) :
    (∑ q : IsolatedStrip input output, (nativeIsolatedCoefficient lambda q : K)) = 0 := by
  classical
  obtain ⟨c, hc⟩ := exists_nativeIsolatedCoefficient_nativeModuli_scalar
    (input := input) (output := output) lambda
  simp only [hc, Units.val_mul, ← Finset.mul_sum, hzero, mul_zero]

/-- The completed count of the whole finite single-degree fibre is the
monomial with its ordinary finite field-valued coefficient. -/
theorem nativeLaurentCount_eq_single_of_constant_degree
    [Fintype (IsolatedStrip input output)]
    (lambda : Fin 3 → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := input) (output := output))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite)
    (n : ℤ) (hn : ∀ q : IsolatedStrip input output, nativeIsolatedDegree q = n) :
    nativeLaurentCount lambda hbelow hfinite =
      HahnSeries.single n (∑ q : IsolatedStrip input output, (nativeIsolatedCoefficient lambda q : K)) := by
  classical
  ext k
  change (count nativeIsolatedDegree (fun q ↦ (nativeIsolatedCoefficient lambda q : K))
    hbelow hfinite).coeff k = _
  rw [count_coeff]
  by_cases hk : k = n
  · subst k
    simp [hn]
  · simp [hn, hk, Ne.symm hk]

/-- Vanishing of the finite field-valued coefficient gives vanishing of
the existing completed count on the unchanged carrier. -/
theorem nativeLaurentCount_eq_zero_of_finite_coefficient_zero
    [Fintype (IsolatedStrip input output)]
    (lambda : Fin 3 → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := input) (output := output))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite)
    (n : ℤ) (hn : ∀ q : IsolatedStrip input output, nativeIsolatedDegree q = n)
    (hzero : (∑ q : IsolatedStrip input output, (nativeIsolatedCoefficient lambda q : K)) = 0) :
    nativeLaurentCount lambda hbelow hfinite = 0 := by
  rw [nativeLaurentCount_eq_single_of_constant_degree lambda hbelow hfinite n hn, hzero]
  ext k
  simp

/-- The finite native cancellation over the original coefficient field
implies vanishing of the existing Laurent count, without specializing
arbitrary Laurent series. -/
theorem nativeLaurentCount_eq_zero_of_finite_native_count_zero
    [Fintype (IsolatedStrip input output)]
    (lambda : Fin 3 → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := input) (output := output))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite)
    (n : ℤ) (hn : ∀ q : IsolatedStrip input output, nativeIsolatedDegree q = n)
    (hzero : (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0) :
    nativeLaurentCount lambda hbelow hfinite = 0 :=
  nativeLaurentCount_eq_zero_of_finite_coefficient_zero lambda hbelow hfinite n hn
    (nativeFiniteCoefficient_eq_zero_of_native_count_zero lambda hzero)

end JainFirst.Pairwise.NativeTorusWeights
