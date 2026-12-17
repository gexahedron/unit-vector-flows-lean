module

public import JainFirst.Pairwise.NativeHeightCompletedReversal
public import JainFirst.Pairwise.NativeHeightFiniteLaurentCount
public import JainFirst.Pairwise.InvolutiveScalarCounts

/-!
# Symmetry of finite counts on the original native height fibres

The physical reversal and factor swap are the existing homeomorphisms
of the entire isolated-strip carriers. Their actual labelled-class
identities give endpoint units in the coefficient field itself. The
finite sums below use the original `nativeModuliWeight`; no degree
support or completed coefficient field is required.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {K : Type} [Field K]
  (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))
  (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          (D.complexStructure.tangentEndomorphism (t, p) v))

/-- Reversal transports the original coefficient by one unit on the whole
paired-end fibre, including an empty fibre. -/
theorem exists_nativeHeightReversal_finite_scalar
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true))
    (lambda : Fin 3 → Kˣ) :
    ∃ c : Kˣ, ∀ q : IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x),
      nativeModuliWeight lambda (nativeHeightReversalIsolated ε D hH hρ x q).val =
        c * nativeModuliWeight lambda q.val := by
  classical
  cases isEmpty_or_nonempty
      (IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x)) with
  | inl he =>
    let := he
    exact ⟨1, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x) :=
      Classical.choice hn
    obtain ⟨c, hc⟩ := exists_nativePolygonWeight_antipode_scalar lambda q₀.val.polygonClass
    refine ⟨c, fun q ↦ ?_⟩
    change nativePolygonWeight lambda
        (nativeHeightReversalIsolated ε D hH hρ x q).val.polygonClass =
      c * nativePolygonWeight lambda q.val.polygonClass
    rw [nativeHeightReversalIsolated_polygonClass]
    exact hc q.val.polygonClass (nativeModuli_boundary_eq q.val q₀.val)

/-- The complete finite original count between antipodally paired chords
vanishes in characteristic two. -/
theorem nativeHeightReversal_finite_count_eq_zero [CharP K 2]
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true))
    [Fintype (IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x))]
    (lambda : Fin 3 → Kˣ) :
    (∑ q : IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x),
      (nativeModuliWeight lambda q.val : K)) = 0 := by
  obtain ⟨c, hc⟩ := exists_nativeHeightReversal_finite_scalar ε D hH hρ x lambda
  exact InvolutiveScalarCounts.count_eq_zero_of_scalar_involution
    (nativeHeightReversalIsolated ε D hH hρ x)
    (nativeHeightReversalIsolated_involutive ε D hH hρ x)
    (nativeHeightReversalIsolated_ne_self ε D hH hρ x)
    (fun q ↦ nativeModuliWeight lambda q.val) (c : K)
    (fun q ↦ congrArg (fun z : Kˣ ↦ (z : K)) (hc q))

variable {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The coherent integer evaluation has its semilinear endpoint unit in
the original coefficient field. -/
theorem exists_nativeHeightSwap_degree_scalar
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) :
    ∃ c : Kˣ, ∀ q : IsolatedStrip input output,
      nativeIsolatedCoefficient lambda (nativeHeightSwapIsolated ε D hH hρ hP q) =
        c * Units.map σ.toMonoidHom (nativeIsolatedCoefficient lambda q) := by
  classical
  cases isEmpty_or_nonempty (IsolatedStrip input output) with
  | inl he =>
    let := he
    exact ⟨1, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : IsolatedStrip input output := Classical.choice hn
    refine ⟨nativeDegreeWeight lambda (nativeSwapLabelledClassMap q₀.val.polygonClass) /
      Units.map σ.toMonoidHom (nativeDegreeWeight lambda q₀.val.polygonClass), ?_⟩
    intro q
    change nativeDegreeWeight lambda
        (nativeHeightSwapIsolated ε D hH hρ hP q).val.polygonClass = _
    rw [nativeHeightSwapIsolated_polygonClass]
    exact div_eq_iff_eq_mul.mp (nativeDegreeWeight_swap_ratio_same_boundary lambda σ hσ
      q.val.polygonClass q₀.val.polygonClass (nativeModuli_boundary_eq q.val q₀.val))

/-- The original native weights have the same finite semilinear transport,
after comparing their actual endpoint gauges. -/
theorem exists_nativeHeightSwap_finite_scalar
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) :
    ∃ c : Kˣ, ∀ q : IsolatedStrip input output,
      nativeModuliWeight lambda (nativeHeightSwapIsolated ε D hH hρ hP q).val =
        c * Units.map σ.toMonoidHom (nativeModuliWeight lambda q.val) := by
  obtain ⟨a, ha⟩ := exists_nativeIsolatedCoefficient_nativeModuli_scalar
    (input := input) (output := output) lambda
  obtain ⟨b, hb⟩ := exists_nativeIsolatedCoefficient_nativeModuli_scalar
    (input := nativeHeightSwappedChord ε D hH hρ hP input)
    (output := nativeHeightSwappedChord ε D hH hρ hP output) lambda
  obtain ⟨c, hc⟩ := exists_nativeHeightSwap_degree_scalar ε D hH hρ hP
    (input := input) (output := output) lambda σ hσ
  refine ⟨b⁻¹ * c * Units.map σ.toMonoidHom a, fun q ↦ ?_⟩
  apply mul_left_cancel (a := b)
  rw [← hb, hc, ha, map_mul]
  simp [mul_assoc]

/-- The actual factor swap relates the two full finite native sums over
the coefficient field itself. -/
theorem nativeHeightSwap_finite_count
    [Fintype (IsolatedStrip input output)]
    [Fintype (IsolatedStrip (nativeHeightSwappedChord ε D hH hρ hP input)
      (nativeHeightSwappedChord ε D hH hρ hP output))]
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) :
    ∃ c : Kˣ,
      (∑ q : IsolatedStrip (nativeHeightSwappedChord ε D hH hρ hP input)
        (nativeHeightSwappedChord ε D hH hρ hP output),
          (nativeModuliWeight lambda q.val : K)) =
      (c : K) * σ (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) := by
  obtain ⟨c, hc⟩ := exists_nativeHeightSwap_finite_scalar ε D hH hρ hP
    (input := input) (output := output) lambda σ hσ
  have hCoeff (q : IsolatedStrip input output) :
      (nativeModuliWeight lambda (nativeHeightSwapIsolated ε D hH hρ hP q).val : K) =
        (c : K) * σ (nativeModuliWeight lambda q.val : K) :=
    congrArg (fun z : Kˣ ↦ (z : K)) (hc q)
  refine ⟨c, ?_⟩
  calc
    _ = ∑ q : IsolatedStrip input output,
        (nativeModuliWeight lambda (nativeHeightSwapIsolated ε D hH hρ hP q).val : K) :=
      ((nativeHeightSwapIsolated ε D hH hρ hP).toEquiv.sum_comp
        (fun q ↦ (nativeModuliWeight lambda q.val : K))).symm
    _ = _ := by simp only [hCoeff, ← Finset.mul_sum, map_sum]

end JainFirst.Pairwise.NativeTorusWeights
