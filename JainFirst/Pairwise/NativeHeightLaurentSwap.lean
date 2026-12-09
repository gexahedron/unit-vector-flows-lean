module

public import JainFirst.Pairwise.NativeHeightCompletedSwap
public import JainFirst.Pairwise.NativeVertexLaurentCount

/-!
# Semilinear transport of the complete actual vertex count

The fixed endpoint unit is obtained from the closed-character comparison for
the physical factor swap. The original integer monomial family is then summed
over every isolated native orbit. No coefficient or integer covariance of open
classes is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights DiscreteLaurentCounts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The physical swap has one semilinear endpoint unit on its complete
isolated carrier. The proof takes the character in the completed field. -/
theorem exists_nativeHeightSwap_completed_scalar
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) :
    ∃ c : (LaurentSeries K)ˣ, ∀ q : IsolatedStrip input output,
      nativeCompletedWeight lambda
        (nativeHeightSwapIsolated ε D hH hρ hP q).val.polygonClass =
      c * Units.map (coefficientEquiv σ).toMonoidHom
        (nativeCompletedWeight lambda q.val.polygonClass) := by
  classical
  have hτ (i : Fin 3) :
      Units.map (coefficientEquiv σ).toMonoidHom (nativeCompletedUnit (lambda i)) =
        nativeCompletedUnit (lambda (trineSwapIndex i)) := by
    change Units.map (coefficientMap σ.toRingHom).toMonoidHom
      (nativeCompletedUnit (lambda i)) = _
    rw [nativeCompletedUnit_map, hσ i]
  cases isEmpty_or_nonempty (IsolatedStrip input output) with
  | inl he =>
    let := he
    exact ⟨1, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : IsolatedStrip input output := Classical.choice hn
    refine ⟨nativeCompletedWeight lambda
      (nativeSwapLabelledClassMap q₀.val.polygonClass) /
        Units.map (coefficientEquiv σ).toMonoidHom
          (nativeCompletedWeight lambda q₀.val.polygonClass), ?_⟩
    intro q
    rw [nativeHeightSwapIsolated_polygonClass]
    apply div_eq_iff_eq_mul.mp
    exact nativeDegreeWeight_swap_ratio_same_boundary
      (fun i ↦ nativeCompletedUnit (lambda i)) (coefficientEquiv σ) hτ
      q.val.polygonClass q₀.val.polygonClass (nativeModuli_boundary_eq q.val q₀.val)

/-- The actual complete swap count, with both its coefficient and degree
transport supplied by the preceding geometric character theorem. -/
theorem nativeHeightSwap_laurentCount
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := input) (output := output))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite)
    (hbelowP : BddBelow (range (nativeIsolatedDegree
      (input := nativeHeightSwappedChord ε D hH hρ hP input)
      (output := nativeHeightSwappedChord ε D hH hρ hP output))))
    (hfiniteP : ∀ n : ℤ, {q : IsolatedStrip
      (nativeHeightSwappedChord ε D hH hρ hP input)
      (nativeHeightSwappedChord ε D hH hρ hP output) | nativeIsolatedDegree q = n}.Finite) :
    ∃ c : (LaurentSeries K)ˣ,
      nativeLaurentCount lambda hbelowP hfiniteP =
        (c : LaurentSeries K) * coefficientMap σ.toRingHom
          (nativeLaurentCount lambda hbelow hfinite) := by
  obtain ⟨c, hc⟩ := exists_nativeHeightSwap_completed_scalar ε D hH hρ hP
    (input := input) (output := output) lambda σ hσ
  refine ⟨c, hsum_transport σ.toRingHom (nativeLaurentFamily lambda hbelow hfinite)
    (nativeLaurentFamily lambda hbelowP hfiniteP)
    (nativeHeightSwapIsolated ε D hH hρ hP).toEquiv (c : LaurentSeries K) ?_⟩
  intro q
  rw [nativeLaurentFamily_apply, nativeLaurentFamily_apply]
  exact congrArg (fun z : (LaurentSeries K)ˣ ↦ (z : LaurentSeries K)) (hc q)

end JainFirst.Pairwise.NativeTorusWeights
