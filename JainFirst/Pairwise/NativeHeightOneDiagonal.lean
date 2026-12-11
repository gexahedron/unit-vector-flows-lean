module

public import JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Pairwise.NativeHeightCompletedReversal
import all JainFirst.Native.StripReversalClass

/-!
# One diagonal identity for the actual native height count

The existing antipodal reversal transports every complete isolated native
fibre to its reversed endpoint fibre. Its signed labelled-class formula
and the existing character comparison give one endpoint unit on that
whole fibre, over the original coefficient field.

Consequently one diagonal entry of the square of the actual four-chord
matrix suffices. The factor swap kills the two entries with one endpoint
bit; antipodal reversal transfers their vanishing to the other bit. The
support statement is derived from the existing native parity and free
reversal theorems. No shaped replacement matrix, reindexed carrier,
coefficient specialization or new geometric count is introduced.

The one diagonal boundary identity itself remains an explicit geometric
input. This file does not construct its compactified moduli space.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {K : Type} [Field K]
  (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))

variable {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- Antipodal reversal transports the original weights on any complete
endpoint fibre by one unit in the given coefficient field. -/
theorem exists_nativeHeightReversal_cross_fibre_scalar (lambda : Fin 3 → Kˣ) :
    ∃ c : Kˣ, ∀ q : IsolatedStrip input output,
      nativeModuliWeight lambda
          ((nativeHeightReversal ε D hH hρ).isolatedStripHomeomorph q).val =
        c * nativeModuliWeight lambda q.val := by
  classical
  cases isEmpty_or_nonempty (IsolatedStrip input output) with
  | inl he =>
    let := he
    exact ⟨1, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : IsolatedStrip input output := Classical.choice hn
    obtain ⟨c, hc⟩ := exists_nativePolygonWeight_antipode_scalar lambda q₀.val.polygonClass
    refine ⟨c, fun q ↦ ?_⟩
    change nativePolygonWeight lambda
        ((nativeHeightReversal ε D hH hρ).isolatedStripHomeomorph q).val.polygonClass =
      c * nativePolygonWeight lambda q.val.polygonClass
    rw [StripAntiSymmetry.isolatedStripHomeomorph_polygonClass,
      nativeHeightReversal_labelledClassMap]
    exact hc q.val.polygonClass (nativeModuli_boundary_eq q.val q₀.val)

/-- Reversal compares the full finite native sums, with the original
weights and the actual reversed full chord paths. -/
theorem nativeHeightReversal_cross_fibre_finite_count
    [Fintype (IsolatedStrip input output)]
    [Fintype (IsolatedStrip ((nativeHeightReversal ε D hH hρ).chord output)
      ((nativeHeightReversal ε D hH hρ).chord input))]
    (lambda : Fin 3 → Kˣ) :
    ∃ c : Kˣ,
      (∑ q : IsolatedStrip ((nativeHeightReversal ε D hH hρ).chord output)
        ((nativeHeightReversal ε D hH hρ).chord input),
          (nativeModuliWeight lambda q.val : K)) =
        (c : K) * ∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K) := by
  obtain ⟨c, hc⟩ := exists_nativeHeightReversal_cross_fibre_scalar ε D hH hρ
    (input := input) (output := output) lambda
  have hCoeff (q : IsolatedStrip input output) :
      (nativeModuliWeight lambda
        ((nativeHeightReversal ε D hH hρ).isolatedStripHomeomorph q).val : K) =
      (c : K) * (nativeModuliWeight lambda q.val : K) :=
    congrArg (fun z : Kˣ ↦ (z : K)) (hc q)
  refine ⟨c, ?_⟩
  calc
    _ = ∑ q : IsolatedStrip input output,
        (nativeModuliWeight lambda
          ((nativeHeightReversal ε D hH hρ).isolatedStripHomeomorph q).val : K) :=
      ((nativeHeightReversal ε D hH hρ).isolatedStripHomeomorph.toEquiv.sum_comp
        (fun q ↦ (nativeModuliWeight lambda q.val : K))).symm
    _ = _ := by simp only [hCoeff, ← Finset.mul_sum]

variable [rigid : ∀ (input output : HamiltonianChord D
    (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)]

include hρ in
/-- The actual matrix reversal exchanges the endpoint bit and reverses
the input/output order, with the same native finite-count convention. -/
theorem nativeHeightFiniteMatrix_cross_fibre_reversal (lambda : Fin 3 → Kˣ)
    (x y : Bool × Bool) :
    ∃ c : Kˣ,
      nativeHeightFiniteMatrix ε D hH lambda (x.1, !x.2) (y.1, !y.2) =
        (c : K) * nativeHeightFiniteMatrix ε D hH lambda y x := by
  have h := nativeHeightReversal_cross_fibre_finite_count ε D hH hρ
    (input := nativeHeightFourChord ε D hH x)
    (output := nativeHeightFourChord ε D hH y) lambda
  change ∃ c : Kˣ, nativeHeightFiniteCount D lambda _ _ =
    (c : K) * nativeHeightFiniteCount D lambda _ _ at h
  obtain ⟨ox, ix⟩ := x
  obtain ⟨oy, iy⟩ := y
  rw [nativeHeightFourChord_reversal, nativeHeightFourChord_reversal] at h
  exact h

private theorem bool_matrix_zero_of_one_diagonal
    (σ : K ≃+* K) (M : Matrix (Bool × Bool) (Bool × Bool) K)
    (hSupport : ∀ (y x : Bool × Bool), y ≠ (!x.1, x.2) → M y x = 0)
    (hDiagonal : (M * M) (false, false) (false, false) = 0)
    (hSwap : ∀ (x y : Bool × Bool), ∃ c : Kˣ,
      M (!y.1, y.2) (!x.1, x.2) = (c : K) * σ (M y x))
    (hReversal : ∀ (x y : Bool × Bool), ∃ c : Kˣ,
      M (x.1, !x.2) (y.1, !y.2) = (c : K) * M y x) : M = 0 := by
  have hProd : M (false, false) (true, false) * M (true, false) (false, false) = 0 := by
    calc
      _ = ∑ z : Bool × Bool, M (false, false) z * M z (false, false) := by
        symm
        apply Finset.sum_eq_single (true, false)
        · intro z _hz hne
          rw [hSupport z (false, false) hne, mul_zero]
        · intro hnot
          exact (hnot (Finset.mem_univ _)).elim
      _ = (M * M) (false, false) (false, false) := rfl
      _ = 0 := hDiagonal
  obtain ⟨c, hc⟩ := hSwap (false, false) (true, false)
  obtain ⟨h₀₀, h₁₀⟩ := SemilinearVertexCancellation.pair_eq_zero_of_semilinear_swap
    σ (M (true, false) (false, false)) (M (false, false) (true, false)) 1 c
    (by simpa only [mul_comm] using hProd) (by simpa using hc)
  obtain ⟨d, hd⟩ := hReversal (false, false) (true, false)
  have h₁₁ : M (false, true) (true, true) = 0 := by simpa [h₀₀] using hd
  obtain ⟨e, he⟩ := hReversal (true, false) (false, false)
  have h₀₁ : M (true, true) (false, true) = 0 := by simpa [h₁₀] using he
  have hColumn (x : Bool × Bool) : M (!x.1, x.2) x = 0 := by
    obtain ⟨o, i⟩ := x
    cases o <;> cases i
    all_goals first
      | exact h₀₀
      | exact h₀₁
      | exact h₁₀
      | exact h₁₁
  ext y x
  by_cases hy : y = (!x.1, x.2)
  · subst y
    exact hColumn x
  · exact hSupport y x hy

variable
  (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          (D.complexStructure.tangentEndomorphism (t, p) v))

include hρ hP in
/-- One diagonal boundary identity annihilates the actual full native
height matrix over its original field and compatible incident units. -/
theorem nativeHeightFiniteMatrix_eq_zero_of_one_diagonal [CharP K 2]
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hParity : ∀ (input output : HamiltonianChord D
        (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm output) + 1)
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (hDiagonal : (nativeHeightFiniteMatrix ε D hH lambda *
      nativeHeightFiniteMatrix ε D hH lambda) (false, false) (false, false) = 0) :
    nativeHeightFiniteMatrix ε D hH lambda = 0 := by
  exact bool_matrix_zero_of_one_diagonal σ _
    (nativeHeightFiniteMatrix_support ε D hH hρ hε hπ hParity lambda) hDiagonal
    (nativeHeightFiniteMatrix_swap ε D hH hρ hP lambda σ hσ)
    (nativeHeightFiniteMatrix_cross_fibre_reversal ε D hH hρ lambda)

include hρ hP in
/-- Every complete original native coefficient fibre vanishes from the
single diagonal identity on the same datum; the chord carrier is unchanged. -/
theorem nativeHeightFinite_count_eq_zero_of_one_diagonal [CharP K 2]
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hParity : ∀ (input output : HamiltonianChord D
        (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm output) + 1)
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (hDiagonal : (nativeHeightFiniteMatrix ε D hH lambda *
      nativeHeightFiniteMatrix ε D hH lambda) (false, false) (false, false) = 0)
    (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  have hZero := nativeHeightFiniteMatrix_eq_zero_of_one_diagonal
    ε D hH hρ hP hε hπ hParity lambda σ hσ hDiagonal
  obtain ⟨x, rfl⟩ := (nativeHeightFourChordEquiv ε D hH hε hπ).surjective input
  obtain ⟨y, rfl⟩ := (nativeHeightFourChordEquiv ε D hH hε hπ).surjective output
  exact congrArg (fun M : Matrix (Bool × Bool) (Bool × Bool) K ↦ M y x) hZero

end JainFirst.Pairwise.NativeTorusWeights
