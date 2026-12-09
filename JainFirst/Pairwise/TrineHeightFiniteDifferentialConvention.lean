module

public import JainFirst.Pairwise.NativeHeightFiniteVertex

/-!
# The negative-to-positive endpoint convention for the finite height count

The native strip carrier lists its positive end first and its negative
end second. Placing the positive end in the matrix row therefore
transposes the native finite-count matrix. This is only an endpoint
indexing convention: the strip, its oriented relative class, and its
coefficient weight are unchanged.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {K : Type} [Field K]
  (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
  [rigid : ∀ (input output : HamiltonianChord D
    (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)]

/-- The actual weighted finite count with its positive end in the row
and its negative end in the column. The native endpoint fibre is the
same one, with its original order of parameters. -/
def nativeHeightNegativeToPositiveFiniteDifferential (lambda : Fin 3 → Kˣ) :
    Matrix (Bool × Bool) (Bool × Bool) K := fun positive negative ↦
  nativeHeightFiniteCount D lambda
    (nativeHeightFourChord ε D hH positive) (nativeHeightFourChord ε D hH negative)

/-- Each entry counts the original geometric strip fibre with the
original coefficient, without reversing any strip or inverting a weight. -/
theorem nativeHeightNegativeToPositiveFiniteDifferential_apply
    (lambda : Fin 3 → Kˣ) (positive negative : Bool × Bool) :
    nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda positive negative =
      ∑ q : IsolatedStrip (nativeHeightFourChord ε D hH positive)
          (nativeHeightFourChord ε D hH negative), (nativeModuliWeight lambda q.val : K) := rfl

/-- Changing only this endpoint indexing convention is exactly matrix
transposition. -/
theorem nativeHeightNegativeToPositiveFiniteDifferential_eq_transpose
    (lambda : Fin 3 → Kˣ) :
    nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda =
      (nativeHeightFiniteMatrix ε D hH lambda).transpose := rfl

/-- Vanishing is independent of the two endpoint indexing conventions. -/
theorem nativeHeightNegativeToPositiveFiniteDifferential_eq_zero_iff
    (lambda : Fin 3 → Kˣ) :
    nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda = 0 ↔
      nativeHeightFiniteMatrix ε D hH lambda = 0 := by
  rw [nativeHeightNegativeToPositiveFiniteDifferential_eq_transpose, Matrix.transpose_eq_zero]

/-- The same finite square identity holds in either endpoint convention. -/
theorem nativeHeightNegativeToPositiveFiniteDifferential_square_eq_zero_iff
    (lambda : Fin 3 → Kˣ) :
    nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda *
        nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda = 0 ↔
      nativeHeightFiniteMatrix ε D hH lambda * nativeHeightFiniteMatrix ε D hH lambda = 0 := by
  rw [nativeHeightNegativeToPositiveFiniteDifferential_eq_transpose,
    ← Matrix.transpose_mul, Matrix.transpose_eq_zero]

/-- The reindexed matrix vanishes exactly when every original endpoint
fibre has zero count. The endpoint variables here follow the geometric
negative-to-positive order, while the native carrier keeps its own order. -/
theorem nativeHeightNegativeToPositiveFiniteDifferential_eq_zero_iff_all_counts_zero
    (hε : 0 < ε) (hπ : ε < Real.pi) (lambda : Fin 3 → Kˣ) :
    nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda = 0 ↔
      ∀ negative positive : HamiltonianChord D (nativeLabels false) (nativeLabels true),
        (∑ q : IsolatedStrip positive negative, (nativeModuliWeight lambda q.val : K)) = 0 := by
  constructor
  · intro hZero negative positive
    obtain ⟨y,rfl⟩ := (nativeHeightFourChordEquiv ε D hH hε hπ).surjective positive
    obtain ⟨x,rfl⟩ := (nativeHeightFourChordEquiv ε D hH hε hπ).surjective negative
    exact congrArg (fun M : Matrix (Bool × Bool) (Bool × Bool) K ↦ M y x) hZero
  · intro hCounts
    ext positive negative
    exact hCounts (nativeHeightFourChord ε D hH negative) (nativeHeightFourChord ε D hH positive)

variable
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t,ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t,p) v))
  (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t,swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          (D.complexStructure.tangentEndomorphism (t,p) v))

include hρ hP in
/-- The actual characteristic-two finite cancellation applies directly
to the negative-to-positive differential. Its geometric square identity
is retained as the same explicit premise. -/
theorem nativeHeightNegativeToPositiveFiniteDifferential_eq_zero_of_square_eq_zero [CharP K 2]
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hParity : ∀ (input output : HamiltonianChord D
        (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm output) + 1)
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (hSquare : nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda *
      nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda = 0) :
    nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda = 0 := by
  apply (nativeHeightNegativeToPositiveFiniteDifferential_eq_zero_iff ε D hH lambda).2
  exact nativeHeightFiniteMatrix_eq_zero ε D hH hρ hP hε hπ hParity lambda σ hσ
    ((nativeHeightNegativeToPositiveFiniteDifferential_square_eq_zero_iff ε D hH lambda).1 hSquare)

include hρ hP in
/-- Consequently every prescribed negative-to-positive endpoint fibre
has total finite count zero in this convention. -/
theorem nativeHeightNegativeToPositiveFiniteDifferential_count_eq_zero [CharP K 2]
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hParity : ∀ (input output : HamiltonianChord D
        (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm output) + 1)
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (hSquare : nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda *
      nativeHeightNegativeToPositiveFiniteDifferential ε D hH lambda = 0)
    (negative positive : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    (∑ q : IsolatedStrip positive negative, (nativeModuliWeight lambda q.val : K)) = 0 := by
  have hZero := nativeHeightNegativeToPositiveFiniteDifferential_eq_zero_of_square_eq_zero
    ε D hH hρ hP hε hπ hParity lambda σ hσ hSquare
  exact (nativeHeightNegativeToPositiveFiniteDifferential_eq_zero_iff_all_counts_zero
    ε D hH hε hπ lambda).1 hZero negative positive

end JainFirst.Pairwise.NativeTorusWeights
