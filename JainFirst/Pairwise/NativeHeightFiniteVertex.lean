module

public import JainFirst.Pairwise.NativeHeightFiniteSymmetry
public import JainFirst.Pairwise.TrineHeightFamilyParity
public import JainFirst.Pairwise.SemilinearVertexCancellation
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineFrozenEndNeighbourhoods
import all JainFirst.Floer.Strip

/-!
# Vanishing of the actual finite four-chord count

The two Boolean coordinates are the actual circle and endpoint labels.
Opposite-degree support and free antipodal reversal leave only the
factor-swap entry in each column. Each diagonal square identity is then
one scalar product. The actual semilinear swap makes that entry zero.
Finiteness concerns the entire native isolated fibres; the geometric
square identity remains an explicit input.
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

/-- The four prescribed physical chords in the original coefficient labels. -/
def nativeHeightFourChord (b : Bool × Bool) :
    HamiltonianChord D (nativeLabels false) (nativeLabels true) :=
  nativeLabelChordEquiv (prescribedHeightChord D ε hH b.1 b.2)

/-- These four labels exhaust the whole native chord carrier. -/
def nativeHeightFourChordEquiv (hε : 0 < ε) (hπ : ε < Real.pi) :
    Bool × Bool ≃ HamiltonianChord D (nativeLabels false) (nativeLabels true) :=
  (prescribedHeightChordEquiv D ε hH hε hπ).trans nativeLabelChordEquiv

@[simp] theorem nativeHeightFourChordEquiv_apply (hε : 0 < ε) (hπ : ε < Real.pi)
    (b : Bool × Bool) :
    nativeHeightFourChordEquiv ε D hH hε hπ b = nativeHeightFourChord ε D hH b := rfl

@[simp] theorem nativeHeightFourChord_degree (hε : 0 < ε) (hπ : ε < Real.pi)
    (b : Bool × Bool) :
    trineHeightChordDegree ε hε hπ hH
      (nativeLabelChordEquiv.symm (nativeHeightFourChord ε D hH b)) =
        if b.1 = b.2 then 0 else 1 := by
  rw [nativeHeightFourChord, Equiv.symm_apply_apply]
  exact trineHeightChordDegree_prescribed ε hε hπ hH b.1 b.2

variable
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

/-- Antipodal reversal exchanges the two endpoints on the same circle. -/
theorem nativeHeightFourChord_reversal (other input : Bool) :
    (nativeHeightReversal ε D hH hρ).chord
        (nativeHeightFourChord ε D hH (other, input)) =
      nativeHeightFourChord ε D hH (other, !input) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change ambientAntipode (globalArcEndPoint other input) =
    globalArcEndPoint other (!input)
  exact ambientAntipode_globalArcEndPoint other input

/-- The ordinary factor swap exchanges the circles and fixes the endpoint bit. -/
theorem nativeHeightFourChord_swap (other input : Bool) :
    nativeHeightSwappedChord ε D hH hρ hP
        (nativeHeightFourChord ε D hH (other, input)) =
      nativeHeightFourChord ε D hH (!other, input) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  rw [nativeHeightSwappedChord_apply]
  change swapLast (globalArcEndPoint other input) = globalArcEndPoint (!other) input
  exact swapLast_globalArcEndPoint other input

variable [rigid : ∀ (input output : HamiltonianChord D
    (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)]

/-- The finite count of a whole native endpoint fibre. -/
def nativeHeightFiniteCount (lambda : Fin 3 → Kˣ)
    (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) : K :=
  ∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)

/-- The ordinary finite count on all sixteen actual endpoint fibres.
Rows are outputs and columns are inputs. -/
def nativeHeightFiniteMatrix (lambda : Fin 3 → Kˣ) :
    Matrix (Bool × Bool) (Bool × Bool) K := fun y x ↦
  nativeHeightFiniteCount D lambda
    (nativeHeightFourChord ε D hH x) (nativeHeightFourChord ε D hH y)

include hρ in
/-- The actual same-circle entry vanishes by free reversal of its whole fibre. -/
theorem nativeHeightFiniteMatrix_reversal_zero [CharP K 2] (lambda : Fin 3 → Kˣ)
    (other input : Bool) :
    nativeHeightFiniteMatrix ε D hH lambda (other, !input) (other, input) = 0 := by
  have h := nativeHeightReversal_finite_count_eq_zero ε D hH hρ
    (nativeHeightFourChord ε D hH (other, input)) lambda
  change nativeHeightFiniteCount D lambda _ _ = 0 at h
  rw [nativeHeightFourChord_reversal] at h
  exact h

include hρ hP in
/-- The actual factor-swap bijection transports every finite matrix entry
semilinearly, with its own endpoint unit. -/
theorem nativeHeightFiniteMatrix_swap (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (x y : Bool × Bool) :
    ∃ c : Kˣ,
      nativeHeightFiniteMatrix ε D hH lambda (!y.1, y.2) (!x.1, x.2) =
        (c : K) * σ (nativeHeightFiniteMatrix ε D hH lambda y x) := by
  have h := nativeHeightSwap_finite_count ε D hH hρ hP
    (input := nativeHeightFourChord ε D hH x)
    (output := nativeHeightFourChord ε D hH y) lambda σ hσ
  change ∃ c : Kˣ, nativeHeightFiniteCount D lambda _ _ =
    (c : K) * σ (nativeHeightFiniteCount D lambda _ _) at h
  obtain ⟨ox, ix⟩ := x
  obtain ⟨oy, iy⟩ := y
  rw [nativeHeightFourChord_swap, nativeHeightFourChord_swap] at h
  exact h

/-- Equal-degree endpoints have no isolated native orbit, so their entire
finite matrix entry is zero. -/
theorem nativeHeightFiniteMatrix_zero_of_same_degree
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hParity : ∀ (input output : HamiltonianChord D
        (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm output) + 1)
    (lambda : Fin 3 → Kˣ) (x y : Bool × Bool)
    (hSame : (if x.1 = x.2 then (0 : ZMod 2) else 1) =
      if y.1 = y.2 then 0 else 1) :
    nativeHeightFiniteMatrix ε D hH lambda y x = 0 := by
  let : IsEmpty (IsolatedStrip
      (nativeHeightFourChord ε D hH x) (nativeHeightFourChord ε D hH y)) :=
    nativeHeightIsolated_isEmpty_of_same_degree
      (trineHeightChordDegree ε hε hπ hH)
      (nativeHeightFourChord ε D hH x) (nativeHeightFourChord ε D hH y)
      (hParity _ _) (by simpa only [nativeHeightFourChord_degree] using hSame)
  simp [nativeHeightFiniteMatrix, nativeHeightFiniteCount]

include hρ in
/-- Actual parity and actual reversal leave only the circle-swap entry in
each column. No support shape is supplied as a hypothesis. -/
theorem nativeHeightFiniteMatrix_support [CharP K 2]
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hParity : ∀ (input output : HamiltonianChord D
        (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm output) + 1)
    (lambda : Fin 3 → Kˣ) (y x : Bool × Bool) (hne : y ≠ (!x.1, x.2)) :
    nativeHeightFiniteMatrix ε D hH lambda y x = 0 := by
  rcases x with ⟨ox, ix⟩
  rcases y with ⟨oy, iy⟩
  cases ox <;> cases ix <;> cases oy <;> cases iy
  all_goals first
    | exact (hne rfl).elim
    | exact nativeHeightFiniteMatrix_reversal_zero ε D hH hρ lambda _ _
    | apply nativeHeightFiniteMatrix_zero_of_same_degree ε D hH hε hπ hParity lambda;
        norm_num

private theorem matrix_zero_of_single_reverse_entry
    {ι : Type} [Fintype ι] [DecidableEq ι] (swap : ι → ι)
    (σ : K ≃+* K) (M : Matrix ι ι K)
    (hSupport : ∀ y x, y ≠ swap x → M y x = 0)
    (hSquare : M * M = 0)
    (hScalar : ∀ x, ∃ c : Kˣ, M x (swap x) = (c : K) * σ (M (swap x) x)) :
    M = 0 := by
  have hColumn (x : ι) : M (swap x) x = 0 := by
    have hProd : M x (swap x) * M (swap x) x = 0 := by
      calc
        _ = ∑ z : ι, M x z * M z x := by
          symm
          apply Finset.sum_eq_single (swap x)
          · intro z _hz hne
            rw [hSupport z x hne, mul_zero]
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        _ = (M * M) x x := rfl
        _ = 0 := by rw [hSquare]; rfl
    obtain ⟨c, hc⟩ := hScalar x
    exact (SemilinearVertexCancellation.pair_eq_zero_of_semilinear_swap
      σ (M (swap x) x) (M x (swap x)) 1 c (by simpa only [mul_comm] using hProd)
      (by simpa using hc)).1
  ext y x
  by_cases hy : y = swap x
  · subst y
    exact hColumn x
  · exact hSupport y x hy

include hρ hP in
/-- The physical four-chord count vanishes once the same datum has opposite
endpoint parity and its finite geometric differential squares to zero. -/
theorem nativeHeightFiniteMatrix_eq_zero [CharP K 2]
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hParity : ∀ (input output : HamiltonianChord D
        (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm output) + 1)
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (hSquare : nativeHeightFiniteMatrix ε D hH lambda *
      nativeHeightFiniteMatrix ε D hH lambda = 0) :
    nativeHeightFiniteMatrix ε D hH lambda = 0 := by
  apply matrix_zero_of_single_reverse_entry (fun x : Bool × Bool ↦ (!x.1, x.2)) σ _
    (nativeHeightFiniteMatrix_support ε D hH hρ hε hπ hParity lambda) hSquare
  intro x
  obtain ⟨c, hc⟩ := nativeHeightFiniteMatrix_swap ε D hH hρ hP lambda σ hσ x (!x.1, x.2)
  exact ⟨c, by simpa only [Bool.not_not] using hc⟩

include hρ hP in
/-- Every complete finite native coefficient fibre of the same datum has
zero count. The conclusion is on the original chords and original weights. -/
theorem nativeHeightFinite_count_eq_zero [CharP K 2]
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hParity : ∀ (input output : HamiltonianChord D
        (nativeLabels false) (nativeLabels true)), IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ hH (nativeLabelChordEquiv.symm output) + 1)
    (lambda : Fin 3 → Kˣ) (σ : K ≃+* K)
    (hσ : ∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i))
    (hSquare : nativeHeightFiniteMatrix ε D hH lambda *
      nativeHeightFiniteMatrix ε D hH lambda = 0)
    (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  have hZero := nativeHeightFiniteMatrix_eq_zero ε D hH hρ hP hε hπ hParity lambda σ hσ hSquare
  obtain ⟨x, rfl⟩ := (nativeHeightFourChordEquiv ε D hH hε hπ).surjective input
  obtain ⟨y, rfl⟩ := (nativeHeightFourChordEquiv ε D hH hε hπ).surjective output
  exact congrArg (fun M : Matrix (Bool × Bool) (Bool × Bool) K ↦ M y x) hZero

end JainFirst.Pairwise.NativeTorusWeights
