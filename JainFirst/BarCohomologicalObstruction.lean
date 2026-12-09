module

public import JainFirst.ParityHomologyContraction
public import JainFirst.TwistedComplexPathSums
import all JainFirst.TwistedComplexPathSums
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.CurvedAInfinity
import all JainFirst.HochschildBarStasheff

/-!
# Finite-matrix curvature obstructions

The first variation of Maurer--Cartan implies that a curvature entry is closed once
all entries on shorter intervals vanish. Changing the current upper diagonal changes
its curvature only by the unary differential. The Hom contraction therefore supplies
a primitive exactly when the corresponding projection to cohomology vanishes.

These statements hold for every finite matrix size. They distinguish closed curvature
from exact curvature; the latter is the additional requirement in a recursive correction.
-/

public noncomputable section

open scoped BigOperators
open Finset

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.AInfinityCategory.TwoSidedBar

open OneSidedTwistedComplex IncreasingPath

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (A : O)
  {l : ℕ}

private def directPath (i j : Fin l) (hij : i < j) : IncreasingPath i j :=
  ⟨{i, j}, by
    intro k hk
    have hk' : k = i ∨ k = j := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
    rcases hk' with rfl | rfl
    · exact mem_Icc.mpr ⟨le_rfl, hij.le⟩
    · exact mem_Icc.mpr ⟨hij.le, le_rfl⟩, by simp, by simp, hij⟩

private theorem directPath_arity (i j : Fin l) (hij : i < j) :
    (directPath i j hij).arity = 1 := by
  simp [arity, directPath, hij.ne]

private theorem path_eq_direct_of_arity {i j : Fin l} (P : IncreasingPath i j)
    (hP : P.arity = 1) : P = directPath i j P.property.2.2.2 := by
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro k hk
    change k ∈ ({i, j} : Finset (Fin l)) at hk
    have hk' : k = i ∨ k = j := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
    rcases hk' with rfl | rfl
    · exact P.property.2.1
    · exact P.property.2.2.1
  · change P.val.card ≤ ({i, j} : Finset (Fin l)).card
    rw [Finset.card_pair P.property.2.2.2.ne]
    have := P.card_eq
    omega

private theorem edge_shorter_of_not_direct {i j : Fin l} (P : IncreasingPath i j)
    (hP : P ≠ directPath i j P.property.2.2.2) (e : Fin P.arity) :
    (P.right e).val - (P.left e).val < j.val - i.val := by
  have hleft := mem_Icc.mp (P.property.1 (P.left_mem e))
  have hright := mem_Icc.mp (P.property.1 (P.right_mem e))
  have hlt := P.left_lt_right e
  have hne : ¬ (P.left e = i ∧ P.right e = j) := by
    rintro ⟨hi, hj⟩
    have he0 : e.castSucc = 0 := P.vertex.injective (hi.trans P.vertex_zero.symm)
    have helast : e.succ = Fin.last P.arity :=
      P.vertex.injective (hj.trans P.vertex_last.symm)
    have heval := congrArg Fin.val he0
    have hlast := congrArg Fin.val helast
    apply hP
    apply path_eq_direct_of_arity
    change e.val = 0 at heval
    change e.val + 1 = P.arity at hlast
    omega
  have hneval : ¬ ((P.left e).val = i.val ∧ (P.right e).val = j.val) := by
    rintro ⟨hi, hj⟩
    exact hne ⟨Fin.ext hi, Fin.ext hj⟩
  change i.val ≤ (P.left e).val ∧ (P.left e).val ≤ j.val at hleft
  change i.val ≤ (P.right e).val ∧ (P.right e).val ≤ j.val at hright
  change (P.left e).val < (P.right e).val at hlt
  omega

private theorem directPath_operation (i j : Fin l) (hij : i < j)
    (r : Fin l → Fin l → Q.hom A A) :
    C.m (directPath i j hij).arity (fun _ ↦ A)
        (fun e ↦ r ((directPath i j hij).left e) ((directPath i j hij).right e)) =
      C.m.differential A A (r i j) := by
  generalize hP : directPath i j hij = P
  have hlen : P.arity = 1 := by rw [← hP]; exact directPath_arity i j hij
  have hzero := P.vertex_zero
  have hlast := P.vertex_last
  unfold left right
  revert hzero hlast
  generalize P.vertex = v
  intro hzero hlast
  revert v
  rw [hlen]
  intro v hzero hlast
  trans C.m 1 (fun _ ↦ A) (fun _ ↦ r i j)
  · congr 1
    funext e
    fin_cases e
    change r (v 0) (v (Fin.last 1)) = r i j
    rw [hzero, hlast]
  · exact JainFirst.HochschildBar.endOperations_one C.m A (r i j)

/-- The curvature of a triangular matrix is the finite sum on increasing paths. -/
theorem maurerCartan_eq_sum_increasing (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (i j : Fin l) :
    maurerCartan C (fun _ : Fin l ↦ A) r i j =
      ∑ P : IncreasingPath i j, C.m P.arity (fun _ ↦ A)
        (fun e ↦ r (P.left e) (P.right e)) := by
  have h := congrArg (Q.π A A)
    (pathSum_maurerCartan C (fun _ : Fin l ↦ A) r hr i j)
  simpa only [pathSum, evaluate, operationOnPath, includeMatrix,
    ParityLinearQuiver.Operations.extend_apply, Function.comp_def,
    Q.π_ι, map_sum, left, right] using h.symm

/-- Curvature is strictly triangular whenever the original matrix is. -/
theorem maurerCartan_triangular (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (i j : Fin l) (hji : j ≤ i) :
    maurerCartan C (fun _ : Fin l ↦ A) r i j = 0 := by
  rw [maurerCartan_eq_sum_increasing C A r hr]
  apply Finset.sum_eq_zero
  intro P _
  exact (hji.not_gt P.property.2.2.2).elim

/-- If two triangular matrices agree on shorter intervals, so do their curvatures. -/
theorem maurerCartan_eq_of_shorter (r t : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (ht : ∀ i j, j ≤ i → t i j = 0)
    (n : ℕ) (heq : ∀ i j, j.val < i.val + n → r i j = t i j)
    (i j : Fin l) (hij : j.val < i.val + n) :
    maurerCartan C (fun _ : Fin l ↦ A) r i j =
      maurerCartan C (fun _ : Fin l ↦ A) t i j := by
  rw [maurerCartan_eq_sum_increasing C A r hr,
    maurerCartan_eq_sum_increasing C A t ht]
  apply Finset.sum_congr rfl
  intro P _
  congr 1
  funext e
  have hleft := mem_Icc.mp (P.property.1 (P.left_mem e))
  have hright := mem_Icc.mp (P.property.1 (P.right_mem e))
  apply heq
  change i.val ≤ (P.left e).val ∧ (P.left e).val ≤ j.val at hleft
  change i.val ≤ (P.right e).val ∧ (P.right e).val ≤ j.val at hright
  omega

/-- At the next upper diagonal, changing the entries adds only their unary differentials
if every shorter entry is fixed. All higher path terms use shorter intervals. -/
theorem maurerCartan_sub_of_eq_shorter (r t : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (ht : ∀ i j, j ≤ i → t i j = 0)
    {n : ℕ} (hn : 0 < n) (heq : ∀ i j, j.val < i.val + n → r i j = t i j)
    (i j : Fin l) (hij : j.val = i.val + n) :
    maurerCartan C (fun _ : Fin l ↦ A) t i j -
        maurerCartan C (fun _ : Fin l ↦ A) r i j =
      C.m.differential A A (t i j - r i j) := by
  have hlt : i < j := by change i.val < j.val; omega
  rw [maurerCartan_eq_sum_increasing C A r hr,
    maurerCartan_eq_sum_increasing C A t ht, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (directPath i j hlt)]
  · rw [directPath_operation, directPath_operation, map_sub]
  · intro P _ hP
    have he (e : Fin P.arity) : t (P.left e) (P.right e) =
        r (P.left e) (P.right e) := by
      apply (heq _ _ ?_).symm
      have hs := edge_shorter_of_not_direct P hP e
      have hpos := P.left_lt_right e
      change (P.left e).val < (P.right e).val at hpos
      omega
    simp_rw [he]
    exact sub_self _
  · simp

private theorem directPath_variation (r : Fin l → Fin l → Q.hom A A)
    (i j : Fin l) (hij : i < j) :
    (∑ e : Fin (directPath i j hij).arity,
      ((C.m.extend ((fun _ : Fin l ↦ A) ∘ (directPath i j hij).vertex)).toLinearMap
        (fun a ↦ Q.ι A A (r ((directPath i j hij).left a)
          ((directPath i j hij).right a))) e)
        (Q.ι A A (maurerCartan C (fun _ : Fin l ↦ A) r
          ((directPath i j hij).left e) ((directPath i j hij).right e)))) =
      Q.ι A A (C.m.differential A A
        (maurerCartan C (fun _ : Fin l ↦ A) r i j)) := by
  generalize hP : directPath i j hij = P
  have hlen : P.arity = 1 := by rw [← hP]; exact directPath_arity i j hij
  have hzero := P.vertex_zero
  have hlast := P.vertex_last
  unfold left right
  revert hzero hlast
  generalize P.vertex = v
  intro hzero hlast
  revert v
  rw [hlen]
  intro v hzero hlast
  rw [Fin.sum_univ_one, MultilinearMap.toLinearMap_apply]
  have hx : Function.update
      (fun a : Fin 1 ↦ Q.ι A A (r (v a.castSucc) (v a.succ))) 0
      (Q.ι A A (maurerCartan C (fun _ : Fin l ↦ A) r
        (v (0 : Fin 1).castSucc) (v (0 : Fin 1).succ))) =
      ![Q.ι A A (maurerCartan C (fun _ : Fin l ↦ A) r i j)] := by
    funext e
    fin_cases e
    change Q.ι A A (maurerCartan C (fun _ : Fin l ↦ A) r
      (v 0) (v (Fin.last 1))) = Q.ι A A
        (maurerCartan C (fun _ : Fin l ↦ A) r i j)
    rw [hzero, hlast]
  rw [hx]
  have hv : ((fun _ : Fin l ↦ A) ∘ v : Fin 2 → O) = ![A, A] := by
    funext e
    fin_cases e <;> rfl
  rw [hv]
  exact C.m.extend_one A A _

/-- The next curvature entry is closed when every shorter curvature entry vanishes.
This is the finite Bianchi identity, with no unit assumption. -/
theorem maurerCartan_closed_of_shorter (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) {n : ℕ} (hn : 0 < n)
    (hsmall : ∀ i j, j.val < i.val + n →
      maurerCartan C (fun _ : Fin l ↦ A) r i j = 0)
    (i j : Fin l) (hij : j.val = i.val + n) :
    C.m.differential A A (maurerCartan C (fun _ : Fin l ↦ A) r i j) = 0 := by
  have hlt : i < j := by change i.val < j.val; omega
  have h := maurerCartan_firstVariation_eq_zero C (fun _ : Fin l ↦ A) r hr i j
  rw [Finset.sum_eq_single (directPath i j hlt)] at h
  · rw [directPath_variation C A r i j hlt] at h
    exact (Q.inclusion_injective A A) (h.trans (map_zero _).symm)
  · intro P _ hP
    apply Finset.sum_eq_zero
    intro e _
    have hs := edge_shorter_of_not_direct P hP e
    have hpos := P.left_lt_right e
    change (P.left e).val < (P.right e).val at hpos
    rw [hsmall (P.left e) (P.right e) (by omega), map_zero, map_zero]
  · simp

/-- For a closed cochain, the BF7 Hom contraction supplies a primitive exactly when
its projection to cohomology vanishes. -/
theorem homotopy_differential_eq_iff (x : Q.hom A A)
    (hx : C.m.differential A A x = 0) :
    C.m.differential A A ((C.homCohomologyContraction A A).homotopy x) = x ↔
      (C.homCohomologyContraction A A).proj x = 0 := by
  let c := C.homCohomologyContraction A A
  have h := LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hx, map_zero, add_zero,
    LinearMap.sub_apply, LinearMap.id_apply] at h
  constructor
  · intro he
    have hi : c.incl (c.proj x) = 0 := by
      change C.m.differential A A (c.homotopy x) = x - c.incl (c.proj x) at h
      rw [he] at h
      exact (sub_eq_self.mp h.symm)
    have hp := congrArg c.proj hi
    simpa using hp
  · intro hp
    change c.proj x = 0 at hp
    simpa only [hp, map_zero, sub_zero] using h

/-- Correct one upper diagonal using the contracting homotopy of the original Hom complex.
No exactness is built into this definition. -/
def correctCurvatureDiagonal (r : Fin l → Fin l → Q.hom A A) (n : ℕ)
    (i j : Fin l) : Q.hom A A :=
  if j.val = i.val + n then r i j +
    (C.homCohomologyContraction A A).homotopy
      (maurerCartan C (fun _ : Fin l ↦ A) r i j) else r i j

/-- A positive-diagonal correction preserves strict triangularity. -/
theorem correctCurvatureDiagonal_triangular (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) {n : ℕ} (hn : 0 < n)
    (i j : Fin l) (hji : j ≤ i) : correctCurvatureDiagonal C A r n i j = 0 := by
  rw [correctCurvatureDiagonal, ite_eq_right (by change j.val ≤ i.val at hji; omega), hr i j hji]

/-- A diagonal correction leaves every shorter interval unchanged. -/
theorem correctCurvatureDiagonal_eq_shorter (r : Fin l → Fin l → Q.hom A A)
    (n : ℕ) (i j : Fin l) (hij : j.val < i.val + n) :
    correctCurvatureDiagonal C A r n i j = r i j := by
  rw [correctCurvatureDiagonal, ite_eq_right (by omega)]

/-- Once shorter equations hold, the next correction solves the current equation exactly
when the displayed curvature has zero projection to cohomology. -/
theorem correctCurvatureDiagonal_equation_iff (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) {n : ℕ} (hn : 0 < n)
    (hsmall : ∀ i j, j.val < i.val + n →
      maurerCartan C (fun _ : Fin l ↦ A) r i j = 0)
    (i j : Fin l) (hij : j.val = i.val + n) :
    maurerCartan C (fun _ : Fin l ↦ A) (correctCurvatureDiagonal C A r n) i j = 0 ↔
      (C.homCohomologyContraction A A).proj
        (maurerCartan C (fun _ : Fin l ↦ A) r i j) = 0 := by
  have hclosed := maurerCartan_closed_of_shorter C A r hr hn hsmall i j hij
  have hd := maurerCartan_sub_of_eq_shorter C A r (correctCurvatureDiagonal C A r n)
    hr (correctCurvatureDiagonal_triangular C A r hr hn) hn
    (fun a b hab ↦ (correctCurvatureDiagonal_eq_shorter C A r n a b hab).symm) i j hij
  have he : correctCurvatureDiagonal C A r n i j - r i j =
      (C.homCohomologyContraction A A).homotopy
        (maurerCartan C (fun _ : Fin l ↦ A) r i j) := by
    rw [correctCurvatureDiagonal, ite_eq_left hij]
    abel
  rw [he] at hd
  rw [← homotopy_differential_eq_iff C A _ hclosed]
  constructor
  · intro ht
    rw [ht, zero_sub] at hd
    rw [← hd]
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← two_smul K, CharTwo.two_eq_zero, zero_smul]
  · intro hp
    rw [hp] at hd
    have hh := sub_eq_iff_eq_add.mp hd
    rw [hh, ← two_smul K, CharTwo.two_eq_zero, zero_smul]

/-- Curvature of a homogeneous twisting matrix has shifted even degree. -/
theorem maurerCartan_mem_grade (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (s : Fin l → ZMod 2)
    (hgrade : ∀ i j, r i j ∈ (Q.grading A A).piece (1 + s j - s i))
    (i j : Fin l) :
    maurerCartan C (fun _ : Fin l ↦ A) r i j ∈
      (Q.grading A A).piece (s j - s i) := by
  rw [maurerCartan_eq_sum_increasing C A r hr]
  apply Submodule.sum_mem
  intro P _
  have h := C.respectsGrading P.arity (fun _ ↦ A)
    (fun e ↦ 1 + s (P.right e) - s (P.left e))
    (fun e ↦ r (P.left e) (P.right e)) (fun e ↦ hgrade _ _)
  have hs := sum_twisting_degrees (s ∘ P.vertex)
  change (∑ e : Fin P.arity, (1 + s (P.right e) - s (P.left e))) +
    (1 - P.arity : ZMod 2) = 1 + s (P.vertex (Fin.last P.arity)) - s (P.vertex 0) at hs
  rw [P.vertex_zero, P.vertex_last] at hs
  have hp : (∑ e : Fin P.arity, (1 + s (P.right e) - s (P.left e))) +
      (2 - P.arity : ZMod 2) = s j - s i := by
    calc
      _ = ((∑ e : Fin P.arity, (1 + s (P.right e) - s (P.left e))) +
          (1 - P.arity : ZMod 2)) + 1 := by ring
      _ = (1 + s j - s i) + 1 := by rw [hs]
      _ = ((1 : ZMod 2) + 1) + (s j - s i) := by abel
      _ = _ := by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_add]
  rwa [hp] at h

/-- The odd Hom homotopy gives a correction of the required twisting degree. -/
theorem correctCurvatureDiagonal_mem_grade (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (s : Fin l → ZMod 2)
    (hgrade : ∀ i j, r i j ∈ (Q.grading A A).piece (1 + s j - s i))
    (n : ℕ) (i j : Fin l) :
    correctCurvatureDiagonal C A r n i j ∈ (Q.grading A A).piece (1 + s j - s i) := by
  unfold correctCurvatureDiagonal
  split_ifs
  · apply Submodule.add_mem _ (hgrade i j)
    have h := (C.homCohomologyContraction_homotopy_isHomogeneous A A).map_mem
      (maurerCartan_mem_grade C A r hr s hgrade i j)
    convert h using 2; abel
  · exact hgrade i j

/-- Successively correct upper diagonals, retaining the actual curvature at each stage. -/
def recursiveCurvatureCorrection (r : Fin l → Fin l → Q.hom A A) :
    ℕ → Fin l → Fin l → Q.hom A A
  | 0 => r
  | n + 1 => correctCurvatureDiagonal C A (recursiveCurvatureCorrection r n) (n + 1)

/-- Every stage of the finite correction remains strictly triangular. -/
theorem recursiveCurvatureCorrection_triangular (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (n : ℕ) :
    ∀ i j, j ≤ i → recursiveCurvatureCorrection C A r n i j = 0 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact correctCurvatureDiagonal_triangular C A _ ih (Nat.succ_pos n)

/-- Every stage of the finite correction preserves the twisting degrees. -/
theorem recursiveCurvatureCorrection_mem_grade (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (s : Fin l → ZMod 2)
    (hgrade : ∀ i j, r i j ∈ (Q.grading A A).piece (1 + s j - s i)) (n : ℕ) :
    ∀ i j, recursiveCurvatureCorrection C A r n i j ∈
      (Q.grading A A).piece (1 + s j - s i) := by
  induction n with
  | zero => exact hgrade
  | succ n ih =>
    exact correctCurvatureDiagonal_mem_grade C A _
      (recursiveCurvatureCorrection_triangular C A r hr n) s ih (n + 1)

/-- If all the explicitly displayed cohomology obstructions vanish, the correction
satisfies every Maurer--Cartan equation. Their vanishing is an explicit hypothesis. -/
theorem recursiveCurvatureCorrection_maurerCartan (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0)
    (hproj : ∀ (n : ℕ) (i j : Fin l), j.val = i.val + (n + 1) →
      (C.homCohomologyContraction A A).proj
        (maurerCartan C (fun _ : Fin l ↦ A)
          (recursiveCurvatureCorrection C A r n) i j) = 0) (i j : Fin l) :
    maurerCartan C (fun _ : Fin l ↦ A) (recursiveCurvatureCorrection C A r l) i j = 0 := by
  have hstage (n : ℕ) : ∀ i j : Fin l, j.val < i.val + (n + 1) →
      maurerCartan C (fun _ : Fin l ↦ A) (recursiveCurvatureCorrection C A r n) i j = 0 := by
    induction n with
    | zero =>
      intro i j hij
      exact maurerCartan_triangular C A r hr i j (by change j.val ≤ i.val; omega)
    | succ n ih =>
      intro i j hij
      have ht := recursiveCurvatureCorrection_triangular C A r hr n
      by_cases hs : j.val < i.val + (n + 1)
      · rw [recursiveCurvatureCorrection, maurerCartan_eq_of_shorter C A
          (correctCurvatureDiagonal C A (recursiveCurvatureCorrection C A r n) (n + 1))
          (recursiveCurvatureCorrection C A r n)
          (correctCurvatureDiagonal_triangular C A _ ht (Nat.succ_pos n)) ht (n + 1)
          (correctCurvatureDiagonal_eq_shorter C A _ (n + 1)) i j hs]
        exact ih i j hs
      · have he : j.val = i.val + (n + 1) := by omega
        exact (correctCurvatureDiagonal_equation_iff C A _ ht (Nat.succ_pos n) ih i j he).mpr
          (hproj n i j he)
  exact hstage l i j (by have := j.isLt; omega)

/-- An actual arbitrary-size twisted complex from a homogeneous triangular matrix
and the precise vanishing of all recursive curvature obstructions. -/
def correctedTwistedComplex (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (s : Fin l → ZMod 2)
    (hgrade : ∀ i j, r i j ∈ (Q.grading A A).piece (1 + s j - s i))
    (hproj : ∀ (n : ℕ) (i j : Fin l), j.val = i.val + (n + 1) →
      (C.homCohomologyContraction A A).proj
        (maurerCartan C (fun _ : Fin l ↦ A)
          (recursiveCurvatureCorrection C A r n) i j) = 0) : C.OneSidedTwistedComplex where
  length := l
  label _ := A
  shift := s
  δ := recursiveCurvatureCorrection C A r l
  triangular := recursiveCurvatureCorrection_triangular C A r hr l
  degree := recursiveCurvatureCorrection_mem_grade C A r hr s hgrade l
  equation := recursiveCurvatureCorrection_maurerCartan C A r hr hproj

end JainFirst.AInfinityCategory.TwoSidedBar
