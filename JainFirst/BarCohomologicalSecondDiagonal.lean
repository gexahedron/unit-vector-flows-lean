module

public import JainFirst.BarCohomologicalObstruction
public import JainFirst.BarCohomologicalThreeStep
import all JainFirst.BarCohomologicalObstruction
import all JainFirst.BarCohomologicalThreeStep
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.BarSuffixClosureMaurerCartan
import all JainFirst.TwistedComplexPathSums
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.CurvedAInfinity

/-!
# The second upper diagonal at arbitrary finite size

The first binary unit correction applies simultaneously to every two-edge interval
of an ordered suffix matrix. Restriction to a convex three-vertex interval identifies
its curvature with the checked three-summand equation. Thus every Maurer--Cartan
entry through the second upper diagonal vanishes, at every finite matrix size.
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
  {l m : ℕ}

/-- Restricting a triangular matrix to a convex ordered set of vertices preserves
all curvature entries between those vertices. -/
theorem maurerCartan_on_convex_embedding (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (e : Fin m ↪o Fin l)
    (hconvex : ∀ a b x, x ∈ Icc (e a) (e b) → ∃ y, e y = x) (a b : Fin m) :
    maurerCartan C (fun _ : Fin l ↦ A) r (e a) (e b) =
      maurerCartan C (fun _ : Fin m ↦ A) (fun i j ↦ r (e i) (e j)) a b := by
  rw [maurerCartan_eq_sum_increasing C A r hr,
    maurerCartan_eq_sum_increasing C A _ (fun i j hij ↦ hr _ _ (e.monotone hij))]
  change pathSum (fun {n} _ ↦ C.m n (fun _ ↦ A)) r (e a) (e b) =
    pathSum (fun {n} _ ↦ C.m n (fun _ ↦ A)) (fun i j ↦ r (e i) (e j)) a b
  exact pathSum_on_embedding _ r e a b (hconvex a b)

private def offsetEmbedding (a n : ℕ) (h : a + n ≤ l) : Fin n ↪o Fin l where
  toFun k := ⟨a + k.val, by have := k.isLt; omega⟩
  inj' := by intro i j hij; apply Fin.ext; have := congrArg Fin.val hij; dsimp at this; omega
  map_rel_iff' := by intro i j; change a + i.val ≤ a + j.val ↔ i.val ≤ j.val; omega

private theorem offsetEmbedding_convex (a n : ℕ) (h : a + n ≤ l)
    (i j : Fin n) (x : Fin l) (hx : x ∈ Icc (offsetEmbedding a n h i)
      (offsetEmbedding a n h j)) : ∃ y, offsetEmbedding a n h y = x := by
  have hx' := mem_Icc.mp hx
  change a + i.val ≤ x.val ∧ x.val ≤ a + j.val at hx'
  refine ⟨⟨x.val - a, by have := j.isLt; omega⟩, Fin.ext ?_⟩
  change a + (x.val - a) = x.val
  omega

/-- A curvature entry on the first upper diagonal is just the unary differential. -/
theorem maurerCartan_adjacent (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (i j : Fin l)
    (hij : j.val = i.val + 1) :
    maurerCartan C (fun _ : Fin l ↦ A) r i j = C.m.differential A A (r i j) := by
  let e := offsetEmbedding i.val 2 (by have := j.isLt; omega : i.val + 2 ≤ l)
  have hi : e 0 = i := Fin.ext (by simp [e, offsetEmbedding])
  have hj : e 1 = j := Fin.ext (by simpa [e, offsetEmbedding] using hij.symm)
  rw [← hi, ← hj, maurerCartan_on_convex_embedding C A r hr e
    (offsetEmbedding_convex _ _ _) 0 1]
  rw [maurerCartan_three C A 0]
  simp only [Fin.sum_univ_zero, add_zero]
  change C.m.differential A A (r (e 0) (e 1)) +
    (∑ k : Fin 2, C.m.comp A A A (r (e 0) (e k)) (r (e k) (e 1))) = _
  simp only [Fin.sum_univ_two, hr _ _ le_rfl, map_zero,
    LinearMap.zero_apply, add_zero]

/-- A curvature entry on the second upper diagonal has only its unary and two-edge terms. -/
theorem maurerCartan_two_steps (r : Fin l → Fin l → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (i k j : Fin l)
    (hik : k.val = i.val + 1) (hij : j.val = i.val + 2) :
    maurerCartan C (fun _ : Fin l ↦ A) r i j =
      C.m.differential A A (r i j) + C.m.comp A A A (r i k) (r k j) := by
  let e := offsetEmbedding i.val 3 (by have := j.isLt; omega : i.val + 3 ≤ l)
  have hi : e 0 = i := Fin.ext (by simp [e, offsetEmbedding])
  have hk : e 1 = k := Fin.ext (by simpa [e, offsetEmbedding] using hik.symm)
  have hj : e 2 = j := Fin.ext (by simpa [e, offsetEmbedding] using hij.symm)
  rw [← hi, ← hk, ← hj, maurerCartan_on_convex_embedding C A r hr e
    (offsetEmbedding_convex _ _ _) 0 2,
    maurerCartan_three_of_triangular C A _ (fun a b hab ↦ hr _ _ (e.monotone hab))]
  simp only [Fin.sum_univ_three]
  simp only [hr _ _ le_rfl, map_zero, LinearMap.zero_apply, zero_add, add_zero]

private theorem sum_eq_middle {M : Type*} [AddCommMonoid M]
    (f : Fin l → M) (i k j : Fin l) (hik : k.val = i.val + 1)
    (hij : j.val = i.val + 2) (hf : ∀ t, t ≤ i ∨ j ≤ t → f t = 0) :
    ∑ t, f t = f k := by
  apply Finset.sum_eq_single k
  · intro t _ htk
    apply hf
    have htval : t.val ≠ k.val := by intro h; exact htk (Fin.ext h)
    change t.val ≤ i.val ∨ j.val ≤ t.val
    omega
  · simp

private theorem sum_eq_zero_adjacent {M : Type*} [AddCommMonoid M]
    (f : Fin l → M) (i j : Fin l) (hij : j.val = i.val + 1)
    (hf : ∀ t, t ≤ i ∨ j ≤ t → f t = 0) : ∑ t, f t = 0 := by
  apply Finset.sum_eq_zero
  intro t _
  apply hf
  change t.val ≤ i.val ∨ j.val ≤ t.val
  omega

variable (U : C.CohomologicalUnits) (X Y : O)
  {N : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

/-- The binary unit correction along all two-edge paths of a suffix matrix. -/
def suffixBinaryCorrection (i j : Fin l) : Q.hom A A :=
  ∑ k, threeStepCorrection C A U (suffixScalar C X A Y b i k)
    (suffixScalar C X A Y b k j) (suffixDeletion X A Y b i k) (suffixDeletion X A Y b k j)

/-- Apply the binary correction only on the second upper diagonal. -/
def secondDiagonalSuffixMatrix (i j : Fin l) : Q.hom A A :=
  if j.val = i.val + 2 then suffixTwisting X A Y C b (U.cycle A) i j +
    suffixBinaryCorrection C A U X Y b i j else suffixTwisting X A Y C b (U.cycle A) i j

variable (hd : ∀ i j, j ≤ i → suffixScalar C X A Y b i j = 0)
  (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0)

include hd hr

private theorem rawSuffix_triangular (i j : Fin l) (hji : j ≤ i) :
    suffixTwisting X A Y C b (U.cycle A) i j = 0 := by
  rw [suffixTwisting_eq, hd i j hji, hr i j hji, zero_smul, zero_add]

/-- The second-diagonal suffix correction is strictly triangular. -/
theorem secondDiagonalSuffixMatrix_triangular (i j : Fin l) (hji : j ≤ i) :
    secondDiagonalSuffixMatrix C A U X Y b i j = 0 := by
  rw [secondDiagonalSuffixMatrix, ite_eq_right (by change j.val ≤ i.val at hji; omega)]
  exact rawSuffix_triangular C A U X Y b hd hr i j hji

private theorem suffixDeletion_adjacent_closed (i j : Fin l) (hij : j.val = i.val + 1) :
    C.m.differential A A (suffixDeletion X A Y b i j) = 0 := by
  have h := (maurerCartan_adjacent C A (suffixDeletion X A Y b) hr i j hij).symm.trans
    ((maurerCartan_suffixDeletion C X A Y b hr i j).trans
      (suffixDeletion_differential C X A Y b i j).symm)
  rw [sum_eq_zero_adjacent _ i j hij, sum_eq_zero_adjacent _ i j hij, add_zero] at h
  · exact h
  · intro t ht
    rcases ht with ht | ht <;> simp only [hd _ _ ht, hr _ _ ht, smul_zero, zero_smul]
  · intro t ht
    rcases ht with ht | ht <;> simp only [hd _ _ ht, hr _ _ ht, smul_zero, zero_smul]

private theorem suffixBinaryCorrection_two_steps (i k j : Fin l)
    (hik : k.val = i.val + 1) (hij : j.val = i.val + 2) :
    suffixBinaryCorrection C A U X Y b i j =
      threeStepCorrection C A U (suffixScalar C X A Y b i k)
        (suffixScalar C X A Y b k j) (suffixDeletion X A Y b i k)
        (suffixDeletion X A Y b k j) := by
  apply sum_eq_middle _ i k j hik hij
  intro t ht
  rcases ht with ht | ht <;>
    simp [threeStepCorrection, hd _ _ ht, hr _ _ ht]

/-- In every finite size, the explicit L/R correction solves all suffix equations
through the second upper diagonal. No higher obstruction is assumed to vanish. -/
theorem secondDiagonalSuffixMatrix_maurerCartan (i j : Fin l)
    (hij : j.val ≤ i.val + 2) :
    maurerCartan C (fun _ : Fin l ↦ A) (secondDiagonalSuffixMatrix C A U X Y b) i j = 0 := by
  have hc := secondDiagonalSuffixMatrix_triangular C A U X Y b hd hr
  by_cases hji : j ≤ i
  · exact maurerCartan_triangular C A _ hc i j hji
  by_cases hstep : j.val = i.val + 1
  · rw [maurerCartan_adjacent C A _ hc i j hstep,
      secondDiagonalSuffixMatrix, ite_eq_right (by omega), suffixTwisting_eq,
      map_add, map_smul, LinearMap.mem_ker.mp (U.cycle A).property,
      suffixDeletion_adjacent_closed C A X Y b hd hr i j hstep, smul_zero, add_zero]
  have hgap : j.val = i.val + 2 := by change ¬ j.val ≤ i.val at hji; omega
  let k : Fin l := ⟨i.val + 1, by have := j.isLt; omega⟩
  have hik : k.val = i.val + 1 := rfl
  have hkj : j.val = k.val + 1 := by omega
  have hscalar := suffixScalar_square C X A Y b i j
  rw [sum_eq_middle _ i k j hik hgap] at hscalar
  swap
  · intro t ht
    rcases ht with ht | ht <;> simp only [hd _ _ ht, mul_zero, zero_mul]
  have hcurv := (maurerCartan_two_steps C A (suffixDeletion X A Y b) hr i k j hik hgap).symm.trans
    ((maurerCartan_suffixDeletion C X A Y b hr i j).trans
      (suffixDeletion_differential C X A Y b i j).symm)
  rw [sum_eq_middle _ i k j hik hgap, sum_eq_middle _ i k j hik hgap] at hcurv
  rotate_left
  · intro t ht
    rcases ht with ht | ht <;> simp only [hd _ _ ht, hr _ _ ht, smul_zero, zero_smul]
  · intro t ht
    rcases ht with ht | ht <;> simp only [hd _ _ ht, hr _ _ ht, smul_zero, zero_smul]
  have hz : C.m.differential A A (suffixDeletion X A Y b i j) +
      suffixScalar C X A Y b i k • suffixDeletion X A Y b k j +
      suffixScalar C X A Y b k j • suffixDeletion X A Y b i k +
      C.m.comp A A A (suffixDeletion X A Y b i k) (suffixDeletion X A Y b k j) = 0 := by
    calc
      _ = (C.m.differential A A (suffixDeletion X A Y b i j) +
          C.m.comp A A A (suffixDeletion X A Y b i k) (suffixDeletion X A Y b k j)) +
        (suffixScalar C X A Y b i k • suffixDeletion X A Y b k j +
          suffixScalar C X A Y b k j • suffixDeletion X A Y b i k) := by abel
      _ = 0 := by rw [hcurv, ← two_smul K, CharTwo.two_eq_zero, zero_smul]
  rw [maurerCartan_two_steps C A _ hc i k j hik hgap]
  rw [secondDiagonalSuffixMatrix, ite_eq_left hgap,
    suffixBinaryCorrection_two_steps C A U X Y b hd hr i k j hik hgap]
  rw [secondDiagonalSuffixMatrix, ite_eq_right (by omega),
    secondDiagonalSuffixMatrix, ite_eq_right (by omega)]
  simp only [suffixTwisting_eq]
  exact correctedThreeStep_binary C A U _ _ _ _ _ _ hscalar
    (suffixDeletion_adjacent_closed C A X Y b hd hr i k hik)
    (suffixDeletion_adjacent_closed C A X Y b hd hr k j hkj) hz

/-- The first still unresolved upper diagonal has closed curvature in every finite size.
Closedness does not assert that its cohomology class vanishes. -/
theorem secondDiagonalSuffixMatrix_next_closed (i j : Fin l)
    (hij : j.val = i.val + 3) :
    C.m.differential A A (maurerCartan C (fun _ : Fin l ↦ A)
      (secondDiagonalSuffixMatrix C A U X Y b) i j) = 0 := by
  apply maurerCartan_closed_of_shorter C A _
    (secondDiagonalSuffixMatrix_triangular C A U X Y b hd hr) (by decide : 0 < 3)
    (fun a c hac ↦ secondDiagonalSuffixMatrix_maurerCartan C A U X Y b hd hr a c
      (by omega)) i j hij

/-- On the next upper diagonal, the explicit Hom-homotopy update works exactly when
this suffix curvature has zero cohomology projection. No such vanishing is assumed here. -/
theorem secondDiagonalSuffixMatrix_next_equation_iff (i j : Fin l)
    (hij : j.val = i.val + 3) :
    maurerCartan C (fun _ : Fin l ↦ A)
        (correctCurvatureDiagonal C A (secondDiagonalSuffixMatrix C A U X Y b) 3) i j = 0 ↔
      (C.homCohomologyContraction A A).proj
        (maurerCartan C (fun _ : Fin l ↦ A)
          (secondDiagonalSuffixMatrix C A U X Y b) i j) = 0 := by
  exact correctCurvatureDiagonal_equation_iff C A _
    (secondDiagonalSuffixMatrix_triangular C A U X Y b hd hr) (by decide : 0 < 3)
    (fun a c hac ↦ secondDiagonalSuffixMatrix_maurerCartan C A U X Y b hd hr a c
      (by omega)) i j hij

omit hd hr in
private theorem suffixScalar_shift (s : Fin l → ZMod 2)
    (hb : ∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i)) (i j : Fin l) :
    suffixScalar C X A Y b i j = 0 ∨ s j = s i + 1 := by
  by_cases h : -s i + 1 = -s j
  · right
    calc
      s j = -(-s j) := (neg_neg _).symm
      _ = -(-s i + 1) := by rw [h]
      _ = s i + (-1 : ZMod 2) := by abel
      _ = s i + 1 := by rw [show (-1 : ZMod 2) = 1 by decide]
  · left
    exact coord_eq_zero_of_degree_ne (suffixGrading X A Y N) b (fun i ↦ -s i) hb
      ((suffixDifferential_isHomogeneous X A Y C N).map_mem (hb i)) j h

omit hd hr [CharP K 2] in
private theorem suffixDeletion_mem_grade (s : Fin l → ZMod 2)
    (hb : ∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i)) (i j : Fin l) :
    suffixDeletion X A Y b i j ∈ (Q.grading A A).piece (1 + s j - s i) := by
  have h := rightCoordinate_mem_piece (suffixGrading X A Y N) b (fun i ↦ -s i) hb
    (Q.grading A A) ((stripSuffix_isHomogeneous X A Y N).map_mem (hb i)) j
  change rightCoordinate b j (stripSuffix X A Y N (b i)) ∈ _
  convert h using 1; congr 1; abel

omit hd hr in
/-- Every two-edge binary correction has the required shifted twisting degree. -/
theorem suffixBinaryCorrection_mem_grade (s : Fin l → ZMod 2)
    (hb : ∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i)) (i j : Fin l) :
    suffixBinaryCorrection C A U X Y b i j ∈ (Q.grading A A).piece (1 + s j - s i) := by
  apply Submodule.sum_mem
  intro k _
  exact threeStepCorrection_mem_grade C A U ![s i, s k, s j] _ _ _ _
    (suffixScalar_shift C A X Y b s hb i k) (suffixScalar_shift C A X Y b s hb k j)
    (suffixDeletion_mem_grade A X Y b s hb i k)
    (suffixDeletion_mem_grade A X Y b s hb k j)

omit hd hr in
/-- The second-diagonal correction preserves all twisting degrees at arbitrary finite size. -/
theorem secondDiagonalSuffixMatrix_mem_grade (s : Fin l → ZMod 2)
    (hb : ∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i)) (i j : Fin l) :
    secondDiagonalSuffixMatrix C A U X Y b i j ∈
      (Q.grading A A).piece (1 + s j - s i) := by
  have h := suffixTwisting_degree X A Y C b s hb (U.cycle A) (U.even A) i j
  unfold secondDiagonalSuffixMatrix
  split_ifs
  · exact Submodule.add_mem _ h (suffixBinaryCorrection_mem_grade C A U X Y b s hb i j)
  · exact h

omit hd hr in
/-- Finite Hom modules supply actual ordered homogeneous suffix matrices of arbitrary size
with every curvature equation through the second upper diagonal proved. -/
theorem exists_ordered_secondDiagonalSuffixMatrix (N : ℕ)
    [Module.Finite K (Q.hom A A)] [Module.Finite K (Q.hom A Y)] :
    ∃ (l : ℕ) (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))
      (s : Fin l → ZMod 2),
      (∀ i, b i ∈ (suffixGrading X A Y N).piece (-s i)) ∧
      (∀ i j, j ≤ i → suffixScalar C X A Y b i j = 0) ∧
      (∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0) ∧
      (∀ i j, j ≤ i → secondDiagonalSuffixMatrix C A U X Y b i j = 0) ∧
      (∀ i j, secondDiagonalSuffixMatrix C A U X Y b i j ∈
        (Q.grading A A).piece (1 + s j - s i)) ∧
      ∀ i j, j.val ≤ i.val + 2 → maurerCartan C (fun _ : Fin l ↦ A)
        (secondDiagonalSuffixMatrix C A U X Y b) i j = 0 := by
  obtain ⟨l, b, s, weight, hb, hw, hpos, hmem, hd⟩ :=
    exists_ordered_suffix_basis X A Y C N
  have hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0 :=
    coaction_triangular_of_lowers_filtration b _ weight hw (fun i ↦ (hpos i).1) hmem
      (stripSuffix X A Y N)
      (coaction_lowers_refinement (suffixLengthFlag X A Y N)
        (suffixLengthFlag_antitone X A Y N) (suffixDifferential X A Y C N)
        (stripSuffix X A Y N) (stripSuffix_lowers_lengthFlag X A Y N))
  exact ⟨l, b, s, hb, hd, hr,
    secondDiagonalSuffixMatrix_triangular C A U X Y b hd hr,
    secondDiagonalSuffixMatrix_mem_grade C A U X Y b s hb,
    secondDiagonalSuffixMatrix_maurerCartan C A U X Y b hd hr⟩

end JainFirst.AInfinityCategory.TwoSidedBar
