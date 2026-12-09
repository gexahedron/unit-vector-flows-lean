module

public import JainFirst.ParityUnitActionHomotopy
public import JainFirst.BarSuffixClosureMaurerCartan
import all JainFirst.BarSuffixClosureMaurerCartan
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.CurvedAInfinity

/-!
# The first cohomological-unit correction of a suffix matrix

For three ordered summands the Maurer--Cartan equation has only unary and binary
terms. The old suffix identity has ordinary scalar actions on its deletion entries.
Replacing the scalar coefficients by a cohomological unit introduces two unit-action
defects. The odd homotopies from BF7 give an explicit correction of the long entry
and cancel both defects. No higher-unit vanishing is assumed.
-/

public noncomputable section

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (A : O)

/-- The strictly triangular three-summand matrix with its three prescribed entries. -/
def threeStepMatrix (a b c : Q.hom A A) : Fin 3 → Fin 3 → Q.hom A A :=
  ![![0, a, c], ![0, 0, b], ![0, 0, 0]]

omit [CharP K 2] in
/-- Each entry of the three-summand matrix points strictly forward. -/
theorem threeStepMatrix_triangular (a b c : Q.hom A A) (i j : Fin 3) (hji : j ≤ i) :
    threeStepMatrix A a b c i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [threeStepMatrix]

/-- For three ordered summands, all Maurer--Cartan terms of arity at least three vanish. -/
theorem maurerCartan_three_of_triangular (r : Fin 3 → Fin 3 → Q.hom A A)
    (hr : ∀ i j, j ≤ i → r i j = 0) (i j : Fin 3) :
    OneSidedTwistedComplex.maurerCartan C (fun _ : Fin 3 ↦ A) r i j =
      C.m.differential A A (r i j) + ∑ k, C.m.comp A A A (r i k) (r k j) := by
  rw [maurerCartan_three C A 1]
  have hz : (∑ k : Fin 1, matrixTaylorTerm C A r (k.val + 2) i j) = 0 := by
    rw [Fin.sum_univ_one]
    unfold matrixTaylorTerm
    apply Finset.sum_eq_zero
    intro mid _
    exact OneSidedTwistedComplex.operation_eq_zero_of_long_path C
      (Fin.cons i (Fin.snoc mid j)) r hr (by decide)
  rw [hz, add_zero]

/-- Closed short entries and the binary equation on the long entry give the full
Maurer--Cartan equation for three ordered summands. -/
theorem threeStepMatrix_maurerCartan (a b c : Q.hom A A)
    (ha : C.m.differential A A a = 0) (hb : C.m.differential A A b = 0)
    (hc : C.m.differential A A c + C.m.comp A A A a b = 0) (i j : Fin 3) :
    OneSidedTwistedComplex.maurerCartan C (fun _ : Fin 3 ↦ A)
      (threeStepMatrix A a b c) i j = 0 := by
  rw [maurerCartan_three_of_triangular C A _ (threeStepMatrix_triangular A a b c)]
  fin_cases i <;> fin_cases j <;>
    simp [threeStepMatrix, Fin.sum_univ_three, ha, hb, hc]

variable (U : C.CohomologicalUnits)

/-- The long-entry correction forced by the two binary unit-action defects. -/
def threeStepCorrection (α β : K) (x y : Q.hom A A) : Q.hom A A :=
  α • leftUnitHomotopy C U A A y + β • rightUnitHomotopy C U A A x

/-- On closed short entries the correction differentiates to the two unit-action defects. -/
theorem differential_threeStepCorrection (α β : K) (x y : Q.hom A A)
    (hx : C.m.differential A A x = 0) (hy : C.m.differential A A y = 0) :
    C.m.differential A A (threeStepCorrection C A U α β x y) =
      α • (y - C.m.comp A A A (U.cycle A) y) +
        β • (x - C.m.comp A A A x (U.cycle A)) := by
  have hL := leftUnitHomotopy_equation C U A A y
  have hR := rightUnitHomotopy_equation C U A A x
  rw [hy, map_zero, add_zero] at hL
  rw [hx, map_zero, add_zero] at hR
  simp only [threeStepCorrection, map_add, map_smul, hL, hR]

/-- The corrected long entry satisfies the binary Maurer--Cartan equation.
The scalar square and the displayed old suffix equation are the only matrix hypotheses. -/
theorem correctedThreeStep_binary (α β γ : K) (x y z : Q.hom A A)
    (hαβ : α * β = 0)
    (hx : C.m.differential A A x = 0) (hy : C.m.differential A A y = 0)
    (hz : C.m.differential A A z + α • y + β • x + C.m.comp A A A x y = 0) :
    C.m.differential A A
        (γ • (U.cycle A).val + z + threeStepCorrection C A U α β x y) +
      C.m.comp A A A (α • (U.cycle A).val + x) (β • (U.cycle A).val + y) = 0 := by
  have hβα : β * α = 0 := (mul_comm β α).trans hαβ
  rw [map_add, map_add, map_smul, LinearMap.mem_ker.mp (U.cycle A).property,
    smul_zero, zero_add, differential_threeStepCorrection C A U α β x y hx hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_add, smul_smul, hβα, zero_smul, zero_add, smul_sub]
  convert hz using 1; abel

/-- The first corrected suffix matrix satisfies every Maurer--Cartan entry.
Unlike the raw strict-unit matrix, it includes the two explicit homotopy corrections. -/
theorem correctedThreeStep_maurerCartan (α β γ : K) (x y z : Q.hom A A)
    (hαβ : α * β = 0)
    (hx : C.m.differential A A x = 0) (hy : C.m.differential A A y = 0)
    (hz : C.m.differential A A z + α • y + β • x + C.m.comp A A A x y = 0)
    (i j : Fin 3) :
    OneSidedTwistedComplex.maurerCartan C (fun _ : Fin 3 ↦ A)
      (threeStepMatrix A (α • (U.cycle A).val + x) (β • (U.cycle A).val + y)
        (γ • (U.cycle A).val + z + threeStepCorrection C A U α β x y)) i j = 0 := by
  apply threeStepMatrix_maurerCartan C A
  · simp only [map_add, map_smul, LinearMap.mem_ker.mp (U.cycle A).property,
      hx, smul_zero, add_zero]
  · simp only [map_add, map_smul, LinearMap.mem_ker.mp (U.cycle A).property,
      hy, smul_zero, add_zero]
  · exact correctedThreeStep_binary C A U α β γ x y z hαβ hx hy hz

private theorem scalarUnit_mem (s t : ZMod 2) (a : K)
    (ha : a = 0 ∨ t = s + 1) :
    a • (U.cycle A).val ∈ (Q.grading A A).piece (1 + t - s) := by
  rcases ha with rfl | ha
  · simp only [zero_smul, Submodule.zero_mem]
  · have hp : (1 : ZMod 2) + t - s = 0 := by
      calc
        _ = (1 : ZMod 2) + 1 := by rw [ha]; abel
        _ = 0 := by decide
    rw [hp]
    exact Submodule.smul_mem _ _ (U.even A)

/-- The first long-entry correction has exactly the required shifted odd degree. -/
theorem threeStepCorrection_mem_grade (s : Fin 3 → ZMod 2) (α β : K)
    (x y : Q.hom A A) (hα : α = 0 ∨ s 1 = s 0 + 1)
    (hβ : β = 0 ∨ s 2 = s 1 + 1)
    (hx : x ∈ (Q.grading A A).piece (1 + s 1 - s 0))
    (hy : y ∈ (Q.grading A A).piece (1 + s 2 - s 1)) :
    threeStepCorrection C A U α β x y ∈ (Q.grading A A).piece (1 + s 2 - s 0) := by
  apply Submodule.add_mem
  · rcases hα with rfl | hα
    · simp only [zero_smul, Submodule.zero_mem]
    · have h := (leftUnitHomotopy_isHomogeneous C U A A).map_mem hy
      have hp : (1 + s 2 - s 1 : ZMod 2) + 1 = 1 + s 2 - s 0 := by rw [hα]; abel
      rw [hp] at h
      exact Submodule.smul_mem _ _ h
  · rcases hβ with rfl | hβ
    · simp only [zero_smul, Submodule.zero_mem]
    · have h := (rightUnitHomotopy_isHomogeneous C U A A).map_mem hx
      have hp : (1 + s 1 - s 0 : ZMod 2) + 1 = 1 + s 2 - s 0 := by rw [hβ]; abel
      rw [hp] at h
      exact Submodule.smul_mem _ _ h

/-- An actual finite twisted complex from the corrected three-summand suffix data.
Every triangularity, grading and Maurer--Cartan field is proved. -/
def correctedThreeStep (s : Fin 3 → ZMod 2) (α β γ : K) (x y z : Q.hom A A)
    (hα : α = 0 ∨ s 1 = s 0 + 1) (hβ : β = 0 ∨ s 2 = s 1 + 1)
    (hγ : γ = 0 ∨ s 2 = s 0 + 1)
    (hαβ : α * β = 0)
    (hx : x ∈ (Q.grading A A).piece (1 + s 1 - s 0))
    (hy : y ∈ (Q.grading A A).piece (1 + s 2 - s 1))
    (hz : z ∈ (Q.grading A A).piece (1 + s 2 - s 0))
    (dx : C.m.differential A A x = 0) (dy : C.m.differential A A y = 0)
    (dz : C.m.differential A A z + α • y + β • x + C.m.comp A A A x y = 0) :
    C.OneSidedTwistedComplex where
  length := 3
  label _ := A
  shift := s
  δ := threeStepMatrix A (α • (U.cycle A).val + x) (β • (U.cycle A).val + y)
    (γ • (U.cycle A).val + z + threeStepCorrection C A U α β x y)
  triangular := threeStepMatrix_triangular A _ _ _
  degree i j := by
    have ha := Submodule.add_mem _ (scalarUnit_mem C A U (s 0) (s 1) α hα) hx
    have hb := Submodule.add_mem _ (scalarUnit_mem C A U (s 1) (s 2) β hβ) hy
    have hc := Submodule.add_mem _
      (Submodule.add_mem _ (scalarUnit_mem C A U (s 0) (s 2) γ hγ) hz)
      (threeStepCorrection_mem_grade C A U s α β x y hα hβ hx hy)
    fin_cases i <;> fin_cases j <;> dsimp only [threeStepMatrix]
    all_goals first | exact ha | exact hb | exact hc | exact Submodule.zero_mem _
  equation := correctedThreeStep_maurerCartan C A U α β γ x y z hαβ dx dy dz

/-- Correct the raw suffix matrix on a three-element ordered basis. -/
def threeStepSuffixMatrix (X Y : O) {N : ℕ}
    (b : Module.Basis (Fin 3) K (suffixes (Q := Q) X A Y N)) :
    Fin 3 → Fin 3 → Q.hom A A :=
  threeStepMatrix A
    (suffixTwisting X A Y C b (U.cycle A) 0 1)
    (suffixTwisting X A Y C b (U.cycle A) 1 2)
    (suffixTwisting X A Y C b (U.cycle A) 0 2 +
      threeStepCorrection C A U (suffixScalar C X A Y b 0 1)
        (suffixScalar C X A Y b 1 2)
        (suffixDeletion X A Y b 0 1) (suffixDeletion X A Y b 1 2))

/-- The corrected three-element suffix matrix satisfies Maurer--Cartan from the actual
suffix coalgebra identities. Neither a Maurer--Cartan premise nor strict units are needed. -/
theorem threeStepSuffixMatrix_maurerCartan (X Y : O) {N : ℕ}
    (b : Module.Basis (Fin 3) K (suffixes (Q := Q) X A Y N))
    (hd : ∀ i j, j ≤ i → suffixScalar C X A Y b i j = 0)
    (hr : ∀ i j, j ≤ i → suffixDeletion X A Y b i j = 0) (i j : Fin 3) :
    OneSidedTwistedComplex.maurerCartan C (fun _ : Fin 3 ↦ A)
      (threeStepSuffixMatrix C A U X Y b) i j = 0 := by
  have hcurv (i j : Fin 3) :=
    (maurerCartan_three_of_triangular C A (suffixDeletion X A Y b) hr i j).symm.trans
      ((maurerCartan_suffixDeletion C X A Y b hr i j).trans
        (suffixDeletion_differential C X A Y b i j).symm)
  have hx := hcurv 0 1
  have hy := hcurv 1 2
  have hz := hcurv 0 2
  have hαβ := suffixScalar_square C X A Y b 0 2
  simp [Fin.sum_univ_three, hd, hr] at hx hy hz hαβ
  have hlong : C.m.differential A A (suffixDeletion X A Y b 0 2) +
      suffixScalar C X A Y b 0 1 • suffixDeletion X A Y b 1 2 +
      suffixScalar C X A Y b 1 2 • suffixDeletion X A Y b 0 1 +
      C.m.comp A A A (suffixDeletion X A Y b 0 1) (suffixDeletion X A Y b 1 2) = 0 := by
    calc
      _ = (C.m.differential A A (suffixDeletion X A Y b 0 2) +
          C.m.comp A A A (suffixDeletion X A Y b 0 1) (suffixDeletion X A Y b 1 2)) +
        (suffixScalar C X A Y b 0 1 • suffixDeletion X A Y b 1 2 +
          suffixScalar C X A Y b 1 2 • suffixDeletion X A Y b 0 1) := by abel
      _ = 0 := by
        rw [hz, ← two_smul K, CharTwo.two_eq_zero, zero_smul]
  exact correctedThreeStep_maurerCartan C A U
    (suffixScalar C X A Y b 0 1) (suffixScalar C X A Y b 1 2)
    (suffixScalar C X A Y b 0 2) (suffixDeletion X A Y b 0 1)
    (suffixDeletion X A Y b 1 2) (suffixDeletion X A Y b 0 2) (mul_eq_zero.mpr hαβ) hx hy hlong i j

end JainFirst.AInfinityCategory.TwoSidedBar
