module

public import TauCeti.Analysis.Fredholm.ClosedRange
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Fredholm index additivity for finite coordinatewise operators. -/

public noncomputable section

open Function Set

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {ι : Type} [Fintype ι]
variable {E F : ι → Type}
variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

private def piMapKernelEquiv (d : (i : ι) → E i →L[ℝ] F i) :
    (ContinuousLinearMap.piMap d).ker ≃ₗ[ℝ] ((i : ι) → (d i).ker) where
  toFun x i := ⟨x.val i, congrFun (show ContinuousLinearMap.piMap d x.val = 0 from x.property) i⟩
  invFun x := ⟨fun i ↦ x i, funext fun i ↦ (x i).property⟩
  left_inv _x := Subtype.ext rfl
  right_inv _x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
private theorem range_piMap (d : (i : ι) → E i →L[ℝ] F i) :
    (ContinuousLinearMap.piMap d).range = Submodule.pi univ (fun i ↦ (d i).range) := by
  classical
  ext y
  rw [Submodule.mem_pi]
  constructor
  · rintro ⟨x, rfl⟩ i _
    exact ⟨x i, rfl⟩
  · intro hy
    have h (i : ι) : ∃ x : E i, d i x = y i := hy i (mem_univ _)
    choose x hx using h
    exact ⟨x, funext hx⟩

/-- A finite product of Fredholm operators is Fredholm, and its integer
index is the sum of the actual factor indices. -/
theorem fredholm_index_piMap [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    (d : (i : ι) → E i →L[ℝ] F i) (hd : ∀ i, (d i).IsFredholm) :
    (ContinuousLinearMap.piMap d).IsFredholm ∧
      (ContinuousLinearMap.piMap d).index = ∑ i, (d i).index := by
  classical
  let D := ContinuousLinearMap.piMap d
  let : ∀ i, FiniteDimensional ℝ (d i).ker := fun i ↦ (hd i).finite_ker
  let : ∀ i, FiniteDimensional ℝ (F i ⧸ (d i).range) := fun i ↦ (hd i).finite_coker
  let eK : D.ker ≃ₗ[ℝ] ((i : ι) → (d i).ker) := piMapKernelEquiv d
  let eC := Submodule.quotientPi (fun i ↦ (d i).range)
  have hC : FiniteDimensional ℝ ((∀ i, F i) ⧸ D.range) := by
    change FiniteDimensional ℝ ((∀ i, F i) ⧸ (ContinuousLinearMap.piMap d).range)
    rw [range_piMap]
    exact eC.symm.finiteDimensional
  refine ⟨.of_finite_ker_coker D eK.symm.finiteDimensional hC, ?_⟩
  have hK' : Module.finrank ℝ D.ker = ∑ i, Module.finrank ℝ (d i).ker :=
    eK.finrank_eq.trans (Module.finrank_pi_fintype ℝ)
  have hC' : Module.finrank ℝ ((∀ i, F i) ⧸ D.range) = ∑ i, Module.finrank ℝ (F i ⧸ (d i).range) := by
    change Module.finrank ℝ ((∀ i, F i) ⧸ (ContinuousLinearMap.piMap d).range) = _
    rw [range_piMap]
    exact eC.finrank_eq.trans (Module.finrank_pi_fintype ℝ)
  change D.index = _
  rw [ContinuousLinearMap.index_eq_finrank_sub, hK', hC']
  simp only [ContinuousLinearMap.index_eq_finrank_sub, Nat.cast_sum, Finset.sum_sub_distrib]

end JainFirst.Native.StripAnalysis

