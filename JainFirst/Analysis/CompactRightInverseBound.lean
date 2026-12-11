module

public import JainFirst.StripGluingInverse
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A common right-inverse norm on a fixed compact parameter set

Continuity makes each fixed right inverse an approximate right inverse
near its own parameter. A finite subcover and the existing half-defect
Neumann correction give one positive bound. No continuous selection of
right inverses or reciprocal of their norms is used.
-/

public noncomputable section

open Function Set
open scoped BigOperators

namespace JainFirst.Analysis

variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous family with a bounded linear right inverse at each point
of a compact set admits right inverses bounded by one constant on that
entire set. The constant is chosen before the parameter. -/
theorem exists_uniform_rightInverse_on_compact
    (K : Set X) (hK : IsCompact K)
    (D : X → E →L[ℝ] F) (hD : Continuous D)
    (hRight : ∀ x ∈ K, ∃ Q : F →L[ℝ] E,
      (D x).comp Q = ContinuousLinearMap.id ℝ F) :
    ∃ M > (0 : ℝ), ∀ x ∈ K, ∃ Q : F →L[ℝ] E,
      (D x).comp Q = ContinuousLinearMap.id ℝ F ∧ ‖Q‖ ≤ M := by
  classical
  choose Q hQ using (fun x : K ↦ hRight x.1 x.2)
  let U (x : K) : Set X :=
    {y | ‖(D y).comp (Q x) - ContinuousLinearMap.id ℝ F‖ < (1 / 2 : ℝ)}
  have hU (x : K) : IsOpen (U x) := by
    exact isOpen_lt
      (((hD.clm_comp (continuous_const (y := Q x))).sub
        (continuous_const (y := ContinuousLinearMap.id ℝ F))).norm)
      continuous_const
  have hdiag (x : K) : x.1 ∈ U x := by
    change ‖(D x.1).comp (Q x) - ContinuousLinearMap.id ℝ F‖ < (1 / 2 : ℝ)
    rw [hQ x, sub_self, norm_zero]
    norm_num
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hdiag ⟨x, hx⟩⟩)
  have hsum : 0 ≤ ∑ i ∈ t, 2 * ‖Q i‖ :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (by norm_num) (norm_nonneg (Q i)))
  refine ⟨1 + ∑ i ∈ t, 2 * ‖Q i‖, by linarith, ?_⟩
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
  have hsmall : ‖(D x).comp (Q i) - ContinuousLinearMap.id ℝ F‖ ≤ (1 / 2 : ℝ) :=
    (show ‖(D x).comp (Q i) - ContinuousLinearMap.id ℝ F‖ < (1 / 2 : ℝ) from hxi).le
  obtain ⟨R, hR, hnorm⟩ :=
    JainFirst.StripGluing.exists_rightInverse_of_approx_half (D x) (Q i) hsmall
  refine ⟨R, hR, hnorm.trans ?_⟩
  have hterm : 2 * ‖Q i‖ ≤ ∑ j ∈ t, 2 * ‖Q j‖ :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (by norm_num) (norm_nonneg (Q j))) hi
  linarith

end JainFirst.Analysis
