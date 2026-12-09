module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! One separable Banach parameter for countably many smooth compactly
supported Hamiltonian seed coefficients, with exact singleton directions. -/

open Filter Function Metric Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology

public noncomputable section

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

/-- The common summable real seed parameters. -/
abbrev HamiltonianSeedParameters := lp (fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞)

local notation "P" => HamiltonianSeedParameters

private theorem seedParameterFact : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
attribute [local instance] seedParameterFact

/-- Every finite coordinate direction lies in the span of the countable singletons,
and their finite sums converge in the actual parameter norm. -/
theorem hamiltonianSeedParameters_secondCountable : SecondCountableTopology P := by
  let e (j : ℕ) : P := lp.single 1 j 1
  let W : Submodule ℝ P := Submodule.span ℝ (range e)
  have hW : IsSeparable (W : Set P) := (countable_range e).isSeparable.span
  have hDense : closure (W : Set P) = univ := by
    apply eq_univ_of_forall
    intro x
    apply isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num) x)
    exact Eventually.of_forall fun s ↦ subset_closure (W.sum_mem fun j hj ↦ by
      have he : e j ∈ W := Submodule.subset_span (mem_range_self j)
      have hE : lp.single (1 : ℝ≥0∞) j (x j) = (x j) • e j := by
        change lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) j (x j) =
          (x j) • lp.single (E := fun _ : ℕ ↦ ℝ) (1 : ℝ≥0∞) j (1 : ℝ)
        simpa only [smul_eq_mul,mul_one] using
          (lp.single_smul (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) 1 j (x j) (1 : ℝ))
      rw [hE]
      exact W.smul_mem _ he)
  have hS : IsSeparable (univ : Set P) := hDense ▸ hW.closure
  let : SeparableSpace P := isSeparable_univ_iff.1 hS
  infer_instance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def seedEvaluation (j : ℕ) : P →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 j

private theorem seedEvaluation_apply (j : ℕ) (a : P) : seedEvaluation j a = a j := by
  unfold seedEvaluation lp.evalCLM lp.evalₗ
  rfl

private theorem seedEvaluation_norm_le (j : ℕ) : ‖seedEvaluation j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro a
  rw [seedEvaluation_apply,one_mul]
  exact lp.norm_apply_le_norm (by norm_num) _ _

private def seedRank (c : P →L[ℝ] ℝ) : F →L[ℝ] P →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ c.smulRight x
      map_add' := fun a b ↦ by
        ext p
        change c p • (a+b) = c p • a + c p • b
        exact smul_add _ _ _
      map_smul' := fun a b ↦ by
        ext p
        change c p • (a • b) = a • (c p • b)
        exact smul_comm _ _ _ }
    ‖c‖ fun x ↦ (ContinuousLinearMap.norm_smulRight_apply c x).le

private theorem seedRank_apply (c : P →L[ℝ] ℝ) (x : F) (a : P) : seedRank c x a = c a • x := by
  change c.smulRight x a = c a • x
  exact ContinuousLinearMap.smulRight_apply

private theorem seedRank_norm_le (c : P →L[ℝ] ℝ) : ‖seedRank (F := F) c‖ ≤ ‖c‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖c.smulRight x‖ ≤ ‖c‖ * ‖x‖
  exact (ContinuousLinearMap.norm_smulRight_apply c x).le

/-- One sequence of positive scales makes every row summable, with geometric
decay throughout the tail of that row. -/
theorem exists_seedWeights_for_bounds (B : ℕ → ℕ → ℝ) (hB : ∀ r j, 0 ≤ B r j) :
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j) ∧ ∀ r j, r ≤ j → w j * B r j ≤ (1/2 : ℝ)^j := by
  let den (j : ℕ) := 1 + ∑ r ∈ Finset.range (j+1), B r j
  have hDen (j : ℕ) : 0 < den j := by
    have h := Finset.sum_nonneg (s := Finset.range (j+1)) (fun r _ ↦ hB r j)
    unfold den
    linarith
  let w (j : ℕ) := (1/2 : ℝ)^j / den j
  have hw (j : ℕ) : 0 < w j := div_pos (pow_pos (by norm_num) _) (hDen j)
  refine ⟨w,hw,fun r j hr ↦ ?_⟩
  have hBDen : B r j ≤ den j := by
    have h := Finset.single_le_sum (f := fun i ↦ B i j) (fun i _ ↦ hB i j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    unfold den
    linarith
  calc
    w j * B r j ≤ w j * den j := mul_le_mul_of_nonneg_left hBDen (hw j).le
    _ = (1/2 : ℝ)^j := div_mul_cancel₀ _ (hDen j).ne'

set_option maxHeartbeats 2600000 in
variable [CompleteSpace F] in
/-- Every countable smooth seed family admits positive diagonal scaling and a smooth
linear action of the same summable Banach parameters. At each point the actual series
converges, so prescribed zero regions are preserved exactly. -/
theorem exists_countableHamiltonianSeedFamily
    (f : ℕ → E → F) (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hc : ∀ j, HasCompactSupport (f j)) :
    ∃ (w : ℕ → ℝ) (A : E → P →L[ℝ] F),
      (∀ j, 0 < w j) ∧ ContDiff ℝ ∞ A ∧
      ContDiff ℝ ∞ (fun p : P × E ↦ A p.2 p.1) ∧
      (∀ x a, A x a = ∑' j, (w j * a j) • f j x) ∧
      ∀ j x, A x (lp.single (1 : ℝ≥0∞) j 1) = w j • f j x := by
  classical
  choose B hB using fun (r j : ℕ) ↦
    ((hf j).continuous_iteratedFDeriv (m := r) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((hc j).iteratedFDeriv r)
  have hB0 (r j : ℕ) : 0 ≤ B r j := (norm_nonneg _).trans (hB r j 0)
  obtain ⟨w,hw,hWeight⟩ := exists_seedWeights_for_bounds B hB0
  let C (j : ℕ) : F →L[ℝ] P →L[ℝ] F := seedRank (w j • seedEvaluation j)
  have hC (j : ℕ) : ‖C j‖ ≤ w j := by
    apply (seedRank_norm_le (w j • seedEvaluation j)).trans
    apply ContinuousLinearMap.opNorm_le_bound _ (hw j).le
    intro a
    rw [smul_apply,seedEvaluation_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (hw j)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) a j) (hw j).le
  let G (j : ℕ) : E → P →L[ℝ] F := (C j) ∘ f j
  let A (x : E) : P →L[ℝ] F := ∑' j, G j x
  have hG (j : ℕ) : ContDiff ℝ ∞ (G j) := (C j).contDiff.comp (hf j)
  have hGrad (r j : ℕ) (x : E) : ‖iteratedFDeriv ℝ r (G j) x‖ ≤ w j * B r j := by
    rw [show G j = (C j) ∘ f j from rfl,
      (C j).iteratedFDeriv_comp_left (hf j).contDiffAt (i := r) (by simp)]
    exact ((C j).norm_compContinuousMultilinearMap_le (iteratedFDeriv ℝ r (f j) x)).trans
      (mul_le_mul (hC j) (hB r j x) (norm_nonneg _) (hw j).le)
  have hGeom : Summable (fun j : ℕ ↦ (1/2 : ℝ)^j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let D (r : ℕ) := 1 + ∑ j ∈ Finset.range r, (w j * B r j) / (1/2 : ℝ)^j
  have hD₀ (r j : ℕ) : 0 ≤ (w j * B r j) / (1/2 : ℝ)^j :=
    div_nonneg (mul_nonneg (hw j).le (hB0 r j)) (by positivity)
  have hD (r : ℕ) : 1 ≤ D r := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hD₀ r j)
  have hUniform (r j : ℕ) (x : E) : ‖iteratedFDeriv ℝ r (G j) x‖ ≤ D r * (1/2 : ℝ)^j := by
    by_cases h : r ≤ j
    · exact ((hGrad r j x).trans (hWeight r j h)).trans (le_mul_of_one_le_left (by positivity) (hD r))
    · have hJ : j ∈ Finset.range r := Finset.mem_range.mpr (lt_of_not_ge h)
      have hPart : (w j * B r j) / (1/2 : ℝ)^j ≤ D r := by
        exact (Finset.single_le_sum (fun k _ ↦ hD₀ r k) hJ).trans (le_add_of_nonneg_left zero_le_one)
      exact (hGrad r j x).trans ((div_le_iff₀ (by positivity)).1 hPart)
  have hA : ContDiff ℝ ∞ A := by
    apply contDiff_infty.2
    intro k
    exact TauCeti.contDiff_tsum_of_norm_iteratedFDeriv_le_geometric (fun j ↦ (hG j).of_le (by simp))
      (by norm_num) (by norm_num) (fun r _ j x ↦ hUniform r j x)
  have hSum (x : E) : Summable (fun j ↦ G j x) := hGeom.of_norm_bounded fun j ↦ by
    simpa only [norm_iteratedFDeriv_zero] using (hGrad 0 j x).trans (hWeight 0 j (Nat.zero_le _))
  have hEval (x : E) (a : P) : A x a = ∑' j, (w j * a j) • f j x := by
    rw [show A x = (∑' j, G j x) from rfl,tsum_apply (hSum x)]
    apply tsum_congr
    intro j
    simp only [G,comp_apply,C,seedRank_apply,smul_apply,seedEvaluation_apply,smul_eq_mul]
  refine ⟨w,A,hw,hA,(hA.comp contDiff_snd).clm_apply contDiff_fst,hEval,?_⟩
  intro j x
  rw [hEval,tsum_eq_single j]
  · simp only [lp.coeFn_single,Pi.single_eq_same,mul_one]
  · intro k hk
    simp only [lp.coeFn_single,Pi.single_eq_of_ne hk,mul_zero,zero_smul]

end JainFirst.Floer.V5.Native

