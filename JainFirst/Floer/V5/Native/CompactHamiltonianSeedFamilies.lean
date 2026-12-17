module

public import JainFirst.Floer.V5.Native.CountableHamiltonianSeedParameters
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.SmoothEvaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.SecondCountable
public import TauCeti.Analysis.Calculus.ContDiff.OperatorFamily
import all JainFirst.Floer.V5.Native.CountableHamiltonianSeedParameters
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-! The same summable Banach parameter is smooth in operator norm over a
compact manifold. Each singleton activates exactly one tagged seed. -/

open Filter Function Set TauCeti TopologicalSpace
open scoped BigOperators ContDiff ENNReal Manifold Topology TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace H] [LocallyCompactSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

local notation "P" => HamiltonianSeedParameters
local notation "Field" k => C^k⟮I, M; 𝓘(ℝ,F), F⟯

private theorem compactSeedParameterFact : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
attribute [local instance] compactSeedParameterFact

set_option maxHeartbeats 4600000 in
/-- One common Banach parameter acts on every tagged group of actual smooth seeds.
The resulting evaluation operators vary smoothly in the operator norm. -/
theorem exists_compactHamiltonianSeedFamily (tag : ℕ → ℕ) (f : ℕ → Field ∞) :
    ∃ (w : ℕ → ℝ) (A : ℕ → M → P →L[ℝ] F),
      (∀ j, 0 < w j) ∧
      (∀ r, ContMDiff I 𝓘(ℝ,P →L[ℝ] F) ∞ (A r)) ∧
      (∀ r a x, A r x a = ∑' j, if tag j = r then (w j * a j) • f j x else 0) ∧
      ∀ r j x, A r x (lp.single (1 : ℝ≥0∞) j 1) = if tag j = r then w j • f j x else 0 := by
  classical
  obtain ⟨N,c,K,hK⟩ := exists_finite_compact_chart_cover (I := I) (M := M)
  have hCover (x : M) : ∃ i, ∃ hx : x ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) x,(extChartAt I (c i)).map_source hx⟩ :
        (extChartAt I (c i)).target) ∈ K i := by
    obtain ⟨i,hx,hxK⟩ := hK x
    exact ⟨i,hx,interior_subset hxK⟩
  let f₀ (k j : ℕ) : Field k := ⟨f j,(f j).contMDiff.of_le (by simp)⟩
  let B (k j : ℕ) : ℝ := ContMDiffMap.finiteAtlasSeminorm c K k le_rfl (f₀ k j)
  obtain ⟨w,hw,hTail⟩ := exists_seedWeights_for_bounds B (fun k j ↦ apply_nonneg _ _)
  let l (j : ℕ) : P →L[ℝ] ℝ := w j • seedEvaluation j
  have hl (j : ℕ) : ‖l j‖ ≤ w j := by
    apply ContinuousLinearMap.opNorm_le_bound _ (hw j).le
    intro a
    change ‖(w j • seedEvaluation j) a‖ ≤ _
    rw [smul_apply,seedEvaluation_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (hw j)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) a j) (hw j).le
  have hGeom : Summable (fun j : ℕ ↦ (1/2 : ℝ)^j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let Q (r : ℕ) (x : M) (j : ℕ) : P →L[ℝ] F :=
    if tag j = r then (l j).smulRight (f j x) else 0
  let A (r : ℕ) (x : M) : P →L[ℝ] F := ∑' j, Q r x j
  have hQ (r : ℕ) (x : M) : Summable (Q r x) := hGeom.of_norm_bounded fun j ↦ by
    by_cases hj : tag j = r
    · simp only [Q,ite_eq_left hj,ContinuousLinearMap.norm_smulRight_apply]
      have ht : ‖f j x‖ ≤ B 0 j := ContMDiffMap.norm_apply_le_finiteAtlasSeminorm
        hCover 0 le_rfl (f₀ 0 j) x
      exact (mul_le_mul (hl j) ht (norm_nonneg _) (hw j).le).trans (hTail 0 j (Nat.zero_le _))
    · simp only [Q,ite_eq_right hj,norm_zero]
      positivity
  have hRead (r : ℕ) (a : P) (x : M) :
      A r x a = ∑' j, if tag j = r then (w j * a j) • f j x else 0 := by
    rw [show A r x = (∑' j, Q r x j) from rfl,tsum_apply (hQ r x)]
    apply tsum_congr
    intro j
    by_cases hj : tag j = r
    · simp only [Q,ite_eq_left hj,ContinuousLinearMap.smulRight_apply,l,smul_apply,seedEvaluation_apply,smul_eq_mul]
    · simp only [Q,ite_eq_right hj,zero_apply]
  refine ⟨w,A,hw,?_,hRead,?_⟩
  · intro r
    apply contMDiff_infty.2
    intro k
    let m := k+1
    let : IsManifold I m M := IsManifold.of_le (n := ∞) (by simp)
    let := ContMDiffMap.finiteAtlasNormedAddCommGroup (F := F) m hK
    let := ContMDiffMap.finiteAtlasNormedSpace (F := F) m hK
    let := ContMDiffMap.completeSpace_finiteAtlas (F := F) m hK
    let G (j : ℕ) : P →L[ℝ] Field m :=
      if tag j = r then (l j).smulRight (f₀ m j) else 0
    have hG (j : ℕ) : ‖G j‖ ≤ w j * B m j := by
      by_cases hj : tag j = r
      · simp only [G,ite_eq_left hj,ContinuousLinearMap.norm_smulRight_apply]
        have ht : ‖f₀ m j‖ = B m j := ContMDiffMap.norm_finiteAtlas m hK _
        rw [ht]
        exact mul_le_mul_of_nonneg_right (hl j) (apply_nonneg _ _)
      · simp only [G,ite_eq_right hj,norm_zero]
        exact mul_nonneg (hw j).le (apply_nonneg _ _)
    have hGSum : Summable G := hGeom.of_norm_bounded_eventually_nat
      ((eventually_ge_atTop m).mono fun j hj ↦ (hG j).trans (hTail m j hj))
    let S : P →L[ℝ] Field m := ∑' j, G j
    intro x
    let φ := extChartAt I x
    let Φ : E → (Field m) →L[ℝ] F := fun b ↦ LinearMap.mkContinuous
      { toFun := fun g ↦ g (φ.symm b)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } 1 fun g ↦ by
          rw [one_mul,ContMDiffMap.norm_finiteAtlas m hK]
          exact ContMDiffMap.norm_apply_le_finiteAtlasSeminorm hCover m le_rfl g (φ.symm b)
    have hΦv (b : E) (g : Field m) : Φ b g = g (φ.symm b) := rfl
    have hΦ : ContDiffOn ℝ k Φ φ.target := by
      apply TauCeti.contDiffOn_of_forall_norm_iteratedFDeriv_le (isOpen_extChartAt_target x)
      · intro g
        simpa only [hΦv,m,Nat.cast_succ,Function.comp_def,φ] using (g.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn
      · intro j hj b hb
        simpa only [hΦv,ContMDiffMap.norm_finiteAtlas m hK] using
          ContMDiffMap.exists_norm_iteratedFDeriv_extChartAt_symm_le hK x hb m le_rfl hj
    let post : ((Field m) →L[ℝ] F) →L[ℝ] P →L[ℝ] F :=
      (ContinuousLinearMap.compL ℝ P (Field m) F).flip S
    have hPost : ContDiffOn ℝ k (fun b : E ↦ (Φ b).comp S) φ.target :=
      post.contDiff.comp_contDiffOn hΦ
    have hx := (hPost (φ x) (mem_extChartAt_target x)).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
    refine (hx.contMDiffAt.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source (I := I) x)] with y hy
    ext a
    rw [hRead]
    change (∑' j, if tag j = r then (w j * a j) • f j y else 0) = Φ (φ y) (S a)
    rw [show S a = (∑' j, G j) a from rfl,tsum_apply hGSum,
      (Φ (φ y)).map_tsum (summable_apply hGSum a)]
    apply tsum_congr
    intro j
    by_cases hj : tag j = r
    · simp only [G,ite_eq_left hj,ContinuousLinearMap.smulRight_apply,l,smul_apply,seedEvaluation_apply,smul_eq_mul,
        hΦv,φ.left_inv hy]
      rfl
    · simp only [G,ite_eq_right hj,zero_apply,map_zero]
  · intro r j x
    rw [hRead,tsum_eq_single j]
    · by_cases hj : tag j = r <;> simp only [lp.coeFn_single,Pi.single_eq_same,mul_one,hj,ite_true,ite_false]
    · intro i hi
      by_cases hj : tag i = r <;>
        simp only [lp.coeFn_single,Pi.single_eq_of_ne hi,mul_zero,zero_smul,hj,ite_true,ite_false]

end JainFirst.Floer.V5.Native

