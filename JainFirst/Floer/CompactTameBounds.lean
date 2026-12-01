module

public import JainFirst.LagrangianBoundaryEnergy
public import TauCeti.Geometry.Manifold.VectorField.Regularity
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Uniform ambient tangent and Hamiltonian bounds on a compact tame manifold. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed tame structure controls the actual ambient differential on every
tangent space, with one constant on the compact target. -/
theorem exists_ambient_tame_bound {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {ι : M → F} (hι : ContMDiff I 𝓘(ℝ, F) ∞ ι) :
    ∃ A > 0, ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I ι x v‖ ^ 2 ≤ A * form.eval₂ x v (J x v) := by
  classical
  have hlocal (p : M) : ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∃ A > 0, ∀ x ∈ U, ∀ v : TangentSpace I x,
        ‖mvfderiv I ι x v‖ ^ 2 ≤ A * form.eval₂ x v (J x v) := by
    let ψ := extChartPartialDiffeomorph I ∞ p
    have hp : p ∈ ψ.source :=
      (mem_extChartPartialDiffeomorph_source I ∞ p).2
        BoundarylessManifold.isInteriorPoint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ψ.open_target (ψ p) (ψ.map_source hp)
    let K := closedBall (ψ p) (r / 2)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hKψ : K ⊆ ψ.target :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    have hf : ContDiffOn ℝ ∞ (ι ∘ ψ.symm) ψ.target :=
      (hι.comp_contMDiffOn ψ.symm.contMDiffOn).contDiffOn
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((hf.continuousOn_fderiv_of_isOpen ψ.open_target (by simp)).mono hKψ)
    obtain ⟨a, b, ha, _, hab⟩ := exists_boundaryChart_energy_bounds hJ ψ hK hKψ
    have hnhds : ψ.source ∩ ψ ⁻¹' ball (ψ p) (r / 2) ∈ 𝓝 p :=
      inter_mem (ψ.open_source.mem_nhds hp)
        ((ψ.toOpenPartialHomeomorph.continuousAt hp).preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))))
    obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp hnhds
    let C := max 1 B
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨U, hU, hpU, C ^ 2 / a, div_pos (sq_pos_of_pos hC) ha, ?_⟩
    intro x hx v
    have hxψ := (hUsub hx).1
    have hxK : ψ x ∈ K := ball_subset_closedBall (hUsub hx).2
    let w : E := mfderiv I 𝓘(ℝ, E) ψ x v
    have hg : (ι ∘ ψ.symm) ∘ ψ =ᶠ[𝓝 x] ι := by
      filter_upwards [ψ.open_source.mem_nhds hxψ] with y hy
      change ι (ψ.toPartialEquiv.symm (ψ.toPartialEquiv y)) = ι y
      rw [ψ.toPartialEquiv.left_inv hy]
    have hd : mvfderiv I ι x v = fderiv ℝ (ι ∘ ψ.symm) (ψ x) w := by
      rw [← hg.mvfderiv_eq]
      exact mvfderiv_comp_apply_of_differentiableAt
        ((hf.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hxψ))).differentiableAt (by simp))
        (ψ.mdifferentiableAt (by simp) hxψ) v
    have hJchart := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism
      ψ.toOpenPartialHomeomorph hxψ (ψ.mdifferentiableAt (by simp) hxψ)
      (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hxψ))
    have hJv : J.chartPushforward ψ.toOpenPartialHomeomorph (ψ x) w =
        mfderiv I 𝓘(ℝ, E) ψ x (J x v) := by
      simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
        SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
        PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hJchart
      exact (congrArg
        (fun L : TangentSpace I x →L[ℝ] TangentSpace 𝓘(ℝ, E) (ψ x) ↦ (L v : E))
        hJchart).symm
    have harea : a * ‖w‖ ^ 2 ≤ form.eval₂ x v (J x v) := by
      have h := (hab _ hxK w).1
      rw [hJv, show w = mfderiv I 𝓘(ℝ, E) ψ x v from rfl,
        boundaryChartForm_apply_mfderiv form ψ hxψ] at h
      exact h
    have hnorm : ‖mvfderiv I ι x v‖ ≤ C * ‖w‖ := by
      rw [hd]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hB _ hxK).trans (le_max_right _ _)) (norm_nonneg _))
    calc
      _ ≤ (C * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = C ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * (form.eval₂ x v (J x v) / a) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).2 (by simpa [mul_comm] using harea))
          (sq_nonneg _)
      _ = _ := by ring
  choose U hU hpU A hA hbound using hlocal
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ ↦ mem_iUnion.2 ⟨x, hpU x⟩)
  let C := 1 + ∑ p ∈ S, A p
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ ↦ (hA p).le)
  refine ⟨C, hC, fun x v ↦ ?_⟩
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (hS (mem_univ x))
  have hAC : A p ≤ C := by
    have h := Finset.single_le_sum (f := A) (fun q _ ↦ (hA q).le) hp
    dsimp [C]
    linarith
  have hnonneg : 0 ≤ form.eval₂ x v (J x v) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (SmoothTwoForm.tames_iff.mp hJ x v hv).le
  exact (hbound p x hx v).trans (mul_le_mul_of_nonneg_right hAC hnonneg)

/-- The same tame bound controls the ambient image of `J v`. -/
theorem exists_ambient_complex_tame_bound {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    {ι : M → F} (hι : ContMDiff I 𝓘(ℝ, F) ∞ ι) :
    ∃ A > 0, ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I ι x (J x v)‖ ^ 2 ≤ A * form.eval₂ x v (J x v) := by
  obtain ⟨A, hA, hb⟩ := exists_ambient_tame_bound hJ hι
  refine ⟨A, hA, fun x v ↦ ?_⟩
  have h := hb x (J x v)
  rw [SmoothAlmostComplexStructure.apply_apply, SmoothBundleForm.eval₂_neg_right,
    SmoothBundleForm.eval₂_swap form x (J x v) v, neg_neg] at h
  exact h

omit [I.Boundaryless] in
/-- Scalar Hamiltonians have a uniform ambient vector-field bound linear in
the absolute value of the scalar. -/
theorem exists_ambient_scaled_hamiltonian_bound {form : SmoothTwoForm I M}
    (hω : form.IsNondegenerate) {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) ∞ ι) {K : M → ℝ}
    (hK : ContMDiff I 𝓘(ℝ) ∞ K) :
    ∃ B > 0, ∀ (ε : ℝ) (x : M),
      ‖mvfderiv I ι x (form.hamiltonianVectorField (fun y ↦ ε * K y) x)‖ ≤ |ε| * B := by
  have hc : Continuous (fun x ↦ mvfderiv I ι x (form.hamiltonianVectorField K x)) :=
    ((hι.contMDiff_mvfderiv_apply (m := 0) (by simp)).comp
      (hω.contMDiff_hamiltonianVectorField (n := 0) (by simp) (hK.of_le (by simp)))).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun ε x ↦ ?_⟩
  rw [show (fun y ↦ ε * K y) = ε • K from rfl,
    SmoothTwoForm.hamiltonianVectorField_const_smul, map_smul,
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hC x (mem_univ x)).trans (le_max_right _ _)) (abs_nonneg _)

end JainFirst.Floer
