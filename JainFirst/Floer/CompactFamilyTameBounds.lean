module

public import JainFirst.Floer.CompactTameBounds
public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartFamily
public import JainFirst.Unconditional.Extraction.SmallEnergy.HalfChartReflect

/-! Uniform ambient tangent bounds for a convergent family of tame structures. -/

public noncomputable section

set_option autoImplicit false

open ContinuousLinearMap Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold OnePoint

namespace JainFirst.Floer

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compactness supplies one ambient tangent bound for every member of a family
whose chart representatives are jointly continuous with the sequence parameter.
Only positivity of the actual tangent forms is required. -/
theorem exists_uniform_ambient_tame_bound_of_chart_continuous
    {form : SmoothTwoForm I M} {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) (⊤ : ℕ∞) ι)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hJ : ∀ α : M, ContinuousOn
      (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
        TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2)
      (univ ×ˢ (D ×ˢ (extChartAt I α).target)))
    (hJt : ∀ p, ∀ z ∈ D, ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < form.eval₂ x v (J p z x v)) :
    ∃ A > 0, ∀ p, ∀ z ∈ D, ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I ι x v‖ ^ 2 ≤ A * form.eval₂ x v (J p z x v) := by
  classical
  have hlocal (α : M) : ∃ U : Set M, IsOpen U ∧ α ∈ U ∧
      ∃ A > 0, ∀ p, ∀ z ∈ D, ∀ x ∈ U, ∀ v : TangentSpace I x,
        ‖mvfderiv I ι x v‖ ^ 2 ≤ A * form.eval₂ x v (J p z x v) := by
    let e := extChartAt I α
    let T := trivializationAt E (TangentSpace I) α
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target α)
      (e α) (mem_extChartAt_target α)
    let K := closedBall (e α) (r / 2)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hKe : K ⊆ e.target :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    have hDK : IsCompact (univ ×ˢ (D ×ˢ K) : Set (OnePoint ℕ × ((ℝ × ℝ) × E))) :=
      isCompact_univ.prod (hD.prod hK)
    have hbase {y : E} (hy : y ∈ e.target) : e.symm y ∈ T.baseSet := by
      simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using
        e.map_target hy
    let b : OnePoint ℕ × ((ℝ × ℝ) × E) → E →L[ℝ] E →L[ℝ] ℝ := fun q ↦
      ((compL ℝ E E ℝ).flip
        (TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2)).comp
        (ContinuousAlternatingMap.flatL ℝ E ℝ
          (RoughForm.inChartAt (form : RoughForm I M ℝ 2) α q.2.2))
    have hb (q : OnePoint ℕ × ((ℝ × ℝ) × E)) (a : E) :
        b q a a = RoughForm.inChartAt (form : RoughForm I M ℝ 2) α q.2.2
          ![a, TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2 a] := by
      simp only [b, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ContinuousAlternatingMap.flatL_apply_apply]
    have hbc : ContinuousOn b (univ ×ˢ (D ×ˢ K)) :=
      ((compL ℝ E E ℝ).flip.continuous.comp_continuousOn
        ((hJ α).mono (prod_mono Subset.rfl (prod_mono Subset.rfl hKe)))).clm_comp
        ((ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.comp_continuousOn
          ((form.isSmoothForm.continuousOn_inChartAt α).comp
            (continuous_snd.comp continuous_snd).continuousOn fun q hq ↦ hKe hq.2.2))
    obtain ⟨a, ha, hab⟩ := hDK.exists_pos_forall_mul_norm_sq_le hbc fun q hq v hv ↦ by
      rw [hb, form.inChartAt_apply_almostComplexInChartAt (hKe hq.2.2) q.2.1 v]
      apply hJt q.1 q.2.1 hq.2.1
      intro h0
      apply hv
      rw [← Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℝ) _
        (hbase (hKe hq.2.2)) v, h0, map_zero]
    let G : E → F := ι ∘ e.symm
    have hG : ContDiffOn ℝ (⊤ : ℕ∞) G e.target := by
      have h := hι.comp_contMDiffOn
        (contMDiffOn_extChartAt_symm (I := I) (n := (⊤ : ℕ∞)) α)
      exact contMDiffOn_iff_contDiffOn.1 h
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((hG.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target α) (by simp)).mono hKe)
    let U := e.source ∩ e ⁻¹' ball (e α) (r / 2)
    let C := max 1 B
    have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨U, isOpen_extChartAt_preimage' α isOpen_ball,
      ⟨mem_extChartAt_source α, mem_ball_self (half_pos hr)⟩,
      C ^ 2 / a, div_pos (sq_pos_of_pos hC) ha, ?_⟩
    intro p z hz x hx v
    have hxe : x ∈ e.source := hx.1
    have hxK : e x ∈ K := ball_subset_closedBall hx.2
    have hxb : x ∈ T.baseSet := by
      simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source I] using hxe
    let w : E := T.continuousLinearMapAt ℝ x v
    have hw : w = mfderiv I 𝓘(ℝ, E) e x v := by
      exact congrArg (fun L : TangentSpace I x →L[ℝ] E ↦ L v)
        (TangentBundle.continuousLinearMapAt_trivializationAt
          (I := I) (by simpa only [e, extChartAt_source] using hxe))
    have hGd : DifferentiableAt ℝ G (e x) :=
      (hG.contDiffAt ((isOpen_extChartAt_target α).mem_nhds (e.map_source hxe))).differentiableAt
        (by simp)
    have heq : G ∘ e =ᶠ[𝓝 x] ι := by
      filter_upwards [(isOpen_extChartAt_source (I := I) α).mem_nhds hxe] with y hy
      change ι (e.symm (e y)) = ι y
      rw [e.left_inv hy]
    have hd : mvfderiv I ι x v = fderiv ℝ G (e x) w := by
      rw [hw, ← heq.mvfderiv_eq]
      exact mvfderiv_comp_apply_of_differentiableAt hGd
        (mdifferentiableAt_extChartAt (by simpa only [e, extChartAt_source] using hxe)) v
    have harea : a * ‖w‖ ^ 2 ≤ form.eval₂ x v (J p z x v) := by
      have h := hab (p, (z, e x)) ⟨mem_univ _, hz, hxK⟩ w
      rw [hb, form.inChartAt_apply_almostComplexInChartAt (e.map_source hxe) z w] at h
      change a * ‖w‖ ^ 2 ≤ form.eval₂ (e.symm (e x))
        (T.symmL ℝ (e.symm (e x)) w)
        (J p z (e.symm (e x)) (T.symmL ℝ (e.symm (e x)) w)) at h
      rw [show e.symm (e x) = x from e.left_inv hxe] at h
      simpa only [w, Bundle.Trivialization.symmL_continuousLinearMapAt _ hxb] using h
    have hnorm : ‖mvfderiv I ι x v‖ ≤ C * ‖w‖ := by
      rw [hd]
      exact (le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hB _ hxK).trans (le_max_right _ _)) (norm_nonneg _))
    calc
      _ ≤ (C * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = C ^ 2 * ‖w‖ ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * (form.eval₂ x v (J p z x v) / a) :=
        mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).2 (by simpa [mul_comm] using harea))
          (sq_nonneg _)
      _ = _ := by ring
  choose U hU hαU A hA hbound using hlocal
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ ↦ mem_iUnion.2 ⟨x, hαU x⟩)
  let C := 1 + ∑ α ∈ S, A α
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun α _ ↦ (hA α).le)
  refine ⟨C, hC, fun p z hz x v ↦ ?_⟩
  obtain ⟨α, hα, hx⟩ := mem_iUnion₂.1 (hS (mem_univ x))
  have hAC : A α ≤ C := by
    have h := Finset.single_le_sum (f := A) (fun β _ ↦ (hA β).le) hα
    dsimp [C]
    linarith
  have hnonneg : 0 ≤ form.eval₂ x v (J p z x v) := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hJt p z hz x v hv).le
  exact (hbound α p z hz x hx v).trans (mul_le_mul_of_nonneg_right hAC hnonneg)

/-- Applying the uniform tame estimate to `J v` controls its ambient image with
the same constant; no separate bound on the family of endomorphisms is needed. -/
theorem exists_uniform_ambient_complex_tame_bound_of_chart_continuous
    {form : SmoothTwoForm I M} {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) (⊤ : ℕ∞) ι)
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hJ : ∀ α : M, ContinuousOn
      (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
        TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2)
      (univ ×ˢ (D ×ˢ (extChartAt I α).target)))
    (hJt : ∀ p, ∀ z ∈ D, ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < form.eval₂ x v (J p z x v)) :
    ∃ A > 0, ∀ p, ∀ z ∈ D, ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I ι x (J p z x v)‖ ^ 2 ≤ A * form.eval₂ x v (J p z x v) := by
  obtain ⟨A, hA, hb⟩ := exists_uniform_ambient_tame_bound_of_chart_continuous hι hD hJ hJt
  refine ⟨A, hA, fun p z hz x v ↦ ?_⟩
  have h := hb p z hz x (J p z x v)
  rw [AlmostComplexStructure.apply_apply, SmoothBundleForm.eval₂_neg_right,
    SmoothBundleForm.eval₂_swap form x (J p z x v) v, neg_neg] at h
  exact h

end JainFirst.Floer

namespace JainFirst.Unconditional.Extraction.SmallEnergy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- The chart convergence already used by the half-plane estimates makes the
original structures jointly continuous on every closed source window. -/
theorem HalfChartDataConverge.continuousOn_almostComplexInChartAt
    {form : SmoothTwoForm I M}
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)}
    (hdata : HalfChartDataConverge form J Ks Kt U)
    (hU : IsOpen U) (hDU : D ⊆ U) (hDH : D ⊆ upperHalf) (α : M) :
    ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2)
      (univ ×ˢ (D ×ˢ (extChartAt I α).target)) := by
  obtain ⟨Ĵ, Xs, Xt, hĴ, _, _, hĴc, _, _, hagree⟩ := hdata α
  have hW : IsOpen (U ×ˢ (extChartAt I α).target) := hU.prod (isOpen_extChartAt_target α)
  have hcJ (p : OnePoint ℕ) (q : (ℝ × ℝ) × E)
      (hq : q ∈ D ×ˢ (extChartAt I α).target) : ContDiffAt ℝ 2 (Ĵ p) q :=
    (hĴ p).contDiffAt (hW.mem_nhds ⟨hDU hq.1, hq.2⟩)
  refine (continuousOn_onePoint_apply hcJ (fun q hq ↦ hĴc q ⟨hDU hq.1, hq.2⟩)).congr ?_
  intro q hq
  exact ((hagree q.1 q.2 ⟨⟨hDU hq.2.1, hDH hq.2.1⟩, hq.2.2⟩).1).symm

/-- The one-sided convergence hypothesis already supplies the joint continuity
needed by the compact-family tameness estimate. No new uniformity assumption
is required. -/
theorem HalfChartDataConvergeWithin.continuousOn_almostComplexInChartAt
    {form : SmoothTwoForm I M}
    {J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ} {U D : Set (ℝ × ℝ)}
    (hdata : HalfChartDataConvergeWithin form J Ks Kt U)
    (hU : IsOpen U) (hDU : D ⊆ U) (hDH : D ⊆ upperHalf) (α : M) :
    ContinuousOn (fun q : OnePoint ℕ × ((ℝ × ℝ) × E) ↦
      TauCeti.Floer.almostComplexInChartAt I α (J q.1) q.2)
      (univ ×ˢ (D ×ˢ (extChartAt I α).target)) :=
  (halfChartDataConverge_reflectDomain hU hdata).continuousOn_almostComplexInChartAt
    (isOpen_reflectDomain hU)
    (fun _ hz ↦ inter_upperHalf_subset_reflectDomain U ⟨hDU hz, hDH hz⟩) hDH α

end JainFirst.Unconditional.Extraction.SmallEnergy
