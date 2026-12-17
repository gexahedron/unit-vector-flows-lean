module

public import JainFirst.Native.StripAnalysis.StripProjectionTransitionProfile
public import JainFirst.Native.StripAnalysis.StripEdgeGauge

/-! Cut off the exact projector transition to freeze one moving Lagrangian boundary. -/

public noncomputable section

open Filter Function Module Set TauCeti
open scoped ContDiff RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SymplecticForm V} {J : AlmostComplexStructure V}

local notation "Endomorphism" => (V →L[ℝ] V)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

private theorem exists_exp_bound_of_eventual_both
    (F : ℝ → ℝ) (hF : Continuous F) {κ B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ᶠ s in atBot, F s ≤ B * Real.exp (-κ * |s|))
    (hR : ∀ᶠ s in atTop, F s ≤ B * Real.exp (-κ * |s|)) :
    ∃ C ≥ (0 : ℝ), ∀ s, F s ≤ C * Real.exp (-κ * |s|) := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp hL
  obtain ⟨b, hb⟩ := eventually_atTop.mp hR
  have hcont := hF.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)) :
    Continuous (fun s : ℝ ↦ Real.exp (κ * |s|)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B M, hB.trans (le_max_left _ _), fun s ↦ ?_⟩
  by_cases hs₀ : s ≤ a
  · exact (ha s hs₀).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  by_cases hs₁ : b ≤ s
  · exact (hb s hs₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  have hh := (Real.le_norm_self _).trans
    ((hM s ⟨le_of_not_ge hs₀, le_of_not_ge hs₁⟩).trans (le_max_right B M))
  calc
    F s = (F s * Real.exp (κ * |s|)) * Real.exp (-κ * |s|) := by
      rw [mul_assoc, ← Real.exp_add, show κ * |s| + -κ * |s| = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg _)

/-- A moving Lagrangian edge with genuine exponentially convergent projectors admits
one smooth small correction. The two limiting planes are reached exactly on the tails. -/
theorem exists_stripLagrangian_edgeCorrection
    (hJ : form.Compatible J) (hMetric : ∀ v w : V, ⟪v, w⟫ = form v (J w))
    (P : ℝ → Submodule ℝ V) (Q : Bool → Submodule ℝ V)
    (hP : ∀ s, form.IsLagrangian (P s)) (hQ : ∀ d, form.IsLagrangian (Q d))
    (hp : ContDiff ℝ ∞ (fun s ↦ (P s).starProjection))
    {κ : ℝ} (hκ : 0 < κ)
    (hTail : ∀ d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P s).starProjection - (Q d).starProjection‖ +
        ‖deriv (fun r ↦ (P r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|)) :
    ∃ (C : ℝ → Endomorphism) (R M : ℝ), 0 < R ∧ 0 ≤ M ∧ ContDiff ℝ ∞ C ∧
      (∀ s, ‖C s‖ ≤ 1 / 2) ∧
      (∀ s, ‖C s‖ + ‖deriv C s‖ ≤ M * Real.exp (-κ * |s|)) ∧
      (∀ s v, C s (J v) = J (C s v)) ∧
      (∀ s, form.IsLagrangian ((P s).map (1 + C s).toLinearMap)) ∧
      (∀ d s, (if d then R ≤ s else s ≤ -R) →
        (P s).map (1 + C s).toLinearMap = Q d) := by
  let p (s : ℝ) := (P s).starProjection
  let q (d : Bool) := (Q d).starProjection
  let K (d : Bool) (s : ℝ) := stripProjectionTransition (p s) (q d) - 1
  have hKs (d : Bool) : ContDiff ℝ ∞ (K d) := by
    have hEq : K d = fun s ↦ (q d - p s) * (p s + p s - 1) := by
      funext s
      exact stripProjectionTransition_sub_one _ _ (P s).isIdempotentElem_starProjection
    rw [hEq]
    simpa only [ContinuousLinearMap.mul_def] using
      ((contDiff_const (c := q d)).sub hp).clm_comp
        ((hp.add hp).sub (contDiff_const (c := (1 : Endomorphism))))
  have hKtail (d : Bool) : ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖K d s‖ + ‖deriv (K d) s‖ ≤ B * Real.exp (-κ * |s|) := by
    obtain ⟨B, hB, hFar⟩ := hTail d
    refine ⟨7 * B, by positivity, ?_⟩
    filter_upwards [hFar] with s hs
    have hV := norm_stripProjectionTransition_sub_one_le (P s) (Q d)
    rw [norm_sub_rev ((Q d).starProjection) ((P s).starProjection)] at hV
    have hD := norm_deriv_stripProjectionTransition_sub_one_le P (Q d) hp s
    change ‖K d s‖ ≤ 3 * ‖p s - q d‖ at hV
    change ‖deriv (K d) s‖ ≤ 7 * ‖deriv p s‖ at hD
    change ‖p s - q d‖ + ‖deriv p s‖ ≤ _ at hs
    rw [mul_assoc]
    linarith only [hV, hD, hs, norm_nonneg (p s - q d)]
  have hSmall (d : Bool) : ∀ᶠ s in tail d, ‖K d s‖ ≤ 1 / 2 := by
    obtain ⟨B, _, ht⟩ := hKtail d
    have habs : Tendsto (fun s : ℝ ↦ |s|) (tail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have he := (Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul B
    rw [mul_zero] at he
    filter_upwards [ht, he.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
      with s hs hb
    exact (le_add_of_nonneg_right (norm_nonneg (deriv (K d) s))).trans (hs.trans (le_of_lt hb))
  obtain ⟨a, ha⟩ := eventually_atBot.mp (hSmall false)
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hSmall true)
  let R := max 1 (max (-a) b)
  have hR₁ : 1 ≤ R := le_max_left _ _
  have hRa : -R ≤ a := neg_le.mp ((le_max_left (-a) b).trans (le_max_right 1 _))
  have hRb : b ≤ R := (le_max_right (-a) b).trans (le_max_right 1 _)
  let η (d : Bool) (s : ℝ) := TauCeti.Floer.pregluingCutoff
    ((if d then -s else s) + R + 1)
  have hη (d : Bool) : ContDiff ℝ ∞ (η d) := by
    cases d
    · change ContDiff ℝ ∞ (fun s : ℝ ↦ TauCeti.Floer.pregluingCutoff (s + R + 1))
      exact TauCeti.Floer.contDiff_pregluingCutoff.comp (by fun_prop)
    · change ContDiff ℝ ∞ (fun s : ℝ ↦ TauCeti.Floer.pregluingCutoff (-s + R + 1))
      exact TauCeti.Floer.contDiff_pregluingCutoff.comp (by fun_prop)
  have hηn (d : Bool) (s : ℝ) : 0 ≤ η d s := TauCeti.Floer.pregluingCutoff_nonneg _
  have hηb (d : Bool) (s : ℝ) : η d s ≤ 1 := TauCeti.Floer.pregluingCutoff_le_one _
  have hLeft₀ (s : ℝ) (hs : -R ≤ s) : η false s = 0 :=
    TauCeti.Floer.pregluingCutoff_of_one_le (by change 1 ≤ s + R + 1; linarith only [hs])
  have hRight₀ (s : ℝ) (hs : s ≤ R) : η true s = 0 :=
    TauCeti.Floer.pregluingCutoff_of_one_le (by change 1 ≤ -s + R + 1; linarith only [hs])
  have hLeft₁ (s : ℝ) (hs : s ≤ -(R + 2)) : η false s = 1 :=
    TauCeti.Floer.pregluingCutoff_of_le_neg_one (by change s + R + 1 ≤ -1; linarith only [hs])
  have hRight₁ (s : ℝ) (hs : R + 2 ≤ s) : η true s = 1 :=
    TauCeti.Floer.pregluingCutoff_of_le_neg_one (by change -s + R + 1 ≤ -1; linarith only [hs])
  let C (s : ℝ) := η false s • K false s + η true s • K true s
  have hC : ContDiff ℝ ∞ C := ((hη false).smul (hKs false)).add ((hη true).smul (hKs true))
  have hCL (s : ℝ) (hs : s ≤ 0) : C s = η false s • K false s := by
    simp only [C, hRight₀ s (by linarith only [hs, hR₁]), zero_smul, add_zero]
  have hCR (s : ℝ) (hs : 0 ≤ s) : C s = η true s • K true s := by
    simp only [C, hLeft₀ s (by linarith only [hs, hR₁]), zero_smul, zero_add]
  have hCT (d : Bool) (s : ℝ) (hs : (if d then R + 2 ≤ s else s ≤ -(R + 2))) : C s = K d s := by
    cases d
    · rw [hCL s (by change s ≤ -(R + 2) at hs; linarith only [hs, hR₁]), hLeft₁ s hs, one_smul]
    · rw [hCR s (by change R + 2 ≤ s at hs; linarith only [hs, hR₁]), hRight₁ s hs, one_smul]
  have hCN (s : ℝ) : ‖C s‖ ≤ 1 / 2 := by
    by_cases hL : s ≤ -R
    · rw [hCL s (by linarith only [hL, hR₁]), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (hηn _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hηb _ _)).trans (ha s (hL.trans hRa))
    by_cases hR : R ≤ s
    · rw [hCR s (by linarith only [hR, hR₁]), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (hηn _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hηb _ _)).trans (hb s (hRb.trans hR))
    simp only [C, hLeft₀ s (le_of_not_ge hL), hRight₀ s (le_of_not_ge hR), zero_smul, add_zero, norm_zero]
    norm_num
  obtain ⟨Bₗ, hBₗ, hBTₗ⟩ := hKtail false
  obtain ⟨Bᵣ, hBᵣ, hBTᵣ⟩ := hKtail true
  let B := max Bₗ Bᵣ
  have hBoth (d : Bool) : ∀ᶠ s in tail d,
      ‖C s‖ + ‖deriv C s‖ ≤ B * Real.exp (-κ * |s|) := by
    cases d
    · filter_upwards [hBTₗ, eventually_lt_atBot (-(R + 2))] with s hs hFar
      have heq : C =ᶠ[𝓝 s] K false := by
        filter_upwards [Iio_mem_nhds hFar] with t ht
        exact hCT false t (mem_Iio.mp ht).le
      rw [heq.eq_of_nhds, heq.deriv_eq]
      exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
    · filter_upwards [hBTᵣ, eventually_gt_atTop (R + 2)] with s hs hFar
      have heq : C =ᶠ[𝓝 s] K true := by
        filter_upwards [Ioi_mem_nhds hFar] with t ht
        exact hCT true t (mem_Ioi.mp ht).le
      rw [heq.eq_of_nhds, heq.deriv_eq]
      exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  obtain ⟨M, hM, hCM⟩ := exists_exp_bound_of_eventual_both
    (fun s ↦ ‖C s‖ + ‖deriv C s‖) (hC.continuous.norm.add (hC.continuous_deriv (by simp)).norm)
    (hBₗ.trans (le_max_left _ _)) (hBoth false) (hBoth true)
  let D (s : ℝ) : Endomorphism := 1 + C s
  have hDi (s : ℝ) : (D s).IsInvertible := by
    have hI : (1 : Endomorphism).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
    have hI' : ‖(1 : Endomorphism).inverse‖ ≤ 1 := by
      rw [show (1 : Endomorphism).inverse = 1 from
        ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ V)]
      exact ContinuousLinearMap.norm_id_le
    apply hI.of_mul_norm_sub_lt hI'
    rw [one_mul, show D s - 1 = C s by dsimp only [D]; abel]
    exact (hCN s).trans_lt (by norm_num)
  have hDinj (s : ℝ) : Injective (D s) := by
    obtain ⟨a, ha⟩ := hDi s
    rw [← ha]
    exact a.injective
  have hBlend (d : Bool) (s : ℝ) (he : C s = η d s • K d s) (v : V) (hv : v ∈ P s) :
      D s v = (1 - η d s) • v + η d s • (q d) v := by
    rw [show D s = 1 + η d s • K d s from congrArg (fun A : Endomorphism ↦ 1 + A) he]
    change v + η d s • (stripProjectionTransition (p s) (q d) v - v) = _
    rw [stripProjectionTransition_apply_mem (P s) (Q d) hv, smul_sub, sub_smul, one_smul]
    abel
  refine ⟨C, R + 2, M, by linarith only [hR₁], hM, hC, hCN, hCM, ?_, ?_, ?_⟩
  · intro s v
    have hKJ (d : Bool) : K d s (J v) = J (K d s v) := by
      change stripProjectionTransition (p s) (q d) (J v) - J v =
        J (stripProjectionTransition (p s) (q d) v - v)
      rw [stripProjectionTransition_intertwines hMetric (hP s) (hQ d), map_sub]
    simp [C, hKJ, map_add, map_smul]
  · intro s
    by_cases hs : s ≤ 0
    · exact isLagrangian_map_projectionBlend hJ hMetric (hP s) (hQ false)
        (η false s) (D s) (hDinj s) (hBlend false s (hCL s hs))
    · exact isLagrangian_map_projectionBlend hJ hMetric (hP s) (hQ true)
        (η true s) (D s) (hDinj s) (hBlend true s (hCR s (le_of_not_ge hs)))
  · intro d s hs
    have he : D s = stripProjectionTransition (p s) (q d) := by
      rw [show D s = 1 + C s from rfl, hCT d s hs]
      dsimp only [K]
      abel
    change (P s).map (D s).toLinearMap = Q d
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨v, hv, rfl⟩
      change D s v ∈ Q d
      rw [he, stripProjectionTransition_apply_mem (P s) (Q d) hv]
      exact (Q d).starProjection_apply_mem v
    · rw [← (Submodule.equivMapOfInjective (D s).toLinearMap (hDinj s) (P s)).finrank_eq]
      have h₀ := (hP s).two_mul_finrank
      have h₁ := (hQ d).two_mul_finrank
      omega

end JainFirst.Native.StripAnalysis

