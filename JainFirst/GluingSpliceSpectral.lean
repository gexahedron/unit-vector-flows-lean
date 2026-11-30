module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator
public import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Spectral lower bounds at transverse Hamiltonian chord ends

The propagator of the linearized Hamiltonian equation removes its zeroth-order term.
Transversality of the transported endpoint planes then gives a path Poincaré inequality.
This proves a positive lower bound for the actual time-dependent asymptotic operator on
paths, without replacing the endpoint conditions by periodic ones. The proof uses the
pinned Dyson series and transverse-boundary Poincaré inequality.

The final comparison is in these coordinate norms. Identifying them with the geometric
chord variation readings and proving nonlinear finite-energy decay remain separate tasks.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped NNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem derivWithin_ae_deriv (v : ℝ → V) :
    derivWithin v (Icc 0 1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] deriv v := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

private theorem integrableOn_norm_deriv_sq {v : ℝ → V}
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) :
    IntegrableOn (fun t ↦ ‖deriv v t‖ ^ 2) (Icc (0 : ℝ) 1) :=
  ((hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).norm.pow 2)
    |>.integrableOn_Icc.congr ((derivWithin_ae_deriv v).mono fun _ h ↦ congrArg (‖·‖ ^ 2) h)

private theorem contDiff_inverse_propagator [CompleteSpace V]
    {S : ℝ → V →L[ℝ] V} (hS : Continuous S) :
    ContDiff ℝ 1 (dysonSeries (-S)) := by
  apply (contDiff_succ_iff_deriv (n := 0)).mpr
  refine ⟨fun t ↦ (hasDerivAt_dysonSeries hS.neg t).differentiableAt, by simp, ?_⟩
  have hd : deriv (dysonSeries (-S)) = fun t ↦ dysonSeries (-S) t * (-S t) :=
    funext fun t ↦ (hasDerivAt_dysonSeries hS.neg t).deriv
  rw [hd]
  exact contDiff_zero.mpr ((continuous_dysonSeries hS.neg).mul hS.neg)

/-- Hamiltonian nondegeneracy in a linear trivialization: the initial endpoint plane and
the inverse propagator image of the final endpoint plane have zero intersection. -/
def TransverseChordPlanes [CompleteSpace V] (S : ℝ → V →L[ℝ] V)
    (L₀ L₁ : Submodule ℝ V) : Prop :=
  Disjoint L₀ (L₁.comap (dysonSeriesLeft S 1).toLinearMap)

/-- A transverse pair of transported endpoint planes gives a quantitative estimate for
the full time-dependent linearized chord equation. The estimate is uniform over all
`C¹` paths with the prescribed endpoint conditions, including their boundary values. -/
theorem exists_chord_covariant_poincare [FiniteDimensional ℝ V]
    {S : ℝ → V →L[ℝ] V} (hS : Continuous S) {L₀ L₁ : Submodule ℝ V}
    (htrans : TransverseChordPlanes S L₀ L₁) :
    ∃ C > 0, ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ L₀ → v 1 ∈ L₁ → ∀ t ∈ Icc (0 : ℝ) 1,
        ‖v t‖ ^ 2 ≤ C * ∫ r in Icc (0 : ℝ) 1, ‖deriv v r - S r (v r)‖ ^ 2 := by
  let P := dysonSeriesLeft S
  let Q := dysonSeries (-S)
  have hP : Continuous P := continuous_dysonSeriesLeft hS
  have hQ : ContDiff ℝ 1 Q := contDiff_inverse_propagator hS
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hP.norm.continuousOn : ContinuousOn (fun t ↦ ‖P t‖) (Icc (0 : ℝ) 1))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hQ.continuous.norm.continuousOn : ContinuousOn (fun t ↦ ‖Q t‖) (Icc (0 : ℝ) 1))
  let A' := max A 1
  let B' := max B 1
  have hA' : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖P t‖ ≤ A' := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hA t ht).trans (le_max_left _ _)
  have hBQ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖Q t‖ ≤ B' := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hB t ht).trans (le_max_left _ _)
  obtain ⟨C, hC, hbound⟩ := L₀.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint
    (L₁.comap (P 1).toLinearMap) htrans
  refine ⟨A' ^ 2 * C * B' ^ 2, by positivity, fun v hv hv₀ hv₁ t ht ↦ ?_⟩
  let w : ℝ → V := fun r ↦ Q r (v r)
  have hw : ContDiffOn ℝ 1 w (Icc 0 1) := hQ.contDiffOn.clm_apply hv
  have hPQ (r : ℝ) (a : V) : P r (Q r a) = a := by
    change (dysonSeriesLeft S r * dysonSeries (-S) r) a = a
    rw [dysonSeriesLeft_mul_dysonSeries_neg hS]
    rfl
  have hw₀ : w 0 ∈ L₀ := by simpa [w, Q] using hv₀
  have hw₁ : w 1 ∈ L₁.comap (P 1).toLinearMap := by
    change P 1 (Q 1 (v 1)) ∈ L₁
    rwa [hPQ]
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1,
      deriv w r = Q r (deriv v r - S r (v r)) := by
    intro r hr
    have hdv := (hv.differentiableOn one_ne_zero r ⟨hr.1.le, hr.2.le⟩).differentiableAt
      (Icc_mem_nhds hr.1 hr.2)
    rw [show w = fun r ↦ Q r (v r) from rfl,
      ((hasDerivAt_dysonSeries hS.neg r).clm_apply hdv.hasDerivAt).deriv]
    change (Q r * (-S r)) (v r) + Q r (deriv v r) = Q r _
    simp only [mul_apply_eq_comp, neg_apply, map_sub, map_neg]
    abel
  have hdi : IntegrableOn (fun r ↦ ‖deriv v r - S r (v r)‖ ^ 2)
      (Icc (0 : ℝ) 1) := by
    have hc := hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    refine ((hc.sub (hS.continuousOn.clm_apply hv.continuousOn)).norm.pow 2)
      |>.integrableOn_Icc.congr ((derivWithin_ae_deriv v).mono fun r h ↦ ?_)
    change ‖derivWithin v (Icc 0 1) r - S r (v r)‖ ^ 2 = _
    rw [h]
  have hInt : (∫ r in Icc (0 : ℝ) 1, ‖deriv w r‖ ^ 2) ≤
      B' ^ 2 * ∫ r in Icc (0 : ℝ) 1, ‖deriv v r - S r (v r)‖ ^ 2 := by
    rw [← integral_const_mul]
    apply integral_mono_ae (integrableOn_norm_deriv_sq hw) (hdi.const_mul _)
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with r hr
    rw [hderiv r hr]
    have hnorm := ((Q r).le_opNorm (deriv v r - S r (v r))).trans
      (mul_le_mul_of_nonneg_right (hBQ r ⟨hr.1.le, hr.2.le⟩) (norm_nonneg _))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hvw : ‖v t‖ ≤ A' * ‖w t‖ := by
    rw [← hPQ t (v t)]
    exact ((P t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hAP t ht) (norm_nonneg _))
  calc
    ‖v t‖ ^ 2 ≤ A' ^ 2 * ‖w t‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hvw 2
    _ ≤ A' ^ 2 * (C * (B' ^ 2 *
        ∫ r in Icc (0 : ℝ) 1, ‖deriv v r - S r (v r)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left ((hbound w hw hw₀ hw₁ t ht).trans
        (mul_le_mul_of_nonneg_left hInt hC.le)) (sq_nonneg _)
    _ = _ := by ring

/-- Transversality may equivalently be checked after applying the time-one propagator
to the initial plane. This is the usual linearized Hamiltonian-chord condition. -/
theorem transverseChordPlanes_iff_disjoint_map [CompleteSpace V]
    {S : ℝ → V →L[ℝ] V} (hS : Continuous S) (L₀ L₁ : Submodule ℝ V) :
    TransverseChordPlanes S L₀ L₁ ↔
      Disjoint (L₀.map (dysonSeriesLeft S 1).toLinearMap) L₁ := by
  have hinj : Injective (fun x : V ↦ dysonSeriesLeft S 1 x) := by
    intro x y h
    have := congrArg (fun a : V ↦ (dysonSeries (-S) 1 : V →L[ℝ] V) a) h
    simpa only [← mul_apply_eq_comp,
      dysonSeries_neg_mul_dysonSeriesLeft hS, one_apply_eq_self] using this
  simp only [TransverseChordPlanes, Submodule.disjoint_def]
  constructor
  · intro h x hx hx₁
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    have hy₀ := h y hy hx₁
    simp [hy₀]
  · intro h x hx hx₁
    apply hinj
    simpa using h _ (Submodule.mem_map.mpr ⟨x, hx, rfl⟩) hx₁

/-- The time-dependent Hamiltonian chord asymptotic operator has a positive `L²` lower
bound when its propagated endpoint planes are transverse. This applies to all `C¹`
paths on the closed time interval and uses the existing native asymptotic operator. -/
theorem exists_chord_spectralGap [FiniteDimensional ℝ V]
    {S : ℝ → V →L[ℝ] V} (hS : Continuous S)
    {J : ℝ → AlmostComplexStructure V} (hJ : Continuous J)
    {L₀ L₁ : Submodule ℝ V} (htrans : TransverseChordPlanes S L₀ L₁) :
    ∃ γ > 0, ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ L₀ → v 1 ∈ L₁ →
        γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
          ∫ t in Icc (0 : ℝ) 1, ‖Floer.asymptoticOperator J S v t‖ ^ 2 := by
  let A : ℝ → V →L[ℝ] V := fun t ↦ LinearMap.toContinuousLinearMap (J t).toLinearMap
  have hAc : Continuous A := AlmostComplexStructure.continuous_iff.mp hJ
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hAc.norm.continuousOn : ContinuousOn (fun t ↦ ‖A t‖) (Icc (0 : ℝ) 1))
  let B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖A t‖ ≤ B' := by
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using (hB t ht).trans (le_max_left _ _)
  obtain ⟨C, hC, hbound⟩ := exists_chord_covariant_poincare hS htrans
  let K := C * B' ^ 2
  have hK : 0 < K := mul_pos hC (sq_pos_of_pos hB')
  refine ⟨(Real.sqrt K)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hK), fun v hv hv₀ hv₁ ↦ ?_⟩
  have hi : IntegrableOn (fun t ↦ ‖Floer.asymptoticOperator J S v t‖ ^ 2)
      (Icc (0 : ℝ) 1) := by
    have hc := hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hi : IntegrableOn (fun t ↦
        ‖A t (derivWithin v (Icc 0 1) t - S t (v t))‖ ^ 2) (Icc (0 : ℝ) 1) :=
      ((hAc.continuousOn.clm_apply
        (hc.sub (hS.continuousOn.clm_apply hv.continuousOn))).norm.pow 2).integrableOn_Icc
    exact hi.congr ((derivWithin_ae_deriv v).mono fun t ht ↦ by
      change ‖A t (derivWithin v (Icc 0 1) t - S t (v t))‖ ^ 2 = _
      rw [ht]
      simp only [Floer.asymptoticOperator_def]
      rfl)
  have hcov (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖deriv v t - S t (v t)‖ ^ 2 ≤
        B' ^ 2 * ‖Floer.asymptoticOperator J S v t‖ ^ 2 := by
    let a := deriv v t - S t (v t)
    have hnorm : ‖a‖ ≤ B' * ‖J t a‖ := by
      calc
        ‖a‖ = ‖A t (J t a)‖ := by change ‖a‖ = ‖J t (J t a)‖; rw [(J t).apply_apply, norm_neg]
        _ ≤ ‖A t‖ * ‖J t a‖ := (A t).le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hAB t ht) (norm_nonneg _)
    simpa only [mul_pow, Floer.asymptoticOperator_def, a] using
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcovInt : (∫ t in Icc (0 : ℝ) 1, ‖deriv v t - S t (v t)‖ ^ 2) ≤
      B' ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖Floer.asymptoticOperator J S v t‖ ^ 2 := by
    have hc := hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
    have hi' : IntegrableOn (fun t ↦ ‖deriv v t - S t (v t)‖ ^ 2)
        (Icc (0 : ℝ) 1) :=
      ((hc.sub (hS.continuousOn.clm_apply hv.continuousOn)).norm.pow 2)
        |>.integrableOn_Icc.congr ((derivWithin_ae_deriv v).mono fun t h ↦ by
          change ‖derivWithin v (Icc 0 1) t - S t (v t)‖ ^ 2 = _
          rw [h])
    rw [← integral_const_mul]
    exact setIntegral_mono_on hi' (hi.const_mul _) measurableSet_Icc hcov
  have hpoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖v t‖ ^ 2 ≤ K * ∫ t in Icc (0 : ℝ) 1,
        ‖Floer.asymptoticOperator J S v t‖ ^ 2 :=
    (hbound v hv hv₀ hv₁ t ht).trans
      ((mul_le_mul_of_nonneg_left hcovInt hC.le).trans_eq (by dsimp [K]; ring))
  have hInt : (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
      K * ∫ t in Icc (0 : ℝ) 1, ‖Floer.asymptoticOperator J S v t‖ ^ 2 := by
    simpa using setIntegral_mono_on (hv.continuousOn.norm.pow 2).integrableOn_Icc
      (integrableOn_const (μ := volume) (by simp)) measurableSet_Icc hpoint
  simp only [inv_pow, Real.sq_sqrt hK.le]
  exact (inv_mul_le_iff₀ hK).mpr hInt

/-- A transverse Hamiltonian chord in a symplectic vector space has a positive gap for
its actual linearized Hamiltonian field. Transversality is imposed on the derivative of
the time-one flow; the propagator and the quantitative lower bound are constructed. -/
theorem exists_hamiltonian_chord_spectralGap [FiniteDimensional ℝ V]
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} {K : ℝ≥0}
    (hX : LipschitzWith K (ω.timeDependentHamiltonianSuspension H))
    (hH : ContDiff ℝ 2 (uncurry H)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    {J : ℝ → AlmostComplexStructure V} (hJ : Continuous J)
    (L₀ L₁ : Submodule ℝ V)
    (htrans : Disjoint (L₀.map
      (fderiv ℝ (ω.timeDependentHamiltonianFlow H hX 0 1) (x 0)).toLinearMap) L₁) :
    ∃ γ > 0, ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ L₀ → v 1 ∈ L₁ →
        γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
          ∫ t in Icc (0 : ℝ) 1, ‖Floer.asymptoticOperator J
            (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) v t‖ ^ 2 := by
  have hS := ω.continuous_fderiv_hamiltonianVectorField_comp hH
    (continuous_iff_continuousAt.mpr fun t ↦ (hx t).continuousAt)
  apply exists_chord_spectralGap hS hJ
  apply (transverseChordPlanes_iff_disjoint_map hS L₀ L₁).mpr
  have heq := ω.fderiv_timeDependentHamiltonianFlow_eq_dysonSeriesLeft hX hH hx 0 1
  simp only [zero_add, sub_zero] at heq
  rwa [← heq]

end JainFirst.StripGluing
