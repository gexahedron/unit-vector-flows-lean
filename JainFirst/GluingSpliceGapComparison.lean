module

public import JainFirst.GluingSpliceSpectral

/-!
# A uniform gap after exponential conjugation

The chord operator changes by the scalar zeroth-order term `-δ` under exponential
conjugation. One unweighted chord gap controls every such operator with `|δ| ≤ γ / 2`,
with one common lower bound `γ / 2`. Thus the two signed end gauges do not require
unrelated gap assumptions.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem integrableOn_chordOperator_sub_sq
    {S : ℝ → V →L[ℝ] V} (hS : Continuous S)
    {J : ℝ → AlmostComplexStructure V} (hJ : Continuous J)
    {v : ℝ → V} (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (δ : ℝ) :
    IntegrableOn (fun t ↦ ‖Floer.asymptoticOperator J S v t - δ • v t‖ ^ 2)
      (Icc (0 : ℝ) 1) := by
  let A : ℝ → V →L[ℝ] V := fun t ↦ LinearMap.toContinuousLinearMap (J t).toLinearMap
  have hAc : Continuous A := AlmostComplexStructure.continuous_iff.mp hJ
  have hd := hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hc : ContinuousOn (fun t ↦
      A t (derivWithin v (Icc 0 1) t - S t (v t)) - δ • v t) (Icc (0 : ℝ) 1) :=
    (hAc.continuousOn.clm_apply
      (hd.sub (hS.continuousOn.clm_apply hv.continuousOn))).sub
        (hv.continuousOn.const_smul δ)
  refine (hc.norm.pow 2).integrableOn_Icc.congr ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  have hdt : derivWithin v (Icc 0 1) t = deriv v t :=
    derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  change ‖A t (derivWithin v (Icc 0 1) t - S t (v t)) - δ • v t‖ ^ 2 = _
  rw [hdt]
  simp only [Floer.asymptoticOperator_def]
  rfl

/-- Transverse chord planes give one uniform spectral lower bound for all sufficiently
small positive or negative exponential weights. The shifted operator is the actual
native chord operator minus scalar multiplication by the weight. -/
theorem exists_uniform_weighted_chord_spectralGap
    {S : ℝ → V →L[ℝ] V} (hS : Continuous S)
    {J : ℝ → AlmostComplexStructure V} (hJ : Continuous J)
    {L₀ L₁ : Submodule ℝ V} (htrans : TransverseChordPlanes S L₀ L₁) :
    ∃ γ > 0, ∀ δ : ℝ, |δ| ≤ γ / 2 →
      ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) → v 0 ∈ L₀ → v 1 ∈ L₁ →
        (γ / 2) ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
          ∫ t in Icc (0 : ℝ) 1, ‖Floer.asymptoticOperator J S v t - δ • v t‖ ^ 2 := by
  obtain ⟨γ, hγ, hgap⟩ := exists_chord_spectralGap hS hJ htrans
  refine ⟨γ, hγ, fun δ hδ v hv hv₀ hv₁ ↦ ?_⟩
  have hiδ := integrableOn_chordOperator_sub_sq hS hJ hv δ
  have hi : IntegrableOn (fun t ↦ ‖Floer.asymptoticOperator J S v t‖ ^ 2)
      (Icc (0 : ℝ) 1) := by
    simpa only [zero_smul, sub_zero] using integrableOn_chordOperator_sub_sq hS hJ hv 0
  have hiv : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hv.continuousOn.norm.pow 2).integrableOn_Icc
  have hpoint (t : ℝ) : ‖Floer.asymptoticOperator J S v t‖ ^ 2 ≤
      2 * ‖Floer.asymptoticOperator J S v t - δ • v t‖ ^ 2 + 2 * δ ^ 2 * ‖v t‖ ^ 2 := by
    let a := Floer.asymptoticOperator J S v t
    have hnorm : ‖a‖ ≤ ‖a - δ • v t‖ + |δ| * ‖v t‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_le_norm_sub_add a (δ • v t)
    calc
      ‖a‖ ^ 2 ≤ (‖a - δ • v t‖ + |δ| * ‖v t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖a - δ • v t‖ - |δ| * ‖v t‖), sq_abs δ]
  have hInt := integral_mono hi ((hiδ.const_mul 2).add (hiv.const_mul (2 * δ ^ 2))) hpoint
  simp only [Pi.add_apply] at hInt
  rw [integral_add (hiδ.const_mul 2) (hiv.const_mul (2 * δ ^ 2)),
    integral_const_mul, integral_const_mul] at hInt
  have hδsq : δ ^ 2 ≤ (γ / 2) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    simpa only [sq_abs] using h
  have hIv : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2 :=
    integral_nonneg fun t ↦ sq_nonneg _
  have hscaled := mul_le_mul_of_nonneg_right hδsq hIv
  have hbase := hgap v hv hv₀ hv₁
  nlinarith

end JainFirst.StripGluing
