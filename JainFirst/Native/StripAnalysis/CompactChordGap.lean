module

public import JainFirst.GluingSpliceGapComparison
public import Mathlib.Data.Finset.Lattice.Fold
import all JainFirst.GluingSpliceSpectral
import all JainFirst.GluingSpliceGapComparison

/-!
# Uniform chord gaps for compact families of constant Hamiltonian ends

Transversality of the actual time-one propagator gives covariant Poincaré
coercivity. The estimate persists under small changes of the Hamiltonian
linearization, so compactness gives one positive bound for a whole family.
A bounded family of almost complex structures and both signed exponential
shifts are then allowed. No self-adjoint spectral decomposition is used.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem integrable_covariant_sq (S : V →L[ℝ] V) {v : ℝ → V}
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) :
    IntegrableOn (fun t ↦ ‖deriv v t - S (v t)‖ ^ 2) (Icc (0 : ℝ) 1) := by
  have hd := hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  refine ((hd.sub (S.continuous.comp_continuousOn hv.continuousOn)).norm.pow 2)
    |>.integrableOn_Icc.congr ?_
  filter_upwards [StripGluing.derivWithin_ae_deriv v] with t ht
  change ‖derivWithin v (Icc 0 1) t - S (v t)‖ ^ 2 = _
  rw [ht]

private theorem exists_covariant_gap (S : V →L[ℝ] V)
    {L₀ L₁ : Submodule ℝ V}
    (htrans : StripGluing.TransverseChordPlanes (fun _ ↦ S) L₀ L₁) :
    ∃ γ > 0, ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ L₀ → v 1 ∈ L₁ →
      γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, ‖deriv v t - S (v t)‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    StripGluing.exists_chord_covariant_poincare continuous_const htrans
  refine ⟨(Real.sqrt C)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hC), fun v hv h₀ h₁ ↦ ?_⟩
  have hInt : (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
      C * ∫ t in Icc (0 : ℝ) 1, ‖deriv v t - S (v t)‖ ^ 2 := by
    simpa using setIntegral_mono_on (hv.continuousOn.norm.pow 2).integrableOn_Icc
      (integrableOn_const (μ := volume) (by simp)) measurableSet_Icc (hbound v hv h₀ h₁)
  simp only [inv_pow, Real.sq_sqrt hC.le]
  exact (inv_mul_le_iff₀ hC).mpr hInt

omit [FiniteDimensional ℝ V] in
private theorem covariant_gap_perturb {S T : V →L[ℝ] V}
    {L₀ L₁ : Submodule ℝ V} {γ : ℝ}
    (hgap : ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ L₀ → v 1 ∈ L₁ →
      γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, ‖deriv v t - S (v t)‖ ^ 2)
    (hST : ‖T - S‖ ≤ γ / 2) (v : ℝ → V)
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (h₀ : v 0 ∈ L₀) (h₁ : v 1 ∈ L₁) :
    (γ / 2) ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1, ‖deriv v t - T (v t)‖ ^ 2 := by
  have hpoint (t : ℝ) : ‖deriv v t - S (v t)‖ ^ 2 ≤
      2 * ‖deriv v t - T (v t)‖ ^ 2 + 2 * (γ / 2) ^ 2 * ‖v t‖ ^ 2 := by
    have he : deriv v t - S (v t) =
        (deriv v t - T (v t)) + (T - S) (v t) := by simp
    have hn : ‖deriv v t - S (v t)‖ ≤
        ‖deriv v t - T (v t)‖ + γ / 2 * ‖v t‖ := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (((T - S).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hST (norm_nonneg _))))
    have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖deriv v t - T (v t)‖ - γ / 2 * ‖v t‖)]
  have hi := integrable_covariant_sq S hv
  have hiT := integrable_covariant_sq T hv
  have hiv : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hv.continuousOn.norm.pow 2).integrableOn_Icc
  have hInt := integral_mono hi ((hiT.const_mul 2).add (hiv.const_mul (2 * (γ / 2) ^ 2))) hpoint
  simp only [Pi.add_apply] at hInt
  rw [integral_add (hiT.const_mul 2) (hiv.const_mul (2 * (γ / 2) ^ 2)),
    integral_const_mul, integral_const_mul] at hInt
  have hbase := hgap v hv h₀ h₁
  nlinarith

/-- A compact family of transverse constant Hamiltonian linearizations has
one covariant coercivity bound, on the fixed actual boundary planes. -/
theorem exists_uniform_covariant_chord_gap
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (S : X → V →L[ℝ] V) (hS : Continuous S) (L₀ L₁ : Submodule ℝ V)
    (htrans : ∀ x, StripGluing.TransverseChordPlanes (fun _ ↦ S x) L₀ L₁) :
    ∃ γ > 0, ∀ x (v : ℝ → V), ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ L₀ → v 1 ∈ L₁ →
      γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, ‖deriv v t - S x (v t)‖ ^ 2 := by
  classical
  choose γ hγ hgap using fun x ↦ exists_covariant_gap (S x) (htrans x)
  let U (x : X) : Set X := {y | ‖S y - S x‖ < γ x / 2}
  have hopen (x : X) : IsOpen (U x) :=
    isOpen_lt (hS.sub continuous_const).norm continuous_const
  have hself (x : X) : x ∈ U x := by
    change ‖S x - S x‖ < γ x / 2
    simpa using half_pos (hγ x)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U hopen
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hself x⟩)
  have hTne : T.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (hT (mem_univ x))
    exact ⟨y, hy⟩
  let gap := T.inf' hTne (fun x ↦ γ x / 2)
  have hpos : 0 < gap := (Finset.lt_inf'_iff hTne).mpr fun x _ ↦ half_pos (hγ x)
  refine ⟨gap, hpos, fun x v hv h₀ h₁ ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  have hle : gap ≤ γ y / 2 := Finset.inf'_le _ hy
  have hint : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hle 2) hint).trans
    (covariant_gap_perturb (hgap y) (le_of_lt hxy) v hv h₀ h₁)

/-- The covariant bound controls arbitrary continuous almost complex end
structures with one operator-norm bound, including both signed weight shifts. -/
theorem weighted_chord_gap_of_covariant_bound
    {S : V →L[ℝ] V} {L₀ L₁ : Submodule ℝ V} {γ B : ℝ}
    (hB : 0 < B)
    (hgap : ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) →
      v 0 ∈ L₀ → v 1 ∈ L₁ →
      γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1, ‖deriv v t - S (v t)‖ ^ 2)
    (J : ℝ → AlmostComplexStructure V) (hJ : Continuous J)
    (hJB : ∀ t ∈ Icc (0 : ℝ) 1, ‖(J t).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (δ : ℝ) (hδ : |δ| ≤ γ / (2 * B)) (v : ℝ → V)
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (h₀ : v 0 ∈ L₀) (h₁ : v 1 ∈ L₁) :
    (γ / (2 * B)) ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1,
        ‖TauCeti.Floer.asymptoticOperator J (fun _ ↦ S) v t - δ • v t‖ ^ 2 := by
  let A := TauCeti.Floer.asymptoticOperator J (fun _ ↦ S) v
  have hiδ := StripGluing.integrableOn_chordOperator_sub_sq (S := fun _ ↦ S) continuous_const hJ hv δ
  have hi : IntegrableOn (fun t ↦ ‖A t‖ ^ 2) (Icc (0 : ℝ) 1) := by
    simpa only [zero_smul, sub_zero] using
      StripGluing.integrableOn_chordOperator_sub_sq (S := fun _ ↦ S) continuous_const hJ hv 0
  have hiv : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hv.continuousOn.norm.pow 2).integrableOn_Icc
  have hcov (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖deriv v t - S (v t)‖ ^ 2 ≤ B ^ 2 * ‖A t‖ ^ 2 := by
    have hn : ‖deriv v t - S (v t)‖ ≤ B * ‖A t‖ := by
      calc
        _ = ‖J t (A t)‖ := by
          dsimp [A]
          rw [TauCeti.Floer.asymptoticOperator_def, (J t).apply_apply, norm_neg]
        _ ≤ ‖(J t).toLinearMap.toContinuousLinearMap‖ * ‖A t‖ :=
          ((J t).toLinearMap.toContinuousLinearMap).le_opNorm _
        _ ≤ B * ‖A t‖ := mul_le_mul_of_nonneg_right (hJB t ht) (norm_nonneg _)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcovInt : (∫ t in Icc (0 : ℝ) 1, ‖deriv v t - S (v t)‖ ^ 2) ≤
      B ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖A t‖ ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrable_covariant_sq S hv) (hi.const_mul _)
      measurableSet_Icc hcov
  have hpoint (t : ℝ) : ‖A t‖ ^ 2 ≤
      2 * ‖A t - δ • v t‖ ^ 2 + 2 * δ ^ 2 * ‖v t‖ ^ 2 := by
    have hn : ‖A t‖ ≤ ‖A t - δ • v t‖ + |δ| * ‖v t‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_le_norm_sub_add (A t) (δ • v t)
    have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖A t - δ • v t‖ - |δ| * ‖v t‖), sq_abs δ]
  have hInt := integral_mono hi ((hiδ.const_mul 2).add (hiv.const_mul (2 * δ ^ 2))) hpoint
  simp only [Pi.add_apply] at hInt
  rw [integral_add (hiδ.const_mul 2) (hiv.const_mul (2 * δ ^ 2)),
    integral_const_mul, integral_const_mul] at hInt
  have hδsq : δ ^ 2 ≤ (γ / (2 * B)) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg δ) hδ 2
  have hIv : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hscaled := mul_le_mul_of_nonneg_right hδsq hIv
  have hbase := (hgap v hv h₀ h₁).trans hcovInt
  have hdivide : (γ / B) ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1, ‖A t‖ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hB)]
    simpa only [mul_comm] using hbase
  have hratio : (γ / B) ^ 2 = 4 * (γ / (2 * B)) ^ 2 := by ring
  rw [hratio] at hdivide
  change (γ / (2 * B)) ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤ _
  nlinarith

/-- One positive gap and both signed exponential shifts work simultaneously
for a compact family of constant Hamiltonian ends and time-dependent complex
structures. The operator-norm bound on the structures is obtained by compactness. -/
theorem exists_uniform_compact_weighted_chord_gap
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (S : X → V →L[ℝ] V) (hS : Continuous S)
    (J : X × ℝ → AlmostComplexStructure V) (hJ : Continuous J)
    (L₀ L₁ : Submodule ℝ V)
    (htrans : ∀ x, StripGluing.TransverseChordPlanes (fun _ ↦ S x) L₀ L₁) :
    ∃ γ > 0, ∀ x (δ : ℝ), |δ| ≤ γ → ∀ v : ℝ → V,
      ContDiffOn ℝ 1 v (Icc 0 1) → v 0 ∈ L₀ → v 1 ∈ L₁ →
      γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
        ∫ t in Icc (0 : ℝ) 1,
          ‖TauCeti.Floer.asymptoticOperator (fun t ↦ J (x, t))
            (fun _ ↦ S x) v t - δ • v t‖ ^ 2 := by
  obtain ⟨γ, hγ, hgap⟩ := exists_uniform_covariant_chord_gap S hS L₀ L₁ htrans
  let A (q : X × Set.Icc (0 : ℝ) 1) : V →L[ℝ] V :=
    (J (q.1, q.2.val)).toLinearMap.toContinuousLinearMap
  have hA : Continuous A := AlmostComplexStructure.continuous_iff.mp
    (hJ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hA.norm.continuousOn
  let B' := max B 1
  have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound (x : X) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(J (x, t)).toLinearMap.toContinuousLinearMap‖ ≤ B' := by
    have hb := hB (x, ⟨t, ht⟩) (mem_univ _)
    simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hb.trans (le_max_left B 1)
  refine ⟨γ / (2 * B'), div_pos hγ (mul_pos zero_lt_two hB'), ?_⟩
  intro x δ hδ v hv h₀ h₁
  exact weighted_chord_gap_of_covariant_bound hB' (hgap x) (fun t ↦ J (x, t))
    (hJ.comp (continuous_const.prodMk continuous_id)) (hbound x) δ hδ v hv h₀ h₁

end JainFirst.Native.StripAnalysis
