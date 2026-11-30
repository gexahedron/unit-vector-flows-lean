module

public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
public import JainFirst.Native.StripAnalysis.StripScalarCrossingProfile
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import Mathlib.Analysis.Calculus.Deriv.Comp
import all JainFirst.Floer.Strip

/-! Extend two small decaying boundary corrections to one invertible strip field. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Pt" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)

/-- The inverse derivative is bounded by the squared inverse norm times the actual
derivative norm. This applies to the same operator norm used in the raw jet. -/
theorem norm_fderiv_clm_inverse_le (A : Pt → Endomorphism) (z : Pt)
    (hA : DifferentiableAt ℝ A z) (hInv : (A z).IsInvertible) :
    ‖fderiv ℝ (fun x ↦ (A x).inverse) z‖ ≤ ‖(A z).inverse‖ ^ 2 * ‖fderiv ℝ A z‖ := by
  let B := (A z).inverse
  have hD := (hA.hasFDerivAt.clm_inverse hInv
    (hA.clm_inverse_of_completeSpace hInv)).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [hD]
  change ‖-(B ∘L (fderiv ℝ A z v ∘L B))‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ‖B‖ * ‖fderiv ℝ A z v ∘L B‖ := B.opNorm_comp_le _
    _ ≤ ‖B‖ * (‖fderiv ℝ A z v‖ * ‖B‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖B‖ * ((‖fderiv ℝ A z‖ * ‖v‖) * ‖B‖) := by
      gcongr
      exact (fderiv ℝ A z).le_opNorm v
    _ = ‖B‖ ^ 2 * ‖fderiv ℝ A z‖ * ‖v‖ := by ring

/-- Two smooth edge correction fields of norm at most one half, with decaying values
and first derivatives, produce an actual invertible bounded strip frame. -/
theorem exists_stripEdgeGauge
    (C : Bool → ℝ → Endomorphism) (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1 / 2)
    {κ M : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M)
    (hTail : ∀ b s, ‖C b s‖ + ‖deriv (C b) s‖ ≤ M * Real.exp (-κ * |s|))
    (J : Endomorphism) (hJ : ∀ b s v, C b s (J v) = J (C b s v)) :
    ∃ (A : Pt → Endomorphism) (N : ℝ), 0 ≤ N ∧ ContDiff ℝ ∞ A ∧
      (∀ z, (A z).IsInvertible) ∧ ContDiff ℝ ∞ (fun z ↦ (A z).inverse) ∧
      (∀ z, ∀ v, A z (J v) = J (A z v)) ∧
      (∀ (b : Bool) s, A (s, if b then 1 else 0) = 1 + C b s) ∧
      (∀ z ∈ Floer.closedStrip, ‖A z‖ + ‖fderiv ℝ A z‖ ≤ N ∧
        ‖(A z).inverse‖ + ‖fderiv ℝ (fun x ↦ (A x).inverse) z‖ ≤ N ∧
        ‖fderiv ℝ A z‖ ≤ N * Real.exp (-κ * |z.1|)) := by
  let χ (t : ℝ) := 1 - TauCeti.Floer.pregluingCutoff (2 * t - 1)
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub
    (TauCeti.Floer.contDiff_pregluingCutoff.comp (by fun_prop))
  have hχ₀ (t : ℝ) : 0 ≤ χ t := sub_nonneg.mpr (TauCeti.Floer.pregluingCutoff_le_one _)
  have hχ₁ (t : ℝ) : χ t ≤ 1 := sub_le_self _ (TauCeti.Floer.pregluingCutoff_nonneg _)
  have hχ0 : χ 0 = 0 := by simp [χ, TauCeti.Floer.pregluingCutoff_of_le_neg_one]
  have hχ1 : χ 1 = 1 := by norm_num [χ, TauCeti.Floer.pregluingCutoff_of_one_le]
  let A (z : Pt) : Endomorphism := 1 + (1 - χ z.2) • C false z.1 + χ z.2 • C true z.1
  have hA : ContDiff ℝ ∞ A := by
    have hc : ContDiff ℝ ∞ (χ ∘ (Prod.snd : Pt → ℝ)) := hχ.comp contDiff_snd
    exact (contDiff_const.add ((contDiff_const.sub hc).smul ((hC false).comp contDiff_fst))).add
      (hc.smul ((hC true).comp contDiff_fst))
  have hId : ((1 : Endomorphism)).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
  have hIdInv : (1 : Endomorphism).inverse = 1 :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ V)
  have hIdNorm : ‖(1 : Endomorphism)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hNear (z : Pt) : ‖A z - 1‖ ≤ 1 / 2 := by
    have hForm : A z - 1 = (1 - χ z.2) • C false z.1 + χ z.2 • C true z.1 := by
      dsimp only [A]; abel
    rw [hForm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hχ₁ _)), abs_of_nonneg (hχ₀ _)]
    calc
      _ ≤ (1 - χ z.2) * (1 / 2) + χ z.2 * (1 / 2) := add_le_add
        (mul_le_mul_of_nonneg_left (hSmall false z.1) (sub_nonneg.mpr (hχ₁ _)))
        (mul_le_mul_of_nonneg_left (hSmall true z.1) (hχ₀ _))
      _ = _ := by ring
  have hInv (z : Pt) : (A z).IsInvertible := hId.of_mul_norm_sub_lt (hIdInv ▸ hIdNorm)
    (by rw [one_mul]; exact (hNear z).trans_lt (by norm_num))
  have hInvNorm (z : Pt) : ‖(A z).inverse‖ ≤ 2 := by
    have h := hId.norm_inverse_le_of_mul_norm_sub_lt (B := A z) (hIdInv ▸ hIdNorm)
      (by rw [one_mul]; exact (hNear z).trans_lt (by norm_num))
    rw [one_mul] at h
    refine h.trans ((div_le_iff₀ (by linarith [hNear z])).mpr ?_)
    linarith [hNear z]
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hχ.continuous_deriv (by simp)).continuousOn
  let k := max K 0
  have hk : 0 ≤ k := le_max_right _ _
  have hχd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv χ t‖ ≤ k :=
    (hK t ht).trans (le_max_left _ _)
  have hDA (z : Pt) (hz : z ∈ Floer.closedStrip) :
      ‖fderiv ℝ A z‖ ≤ (M + 2 * k * M) * Real.exp (-κ * |z.1|) := by
    let s := z.1
    let t := z.2
    let D := fderiv ℝ A z
    have hds := ((hA.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have hdt := ((hA.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have hs : D (1, 0) = (1 - χ t) • deriv (C false) s + χ t • deriv (C true) s := by
      have h := ((hasDerivAt_const s (1 : Endomorphism)).add
        (((hC false).differentiable (by simp) s).hasDerivAt.const_smul (1 - χ t))).add
          (((hC true).differentiable (by simp) s).hasDerivAt.const_smul (χ t))
      simpa only [A, zero_add] using hds.deriv.symm.trans h.deriv
    have ht : D (0, 1) = (-deriv χ t) • C false s + deriv χ t • C true s := by
      have h := (hχ.differentiable (by simp) t).hasDerivAt
      have h' := ((hasDerivAt_const t (1 : Endomorphism)).add
        (((hasDerivAt_const t (1 : ℝ)).sub h).smul_const (C false s))).add
          (h.smul_const (C true s))
      simpa only [A, zero_add, zero_sub] using hdt.deriv.symm.trans h'.deriv
    have hCval (b : Bool) : ‖C b s‖ ≤ M * Real.exp (-κ * |s|) :=
      (le_add_of_nonneg_right (norm_nonneg (deriv (C b) s))).trans (hTail b s)
    have hCder (b : Bool) : ‖deriv (C b) s‖ ≤ M * Real.exp (-κ * |s|) :=
      (le_add_of_nonneg_left (norm_nonneg (C b s))).trans (hTail b s)
    have hBs : ‖D (1, 0)‖ ≤ M * Real.exp (-κ * |s|) := by
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hχ₁ _)), abs_of_nonneg (hχ₀ _)]
      calc
        _ ≤ (1 - χ t) * (M * Real.exp (-κ * |s|)) + χ t * (M * Real.exp (-κ * |s|)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hCder false) (sub_nonneg.mpr (hχ₁ _)))
            (mul_le_mul_of_nonneg_left (hCder true) (hχ₀ _))
        _ = _ := by ring
    have hBt : ‖D (0, 1)‖ ≤ 2 * k * M * Real.exp (-κ * |s|) := by
      rw [ht]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg]
      calc
        _ ≤ k * (M * Real.exp (-κ * |s|)) + k * (M * Real.exp (-κ * |s|)) := by
          gcongr
          all_goals first | exact hχd t hz | apply hCval
        _ = _ := by ring
    exact (norm_plane_linearMap_le_directions D).trans (by
      simpa only [add_mul] using add_le_add hBs hBt)
  let B := M + 2 * k * M
  let N := 2 + 4 * B
  have hB : 0 ≤ B := by positivity
  have hD₀ (z : Pt) (hz : z ∈ Floer.closedStrip) : ‖fderiv ℝ A z‖ ≤ B :=
    (hDA z hz).trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg _))))
  refine ⟨A, N, by positivity, hA, hInv, ?_, ?_, ?_, ?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun z ↦ hA.contDiffAt.clm_inverse (hInv z)
  · intro z v
    simp [A, map_add, map_smul, hJ]
  · intro b s
    cases b <;> simp [A, hχ0, hχ1]
  · intro z hz
    have hAn : ‖A z‖ ≤ 3 / 2 := (norm_le_norm_sub_add (A z) 1).trans (by linarith [hNear z, hIdNorm])
    have hBn : ‖fderiv ℝ (fun x ↦ (A x).inverse) z‖ ≤ 4 * B :=
      (norm_fderiv_clm_inverse_le A z (hA.differentiable (by simp) z) (hInv z)).trans (by
        have hI := hInvNorm z
        have hD := hD₀ z hz
        have : ‖(A z).inverse‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (A z).inverse]
        exact mul_le_mul this hD (norm_nonneg (fderiv ℝ A z)) (by norm_num))
    refine ⟨by dsimp only [N]; linarith [hD₀ z hz], by dsimp only [N]; linarith [hInvNorm z], ?_⟩
    exact (hDA z hz).trans (mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) (Real.exp_nonneg _))

end JainFirst.Native.StripAnalysis

