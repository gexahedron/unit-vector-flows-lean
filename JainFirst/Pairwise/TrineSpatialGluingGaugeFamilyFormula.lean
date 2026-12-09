module

public import JainFirst.Pairwise.TrineSpatialGluingProjectionGaugeSource

/-!
# A fixed formula for the local weighted source gauge

The transverse cutoff is fixed once. The forward field is the convex
interpolation of the two edge corrections, and the reverse field is its
pointwise inverse. Exposing these formulas permits parameter estimates for
the actual completed sources.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.Native.StripAnalysis JainFirst.NativeInterface.V2
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Pt" => ℝ × ℝ
local notation "Endo" => V →L[ℝ] V

/-- The fixed transverse interpolation, equal to zero and one on the edges. -/
@[expose] def edgeGaugeCutoff (t : ℝ) : ℝ :=
  1 - TauCeti.Floer.pregluingCutoff (2 * t - 1)

/-- The chosen strip field, retaining its formula throughout parameter changes. -/
@[expose] def edgeGauge (C : Bool → ℝ → Endo) (z : Pt) : Endo :=
  1 + (1 - edgeGaugeCutoff z.2) • C false z.1 +
    edgeGaugeCutoff z.2 • C true z.1

/-- Both the fixed interpolation and its inverse have bounded first jets. -/
theorem edgeGauge_bounds
    (C : Bool → ℝ → Endo) (hC : ∀ b, ContDiff ℝ ∞ (C b))
    (hSmall : ∀ b s, ‖C b s‖ ≤ 1 / 2)
    {K : ℝ} (hK : 0 ≤ K) (hD : ∀ b s, ‖deriv (C b) s‖ ≤ K) :
    ∃ N : ℝ, 0 ≤ N ∧ ContDiff ℝ ∞ (edgeGauge C) ∧
      (∀ z, (edgeGauge C z).IsInvertible) ∧
      ContDiff ℝ ∞ (fun z ↦ (edgeGauge C z).inverse) ∧
      (∀ (b : Bool) s, edgeGauge C (s, if b then 1 else 0) = 1 + C b s) ∧
      (∀ z, ‖edgeGauge C z - 1‖ ≤ 1 / 2 ∧ ‖(edgeGauge C z).inverse‖ ≤ 2) ∧
      ∀ z ∈ JainFirst.Floer.closedStrip,
        ‖edgeGauge C z‖ + ‖fderiv ℝ (edgeGauge C) z‖ ≤ N ∧
        ‖(edgeGauge C z).inverse‖ +
          ‖fderiv ℝ (fun x ↦ (edgeGauge C x).inverse) z‖ ≤ N := by
  let χ := edgeGaugeCutoff
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub
    (TauCeti.Floer.contDiff_pregluingCutoff.comp (by fun_prop))
  have hχ₀ (t : ℝ) : 0 ≤ χ t := sub_nonneg.mpr (TauCeti.Floer.pregluingCutoff_le_one _)
  have hχ₁ (t : ℝ) : χ t ≤ 1 := sub_le_self _ (TauCeti.Floer.pregluingCutoff_nonneg _)
  have hχ0 : χ 0 = 0 := by simp [χ, edgeGaugeCutoff, TauCeti.Floer.pregluingCutoff_of_le_neg_one]
  have hχ1 : χ 1 = 1 := by norm_num [χ, edgeGaugeCutoff, TauCeti.Floer.pregluingCutoff_of_one_le]
  let A (z : Pt) : Endo := 1 + (1 - χ z.2) • C false z.1 + χ z.2 • C true z.1
  have hA : ContDiff ℝ ∞ A := by
    have hc : ContDiff ℝ ∞ (χ ∘ (Prod.snd : Pt → ℝ)) := hχ.comp contDiff_snd
    exact (contDiff_const.add ((contDiff_const.sub hc).smul ((hC false).comp contDiff_fst))).add
      (hc.smul ((hC true).comp contDiff_fst))
  have hId : ((1 : Endo)).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
  have hIdInv : (1 : Endo).inverse = 1 :=
    ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ V)
  have hIdNorm : ‖(1 : Endo)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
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
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hχ.continuous_deriv (by simp)).continuousOn
  let k := max B 0
  have hk : 0 ≤ k := le_max_right _ _
  have hχd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖deriv χ t‖ ≤ k :=
    (hB t ht).trans (le_max_left _ _)
  have hDA (z : Pt) (hz : z ∈ JainFirst.Floer.closedStrip) : ‖fderiv ℝ A z‖ ≤ K + k := by
    let s := z.1
    let t := z.2
    let D := fderiv ℝ A z
    have hds := ((hA.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have hdt := ((hA.differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have hs : D (1, 0) = (1 - χ t) • deriv (C false) s + χ t • deriv (C true) s := by
      have h := ((hasDerivAt_const s (1 : Endo)).add
        (((hC false).differentiable (by simp) s).hasDerivAt.const_smul (1 - χ t))).add
          (((hC true).differentiable (by simp) s).hasDerivAt.const_smul (χ t))
      simpa only [A, zero_add] using hds.deriv.symm.trans h.deriv
    have ht : D (0, 1) = (-deriv χ t) • C false s + deriv χ t • C true s := by
      have h := (hχ.differentiable (by simp) t).hasDerivAt
      have h' := ((hasDerivAt_const t (1 : Endo)).add
        (((hasDerivAt_const t (1 : ℝ)).sub h).smul_const (C false s))).add
          (h.smul_const (C true s))
      simpa only [A, zero_add, zero_sub] using hdt.deriv.symm.trans h'.deriv
    have hBs : ‖D (1, 0)‖ ≤ K := by
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hχ₁ _)), abs_of_nonneg (hχ₀ _)]
      calc
        _ ≤ (1 - χ t) * K + χ t * K := add_le_add
          (mul_le_mul_of_nonneg_left (hD false s) (sub_nonneg.mpr (hχ₁ _)))
          (mul_le_mul_of_nonneg_left (hD true s) (hχ₀ _))
        _ = _ := by ring
    have hBt : ‖D (0, 1)‖ ≤ k := by
      rw [ht]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_neg]
      calc
        _ ≤ k * (1 / 2) + k * (1 / 2) := by
          apply add_le_add
          all_goals exact mul_le_mul (hχd t hz) (hSmall _ s) (norm_nonneg _) hk
        _ = _ := by ring
    exact (norm_plane_linearMap_le_directions D).trans (add_le_add hBs hBt)
  let N := 2 + 4 * (K + k)
  have hEq : edgeGauge C = A := rfl
  rw [hEq]
  refine ⟨N, by positivity, hA, hInv, ?_, ?_, fun z ↦ ⟨hNear z,hInvNorm z⟩, ?_⟩
  · exact contDiff_iff_contDiffAt.mpr fun z ↦ hA.contDiffAt.clm_inverse (hInv z)
  · intro b s
    cases b <;> simp [A,hχ0,hχ1]
  · intro z hz
    have hAn : ‖A z‖ ≤ 3 / 2 := (norm_le_norm_sub_add (A z) 1).trans (by
      linarith [hNear z,hIdNorm])
    have hBn : ‖fderiv ℝ (fun x ↦ (A x).inverse) z‖ ≤ 4 * (K + k) :=
      (norm_fderiv_clm_inverse_le A z (hA.differentiable (by simp) z) (hInv z)).trans (by
        have hI := hInvNorm z
        have hD₀ := hDA z hz
        have hi : ‖(A z).inverse‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (A z).inverse]
        exact mul_le_mul hi hD₀ (norm_nonneg (fderiv ℝ A z)) (by norm_num))
    exact ⟨by dsimp only [N]; linarith [hDA z hz],
      by dsimp only [N]; linarith [hInvNorm z]⟩


end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
