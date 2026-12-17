module

public import JainFirst.UniformHigherJetEstimates
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Preservation of the decay rate in the half-strip derivative estimates

For a homogeneous Cauchy–Riemann equation in straightened coordinates, a common
scale in the value and gradient estimates persists to every canonical within
derivative on smaller compact windows. The normalized equation stays uniformly
smooth because its coefficient is obtained by a parameter in the compact unit
interval. The real edge is included.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V4

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {Ω : Opens ℂ} {R : V ≃ₗᵢ[ℝ] V}

private theorem isWeakCauchyRiemannOn_zero_of_contDiffOn {S : Set ℂ} {u : ℂ → V}
    {J : ℂ → V → V →L[ℝ] V} (hS : UniqueDiffOn ℝ S) (hu : ContDiffOn ℝ 1 u S)
    (hCR : ∀ z ∈ interior S, fderivWithin ℝ u S z 1 +
      J z (u z) (fderivWithin ℝ u S z I) = 0) :
    IsWeakCauchyRiemannOn 3 S J 0 u := by
  let D := fderivWithin ℝ u S
  have hD : ContinuousOn D S := hu.continuousOn_fderivWithin hS le_rfl
  have hi : ContDiffOn ℝ 1 u (Opens.interior S) := hu.mono interior_subset
  have hw : HasWeakFDerivOn volume (Opens.interior S) u D := by
    apply hi.hasWeakFDerivOn_fderiv.congr_ae_deriv
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    exact (fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz)).symm
  refine isWeakCauchyRiemannOn_iff.2
    ⟨hu.continuousOn, hu.continuousOn.memLpLoc, D, hw, hD.memLpLoc, ?_⟩
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  exact hCR z hz

omit [FiniteDimensional ℝ V] in
private theorem exists_uniform_scaled_coefficient_bounds
    {J : ℂ → V → V →L[ℝ] V} (hJ : ContDiff ℝ ∞ (fun x : ℂ × V ↦ J x.1 x.2))
    {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1)
    (k : ℕ) (L : Set (ℂ × V)) (hL : IsCompact L) :
    ∃ B : ℝ, ∀ n, ∀ j ≤ k, ∀ x ∈ L,
      ‖iteratedFDeriv ℝ j (fun x : ℂ × V ↦ J x.1 (a n • x.2)) x‖ ≤ B := by
  let A (p : ℝ × (ℂ × V)) := J p.2.1 (p.1 • p.2.2)
  have hA : ContDiff ℝ ∞ A := hJ.comp
    ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.smul (contDiff_snd.comp contDiff_snd)))
  obtain ⟨B, _, hB⟩ := (hA.of_le (m := k) (by simp)).contDiffOn
    |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen
      isOpen_univ (isCompact_Icc.prod hL) (subset_univ _)
  let e := ContinuousLinearMap.inr ℝ ℝ (ℂ × V)
  have he : ‖e‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one _ _ _
  refine ⟨B, fun n j hj x hx ↦ ?_⟩
  let F (p : ℝ × (ℂ × V)) := A ((a n, 0) + p)
  have hF : ContDiff ℝ ∞ F := hA.comp (contDiff_const.add contDiff_id)
  have hcomp : (fun x : ℂ × V ↦ J x.1 (a n • x.2)) = F ∘ e := by
    funext y
    simp only [Function.comp_apply, F, e, A, ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk, add_zero, zero_add]
  have heval : (a n, (0 : ℂ × V)) + e x = (a n, x) := by simp [e]
  rw [hcomp, e.iteratedFDeriv_comp_right hF x (by simp), show
    iteratedFDeriv ℝ j F (e x) = iteratedFDeriv ℝ j A (a n, x) by
      simpa only [F, heval] using
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := A) j (a n, 0) (e x))]
  let D : (ℝ × (ℂ × V)) [×j]→L[ℝ] (V →L[ℝ] V) :=
    iteratedFDeriv ℝ j A (a n, x)
  have hD := ContinuousMultilinearMap.norm_compContinuousLinearMap_le (𝕜 := ℝ)
    D (fun _ : Fin j ↦ e)
  refine hD.trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) he) (norm_nonneg _)).trans
    (by simpa only [mul_one] using hB j hj (a n, x) ⟨ha n, hx⟩)

/-- A common positive scaling of values and first derivatives on fixed straightened
half-plane windows persists to all higher within-derivatives on compact subsets. -/
theorem exists_halfPlane_jets_bound_of_scaled_value_gradient
    (hR : Involutive R) (hΩ : MapsTo (starRingEnd ℂ) Ω Ω)
    {J : ℂ → V → V →L[ℝ] V} (hJ : ContDiff ℝ ∞ (fun x : ℂ × V ↦ J x.1 x.2))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (ha₁ : ∀ n, a n ≤ 1)
    {u : ℕ → ℂ → V}
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}))
    (hCR : ∀ n, ∀ z ∈ interior ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}),
      fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z 1 +
        J z (u n z) (fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z I) = 0)
    (hJ₂ : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}, J z (u n z) * J z (u n z) = -1)
    (huR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → R (u n s) = u n s)
    (hJR : ∀ n, ∀ s : ℝ, (s : ℂ) ∈ Ω → ∀ v, R (J s (u n s) v) = -J s (u n s) (R v))
    {C : ℝ} (hC : ∀ n, ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im},
      ‖u n z‖ ≤ C * a n ∧ ‖fderivWithin ℝ (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ C * a n)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) :
    ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k (u n) ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ B * a n := by
  let S := (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}
  let w (n : ℕ) (z : ℂ) := (a n)⁻¹ • u n z
  let A (n : ℕ) (z : ℂ) (v : V) := J z (a n • v)
  have hS : UniqueDiffOn ℝ S := by
    simpa only [S, inter_comm] using (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hw (n : ℕ) : ContDiffOn ℝ ∞ (w n) S := (hu n).const_smul _
  have hscale (n : ℕ) (z : ℂ) : a n • w n z = u n z := by
    simp [w, smul_smul, ne_of_gt (ha n)]
  have hDw (n : ℕ) {z : ℂ} (hz : z ∈ S) :
      fderivWithin ℝ (w n) S z = (a n)⁻¹ • fderivWithin ℝ (u n) S z :=
    fderivWithin_fun_const_smul (hS z hz) ((hu n z hz).differentiableWithinAt (by simp)) _
  have hW (n : ℕ) : IsWeakCauchyRiemannOn 3 S (A n) 0 (w n) := by
    apply isWeakCauchyRiemannOn_zero_of_contDiffOn hS ((hw n).of_le (by simp))
    intro z hz
    have heq := hCR n z hz
    change fderivWithin ℝ (u n) S z 1 +
      J z (u n z) (fderivWithin ℝ (u n) S z I) = 0 at heq
    simp only [hDw n (interior_subset hz), A, hscale, smul_apply, map_smul,
      ← smul_add, heq, smul_zero]
  have hnorm (n : ℕ) {b : ℝ} (hb : b ≤ C * a n) : (a n)⁻¹ * b ≤ C := by
    calc
      (a n)⁻¹ * b ≤ (a n)⁻¹ * (C * a n) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (ha n).le)
      _ = C := by field_simp [ne_of_gt (ha n)]
  have hWb (n : ℕ) {z : ℂ} (hz : z ∈ S) : w n z ∈ closedBall (0 : V) C := by
    rw [mem_closedBall, dist_zero_right]
    simpa only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha n))] using
      hnorm n (hC n z hz).1
  have hDb (n : ℕ) {z : ℂ} (hz : z ∈ S) : ‖fderivWithin ℝ (w n) S z‖ ≤ C := by
    rw [hDw n hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha n))]
    exact hnorm n (hC n z hz).2
  have hA (n : ℕ) : ContDiff ℝ ∞ (fun x : ℂ × V ↦ A n x.1 x.2) :=
    hJ.comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))
  have hAB := exists_uniform_scaled_coefficient_bounds hJ (fun n ↦ ⟨(ha n).le, ha₁ n⟩)
  have hA₂ (n : ℕ) : ∀ᵐ z ∂volume.restrict S,
      A n z (w n z) * A n z (w n z) = -1 := by
    filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter
      (isClosed_le continuous_const continuous_im).measurableSet)] with z hz
    simpa only [A, hscale] using hJ₂ n z hz
  have hWR (n : ℕ) (s : ℝ) (hs : (s : ℂ) ∈ Ω) : R (w n s) = w n s := by
    simp only [w, map_smul, huR n s hs]
  have hAR (n : ℕ) (s : ℝ) (hs : (s : ℂ) ∈ Ω) (v : V) :
      R (A n s (w n s) v) = -A n s (w n s) (R v) := by
    simpa only [A, hscale] using hJR n s hs v
  intro k
  obtain ⟨B, hB⟩ := exists_uniform_halfPlane_jets_of_gradient_bounds hR hΩ
    (by norm_num : (2 : ℝ≥0∞) < 3) (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)
    hA (fun _ ↦ contDiff_const) hAB
    (fun _ _ _ ↦ ⟨0, fun _ _ _ _ _ ↦ by simp⟩) hA₂ hW hWR hAR
    (fun _ hKS _ ↦ ⟨closedBall 0 C, isCompact_closedBall _ _, fun n _ hz ↦ hWb n (hKS hz)⟩)
    (fun _ hKS _ ↦ ⟨C, fun n _ hz ↦ hDb n (hKS hz)⟩)
    hK hKS k
  refine ⟨max B 0, le_max_right _ _, fun n z hz ↦ ?_⟩
  have he : (fun z ↦ u n z) = a n • w n := funext fun z ↦ (hscale n z).symm
  change ‖iteratedFDerivWithin ℝ k (fun z ↦ u n z) S z‖ ≤ max B 0 * a n
  rw [he, iteratedFDerivWithin_const_smul_apply
    ((hw n z (hKS hz)).of_le (by simp)) hS (hKS hz), norm_smul, Real.norm_eq_abs,
    abs_of_pos (ha n), mul_comm (max B 0)]
  exact mul_le_mul_of_nonneg_left ((hB n z hz).trans (le_max_left _ _)) (ha n).le

end JainFirst.Floer.V4
