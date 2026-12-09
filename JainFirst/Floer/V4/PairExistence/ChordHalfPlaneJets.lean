module

public import JainFirst.StripCompactnessAreaMeanValue
public import JainFirst.Floer.V4.PairExistence.ChordDecayBootstrap
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all JainFirst.Floer.V4.PairExistence.ChordDecayBootstrap

/-!
# Uniform jets on a fixed adapted boundary window

The source-dependent mean-value estimate gives uniform first derivatives
once the window is small and its area tends to zero. The existing half-plane
regularity then gives uniform higher derivatives on a smaller closed window.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

set_option maxHeartbeats 1400000

namespace JainFirst.Floer.V4

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation "H" => boundaryHalfPlane

/-- Compact image, a smooth source-dependent coefficient, and vanishing local
area give uniform higher within-jets up to the real edge of an adapted half-disc. -/
theorem exists_uniform_halfPlane_jets_of_area_tendsto_zero
    {J : ℂ × V → V →L[ℝ] V} {σ : ℂ × V → V →L[ℝ] V →L[ℝ] ℝ}
    {R : V ≃ₗᵢ[ℝ] V} (hinv : Involutive R) (hJ : ContDiff ℝ ∞ J)
    {b : ℝ} (hb : 0 < b) {K : Set V} (hK : IsCompact K)
    (hσ : ContinuousOn σ (closedBall (0 : ℂ) b ×ˢ K))
    (htame : ∀ p ∈ closedBall (0 : ℂ) b ×ˢ K, ∀ v ≠ 0, 0 < σ p v (J p v))
    (hJ₂ : ∀ z ∈ closedBall (0 : ℂ) b, ∀ v ∈ K, ∀ w, J (z, v) (J (z, v) w) = -w)
    (hJR : ∀ z : ℝ, ∀ v : V, R v = v → ∀ w, R (J (z, v) w) = -J (z, v) (R w))
    {u : ℕ → ℂ → V} (hu : ∀ n, ContDiffOn ℝ ∞ (u n) (H ∩ ball (0 : ℂ) b))
    (huK : ∀ n, MapsTo (u n) (H ∩ ball (0 : ℂ) b) K)
    (huR : ∀ n, ∀ z : ℝ, (z : ℂ) ∈ ball (0 : ℂ) b → R (u n z) = u n z)
    (hCR : ∀ n, ∀ z ∈ H ∩ ball (0 : ℂ) b,
      fderivWithin ℝ (u n) H z I = J (z, u n z) (fderivWithin ℝ (u n) H z 1))
    (he : ∀ n, IntegrableOn
      (fun z ↦ σ (z, u n z) (fderivWithin ℝ (u n) H z 1)
        (J (z, u n z) (fderivWithin ℝ (u n) H z 1))) (H ∩ ball (0 : ℂ) b))
    (hE : Tendsto (fun n ↦ ∫ z in H ∩ ball (0 : ℂ) b,
      σ (z, u n z) (fderivWithin ℝ (u n) H z 1)
        (J (z, u n z) (fderivWithin ℝ (u n) H z 1))) atTop (𝓝 0)) :
    ∃ r > 0, ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ z ∈ H ∩ closedBall (0 : ℂ) r,
      ‖iteratedFDerivWithin ℝ k (u n) H z‖ ≤ B := by
  let L : Submodule ℝ V := LinearMap.eqLocus (R : V →ₗ[ℝ] V) LinearMap.id
  have hL (v : V) : v ∈ L ↔ R v = v := Iff.rfl
  have hJL (p : ℂ × V) (_ : p ∈ (univ : Set (ℂ × V))) (hp₀ : p.1.im = 0)
      (hpL : p.2 ∈ L) (v : V) (hv : v ∈ L) (w : V) (hw : w ∈ L) :
      ⟪v, J p w⟫_ℝ = 0 := by
    have hp : ((p.1.re : ℝ) : ℂ) = p.1 := Complex.ext (by simp) (by simpa using hp₀.symm)
    have hrw : R (J p w) = -J p w := by
      simpa only [hp, (hL w).1 hw] using hJR p.1.re p.2 ((hL p.2).1 hpL) w
    have h := R.inner_map_map v (J p w)
    rw [(hL v).1 hv, hrw, inner_neg_right] at h
    exact self_eq_neg.1 h.symm
  obtain ⟨δ, hδ, C, hC, hmean⟩ :=
    StripCompactness.exists_boundary_area_meanValue_of_source_dependent
      isOpen_univ ((hJ.of_le (by simp)).contDiffOn) (isCompact_closedBall _ _) hK
      (subset_univ _) hσ htame hJ₂ hJL
  obtain ⟨r, hr, hrb, hrδ⟩ : ∃ r > (0 : ℝ), r < b ∧ r ^ 2 < δ / 2 := by
    obtain ⟨r, hr, hsmall⟩ := Metric.eventually_nhds_iff_ball.1
      (((continuous_id.pow 2).continuousAt (x := (0 : ℝ))).eventually (gt_mem_nhds
        (show (0 : ℝ) ^ 2 < δ / 2 by simpa using half_pos hδ)))
    let r' := min r b / 2
    have hr' : 0 < r' := half_pos (lt_min hr hb)
    have hr'r : r' < r := (half_lt_self (lt_min hr hb)).trans_le (min_le_left _ _)
    have hr'b : r' < b := (half_lt_self (lt_min hr hb)).trans_le (min_le_right _ _)
    refine ⟨r', hr', hr'b, hsmall _ ?_⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr'.le]
    exact hr'r
  let e (n : ℕ) (z : ℂ) := σ (z, u n z) (fderivWithin ℝ (u n) H z 1)
    (J (z, u n z) (fderivWithin ℝ (u n) H z 1))
  have hsub : H ∩ ball (0 : ℂ) r ⊆ H ∩ ball (0 : ℂ) b :=
    inter_subset_inter_right _ (ball_subset_ball hrb.le)
  have hen (n : ℕ) (z : ℂ) (hz : z ∈ H ∩ ball (0 : ℂ) b) : 0 ≤ e n z := by
    by_cases hd : fderivWithin ℝ (u n) H z 1 = 0
    · simp [e, hd]
    · exact (htame (z, u n z) ⟨ball_subset_closedBall hz.2, huK n hz⟩ _ hd).le
  have he' (n : ℕ) :
      (∫ z in H ∩ ball (0 : ℂ) r, e n z) ≤ ∫ z in H ∩ ball (0 : ℂ) b, e n z :=
    setIntegral_mono_set (he n) (ae_restrict_of_forall_mem
      ((isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_ball)
      (hen n)) (Filter.Eventually.of_forall hsub)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hE.eventually (gt_mem_nhds (half_pos hδ)))
  let B := Real.sqrt (C * δ / (r / 4) ^ 2)
  have hB (n : ℕ) (hn : N ≤ n) (z : ℂ)
      (hz : z ∈ H ∩ closedBall (0 : ℂ) (r / 2)) :
      ‖fderivWithin ℝ (u n) H z‖ ≤ B := by
    have hballs : ball z (r / 4) ⊆ ball (0 : ℂ) r := by
      intro w hw
      exact mem_ball.2 (lt_of_le_of_lt (dist_triangle w z 0) (by
        linarith [mem_ball.1 hw, mem_closedBall.1 hz.2]))
    have hle := hmean (u := u n) (x := 0) (z := z) (r := r) (R := b) (ρ := r / 4)
      (by simp) hz.1 hr (by positivity) hrb hballs ((hu n).of_le (by norm_num))
      (fun z hz ↦ hCR n z (hsub hz))
      (fun z hz hz₀ ↦ (hL (u n z)).2 (by
        have hzeq : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simpa using hz₀.symm)
        have hzs : ((z.re : ℝ) : ℂ) ∈ ball 0 b := hzeq.symm ▸ ball_subset_ball hrb.le hz
        simpa only [hzeq] using huR n z.re hzs))
      (fun z hz ↦ ⟨ball_subset_closedBall (hsub hz).2, huK n (hsub hz)⟩)
      ((he n).mono_set hsub) (by linarith [he' n, hN n hn])
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (by positivity)]
    exact (le_div_iff₀ (by positivity : 0 < (r / 4) ^ 2)).2
      (by rw [mul_comm]; exact hle.trans (mul_le_mul_of_nonneg_left
        (by linarith [he' n, hN n hn]) hC.le))
  let Ω : Opens ℂ := ⟨ball (0 : ℂ) (r / 2), isOpen_ball⟩
  let S := (Ω : Set ℂ) ∩ H
  let g (n : ℕ) := u (n + N)
  have hΩ : MapsTo (starRingEnd ℂ) Ω Ω := by
    intro z hz
    simpa only [Ω, Opens.coe_mk, mem_ball_zero_iff, RCLike.norm_conj] using hz
  have hSU : S ⊆ H ∩ ball (0 : ℂ) b := fun z hz ↦ ⟨hz.2,
    ball_subset_ball ((half_le_self hr.le).trans hrb.le) hz.1⟩
  have huniq : UniqueDiffOn ℝ S := by
    rw [show S = H ∩ (Ω : Set ℂ) from inter_comm _ _]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hD (n : ℕ) (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ (g n) S z = fderivWithin ℝ (g n) H z := by
    rw [show S = H ∩ (Ω : Set ℂ) from inter_comm _ _, fderivWithin_inter
      (Ω.isOpen.mem_nhds hz.1)]
  have hw (n : ℕ) : IsWeakCauchyRiemannOn 3 S (fun z v ↦ J (z, v)) 0 (g n) := by
    apply isWeakCauchyRiemannOn_zero_of_contDiffOn huniq (((hu _).mono hSU).of_le (by simp))
    intro z hz
    have hs : z ∈ S := interior_subset hz
    rw [hD n z hs, hCR _ z (hSU hs),
      hJ₂ z (ball_subset_closedBall (hSU hs).2) (g n z) (huK _ (hSU hs))]
    exact add_neg_cancel _
  have hJs (n : ℕ) : ∀ᵐ z ∂volume.restrict S,
      J (z, g n z) * J (z, g n z) = -1 := by
    filter_upwards [ae_restrict_mem (Ω.isOpen.measurableSet.inter
      (isClosed_le continuous_const continuous_im).measurableSet)] with z hz
    exact ContinuousLinearMap.ext fun v ↦ hJ₂ z (ball_subset_closedBall (hSU hz).2)
      (g n z) (huK _ (hSU hz)) v
  have hKs : H ∩ closedBall (0 : ℂ) (r / 4) ⊆ S := fun z hz ↦
    ⟨closedBall_subset_ball (by linarith) hz.2, hz.1⟩
  have hKc : IsCompact (H ∩ closedBall (0 : ℂ) (r / 4)) :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_im)
  obtain hjets := exists_uniform_halfPlane_jets_of_gradient_bounds (u := g)
    hinv hΩ (by norm_num : (2 : ℝ≥0∞) < 3) (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)
    (J := fun _ z v ↦ J (z, v)) (η := fun _ _ _ ↦ (0 : V))
    (fun _ ↦ hJ) (fun _ ↦ contDiff_const)
    (fun k L hLc ↦ by
      obtain ⟨Q, _, hQ⟩ := (hJ.of_le (m := k) (by simp)).contDiffOn
        |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_univ hLc (subset_univ _)
      exact ⟨Q, fun _ ↦ hQ⟩)
    (fun _ _ _ ↦ ⟨0, fun _ _ _ _ _ ↦ by simp⟩) hJs hw
    (fun n z hz ↦ huR _ z (ball_subset_ball ((half_le_self hr.le).trans hrb.le) hz))
    (fun n z hz v ↦ hJR z (g n z) (huR _ z
      (ball_subset_ball ((half_le_self hr.le).trans hrb.le) hz)) v)
    (fun _ hsub _ ↦ ⟨K, hK, fun n z hz ↦ huK _ (hSU (hsub hz))⟩)
    (fun _ hsub _ ↦ ⟨B, fun n z hz ↦ by
      change ‖fderivWithin ℝ (g n) S z‖ ≤ B
      rw [hD n z (hsub hz)]
      exact hB _ (Nat.le_add_left _ _) z ⟨(hsub hz).2, ball_subset_closedBall (hsub hz).1⟩⟩)
    hKc hKs
  refine ⟨r / 4, by positivity, fun k ↦ ?_⟩
  obtain ⟨D, hD'⟩ := hjets k
  exact ⟨D, eventually_atTop.2 ⟨N, fun n hn z hz ↦ by
    have h := hD' (n - N) z hz
    have heq : S =ᶠ[𝓝 z] H := by
      filter_upwards [Ω.isOpen.mem_nhds (hKs hz).1] with w hw
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw, h⟩⟩
    change ‖iteratedFDerivWithin ℝ k (g (n - N)) S z‖ ≤ D at h
    simpa only [g, Nat.sub_add_cancel hn, iteratedFDerivWithin_congr_set heq] using h⟩⟩

end JainFirst.Floer.V4
