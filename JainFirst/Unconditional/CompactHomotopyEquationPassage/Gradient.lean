module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Concentration
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.Values
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactGradient

/-!
# Compactness in varying translated strip coordinates

Only a common small-energy bound is used here. On any compact set
avoiding the concentration points the estimate bounds the embedded
derivative uniformly, including the finite initial segment.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold NNReal Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open Floer Extraction.SmallEnergy ContinuationEndWindowPassage
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

omit [MetricSpace M] in
theorem varying_gradient_subwindow
    {i : M → Y} {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (w : ℕ → R2 → M) (d : ℕ → R2 → ℝ)
    (hIntD : ∀ n, IntegrableOn (d n) closedStrip)
    (hPosD : ∀ n, ∀ z ∈ openStrip, 0 ≤ d n z)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, d n q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, d n q))
    {z₀ : R2} {r : ℝ} (hr : 0 < r)
    (hEn : ∀ᶠ n in atTop, (∫ q in W z₀ r, d n q) < δ / 2) :
    ∃ B ≥ 0, ∀ᶠ n in atTop, ∀ z ∈ W z₀ (r / 2),
      ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ≤ B := by
  let ρ := min (r / 4) (min (1 / 4) (δ / 4))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hρ4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρsq : ρ ^ 2 < δ / 2 := by
    have : ρ ^ 2 ≤ (1 / 4) * (δ / 4) := by
      rw [sq]; exact mul_le_mul hρ4 hρδ hρ.le (by norm_num)
    linarith
  refine ⟨C * δ / ρ ^ 2 + 1, by positivity, ?_⟩
  filter_upwards [hEn] with n hn z hz
  let e := d n
  have hSub : ball z ρ ⊆ ball z₀ r := by
    intro q hq
    have hq' := mem_ball.1 hq
    have hz' := mem_ball.1 hz.1
    exact mem_ball.2 ((dist_triangle q z z₀).trans_lt (by linarith))
  have hWSub : W z ρ ⊆ W z₀ r := inter_subset_inter_left _ hSub
  have hMeas (x : R2) (R : ℝ) : MeasurableSet (W x R) :=
    measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hInt : IntegrableOn e (W z₀ r) :=
    (hIntD n).mono_set inter_subset_right
  have hPos : 0 ≤ᵐ[volume.restrict (W z₀ r)] e := by
    apply (ae_restrict_iff' (hMeas z₀ r)).2
    filter_upwards [closedStrip_ae_le_openStrip (S := W z₀ r) inter_subset_right] with q hq hqW
    exact hPosD n q (hq hqW)
  have hEle : (∫ q in W z ρ, e q) ≤ ∫ q in W z₀ r, e q :=
    setIntegral_mono_set hInt hPos (Eventually.of_forall hWSub)
  have hEδ : ρ ^ 2 + ∫ q in W z ρ, e q < δ := by linarith
  have h := hEstimate n hz.2 hρ hρ4 hEδ
  set b := ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖
  have hCm := mul_le_mul_of_nonneg_left hEδ.le hC
  have hd : b ^ 2 ≤ C * δ / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hd' : b ≤ b ^ 2 + 1 := by nlinarith [sq_nonneg (b - 1 / 2)]
  linarith

theorem varying_gradient_compact
    {i : M → Y} (hi : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (w : ℕ → R2 → M) (d : ℕ → R2 → ℝ)
    (hIntD : ∀ n, IntegrableOn (d n) closedStrip)
    (hPosD : ∀ n, ∀ z ∈ openStrip, 0 ≤ d n z)
    (hw : ∀ n, ContMDiffOn 𝓘(ℝ, R2) I ∞ (w n) closedStrip)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, d n q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, d n q))
    {Q : Set R2} (hQ : IsCompact Q) (hQS : Q ⊆ closedStrip)
    (hEn : ∀ z ∈ Q, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in W z r, d n q) < δ / 2) :
    ∃ B, ∀ n, ∀ z ∈ Q, ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ≤ B := by
  classical
  have hlocal (z : Q) : ∃ r > 0, ∃ B ≥ 0, ∀ᶠ n in atTop, ∀ y ∈ W z.1 r,
      ‖fderivWithin ℝ (i ∘ w n) closedStrip y‖ ≤ B := by
    obtain ⟨r, hr, hR⟩ := hEn z z.2
    exact ⟨r / 2, half_pos hr, varying_gradient_subwindow hδ hC w d hIntD hPosD hEstimate hr hR⟩
  choose r hr B hB hL using hlocal
  obtain ⟨s, hs⟩ := hQ.elim_finite_subcover (fun q : Q ↦ ball q.1 (r q))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.2 ⟨⟨z,hz⟩,mem_ball_self (hr ⟨z,hz⟩)⟩)
  obtain ⟨b, hb, hbB⟩ := exists_nonneg_ge_of_finset s B
  have hAll : ∀ᶠ n in atTop, ∀ z ∈ Q,
      ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ≤ b := by
    filter_upwards [(Finset.eventually_all s).2 (fun q _ ↦ hL q)] with n hn z hz
    obtain ⟨q,hq,hzq⟩ := mem_iUnion₂.1 (hs hz)
    exact (hn q hq z ⟨hzq,hQS hz⟩).trans (hbB _ hq)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hAll
  have hEarly (n : Fin N) : ∃ A, ∀ z ∈ Q,
      ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ≤ A := by
    have hc : ContDiffOn ℝ 1 (i ∘ w n) closedStrip :=
      contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn ((hw n).of_le (by simp)))
    exact hQ.exists_bound_of_continuousOn
      ((hc.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl).mono hQS)
  choose A hA using hEarly
  obtain ⟨a, ha, haA⟩ := exists_nonneg_ge_of_finset (Finset.univ : Finset (Fin N)) A
  refine ⟨max a b, fun n z hz ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn z hz).trans (le_max_right _ _)
  · let i : Fin N := ⟨n,lt_of_not_ge hn⟩
    exact (hA i z hz).trans ((haA i (Finset.mem_univ _)).trans (le_max_left _ _))

theorem varying_values {i : M → Y} (hi : Isometry i)
    (hiSmooth : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {K : Set M} (hK : IsCompact K) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (w : ℕ → R2 → M) (d : ℕ → R2 → ℝ)
    (hIntD : ∀ n, IntegrableOn (d n) closedStrip)
    (hPosD : ∀ n, ∀ z ∈ openStrip, 0 ≤ d n z)
    (hw : ∀ n, ContMDiffOn 𝓘(ℝ, R2) I ∞ (w n) closedStrip)
    (hConf : ∀ n, MapsTo (w n) closedStrip K)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in W z r, d n q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ w n) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in W z r, d n q))
    (Z : Finset R2)
    (hEn : ∀ z ∈ closedStrip \ (Z : Set R2), ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in W z r, d n q) < δ / 2) :
    ∃ (σ : ℕ → ℕ) (v : R2 → M), StrictMono σ ∧
      ContinuousOn v (closedStrip \ (Z : Set R2)) ∧
      MapsTo v (closedStrip \ (Z : Set R2)) K ∧
      TendstoLocallyUniformlyOn (fun n ↦ w (σ n))
        v atTop (closedStrip \ (Z : Set R2)) := by
  classical
  let f : ℕ → R2 → M := fun n ↦ w n
  let S : Set R2 := closedStrip \ (Z : Set R2)
  have hc : ∀ n, ContinuousOn (i ∘ f n) closedStrip := fun n ↦
    hi.continuous.comp_continuousOn (hw n).continuousOn
  have hcK : ∀ n, MapsTo (i ∘ f n) closedStrip (i '' K) := fun n z hz ↦
    ⟨f n z, hConf n hz, rfl⟩
  have hLip : ∀ z ∈ S, ∃ r > (0 : ℝ), ∃ L : ℝ≥0, ∀ᶠ n in atTop,
      LipschitzOnWith L (i ∘ f n) (S ∩ ball z r) := by
    intro z hz
    obtain ⟨r, hr, hR⟩ := hEn z hz
    obtain ⟨B, hB, hDer⟩ := varying_gradient_subwindow hδ hC w d hIntD hPosD hEstimate hr hR
    refine ⟨r / 2, half_pos hr, ⟨B, hB⟩, ?_⟩
    filter_upwards [hDer] with n hn
    have hs : DifferentiableOn ℝ (i ∘ f n) closedStrip := by
      exact (contMDiffOn_iff_contDiffOn.1
        (hiSmooth.comp_contMDiffOn ((hw n).of_le (by simp)))).differentiableOn
        one_ne_zero
    have hL : LipschitzOnWith ⟨B, hB⟩ (i ∘ f n) (W z (r / 2)) :=
      (convex_ball z (r / 2)).inter convex_closedStrip |>.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun q hq ↦ ((hs q hq.2).hasFDerivWithinAt).mono inter_subset_right)
        (fun q hq ↦ hn q hq)
    exact hL.mono (fun q hq ↦ ⟨hq.2, hq.1.1⟩)
  obtain ⟨σ, g, hσ, hg, hgK, hconv⟩ :=
    exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz (S := closedStrip)
      (isClosed_Icc.preimage continuous_snd : IsClosed closedStrip) Z
      (hK.image hi.continuous) hc hcK hLip
  have hrange (z : R2) (hz : z ∈ S) : ∃ y : M, y ∈ K ∧ i y = g z := hgK hz
  let v : R2 → M := fun z ↦ if hz : z ∈ S then (hrange z hz).choose else f 0 z
  have hvK (z : R2) (hz : z ∈ S) : v z ∈ K := by
    simpa [v, hz] using (hrange z hz).choose_spec.1
  have hv (z : R2) (hz : z ∈ S) : i (v z) = g z := by
    simpa [v, hz] using (hrange z hz).choose_spec.2
  have hVconv : TendstoLocallyUniformlyOn (fun n ↦ f (σ n)) v atTop S := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hconv ⊢
    intro ε hε z hz
    obtain ⟨b, hb, hB⟩ := hconv ε hε z hz
    refine ⟨b ∩ S, inter_mem hb self_mem_nhdsWithin, ?_⟩
    filter_upwards [hB] with n hn y hy
    rw [← hi.dist_eq, hv y hy.2]
    exact hn y hy.1
  exact ⟨σ, v, hσ, hVconv.continuousOn
    (Eventually.of_forall fun n ↦ (hw (σ n)).continuousOn.mono sdiff_subset).frequently,
    hvK, hVconv⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage
