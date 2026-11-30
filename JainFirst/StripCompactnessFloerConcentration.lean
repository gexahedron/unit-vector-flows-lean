module

public import JainFirst.StripCompactnessConcentration
import all JainFirst.StripCompactnessConcentration

/-!
# Concentration with a source-area term

The graph mean-value estimate for a source-dependent equation contains an additive
source-area term. Hofer normalization makes that term tend to zero. Consequently the
actual, integrable energy density still pays a uniform positive cost at every blow-up
point. No constant density is integrated over the infinite strip.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.StripCompactness

/-- The additive source-area term in a Floer mean-value estimate disappears under
Hofer normalization. The concentration cost is paid by `e`, without adding a constant
to its integral over the source. -/
theorem eventually_area_ge_of_floer_meanValue
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set ℂ} (hS : IsClosed S) (hconv : Convex ℝ S) (huniq : UniqueDiffOn ℝ S)
    {u : ℕ → ℂ → W} (hu : ∀ n, ContDiffOn ℝ 1 (u n) S)
    {e : ℕ → ℂ → ℝ} (he : ∀ n z, z ∈ S → 0 ≤ e n z)
    (hint : ∀ n, IntegrableOn (e n) S)
    {η δ B R : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hB : 0 < B) (hR : 0 < R)
    (hmv : ∀ n, ∀ x ∈ S, ∀ r ∈ Ioo 0 R,
      MapsTo (u n) (ball x r ∩ S) (ball (u n x) η) →
      r ^ 2 + (∫ y in ball x r ∩ S, e n y) < δ →
      r ^ 2 * ‖fderivWithin ℝ (u n) S x‖ ^ 2 ≤
        B * (r ^ 2 + ∫ y in ball x r ∩ S, e n y))
    {z : ℕ → ℂ} {x : ℂ} (hz : ∀ n, z n ∈ S) (hx : x ∈ S)
    (hlim : Tendsto z atTop (𝓝 x))
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (u n) S (z n)‖) atTop atTop)
    (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∀ᶠ n in atTop, min (δ / 2) ((η / 3) ^ 2 / (2 * B)) ≤
      ∫ y in ball x r₀ ∩ S, e n y := by
  obtain ⟨c, ε, T, hc, hε, hc₀, hε₀, hT, _, hnorm⟩ :=
    StableExtraction.exists_normalized_scales_on_closedSource hS
      (ϕ := fun n y ↦ ‖fderivWithin ℝ (u n) S y‖)
      (fun n ↦ ((hu n).continuousOn_fderivWithin huniq le_rfl).norm)
      (fun _ _ _ ↦ norm_nonneg _) hz hx hlim hblow
  let a := η / 3
  have ha : 0 < a := div_pos hη (by norm_num)
  let r (n : ℕ) := a * ε n
  have hr (n : ℕ) : 0 < r n := mul_pos ha (hε n)
  have hr₀lim : Tendsto r atTop (𝓝 0) := by simpa [r] using hε₀.const_mul a
  have hr₂ : Tendsto (fun n ↦ r n ^ 2) atTop (𝓝 0) := by
    simpa using hr₀lim.pow 2
  have hBr₂ : Tendsto (fun n ↦ B * r n ^ 2) atTop (𝓝 0) := by
    simpa using hr₂.const_mul B
  have hsmall : ∀ᶠ n in atTop,
      r n < R ∧ r n < r₀ / 2 ∧ r n ^ 2 < δ / 2 ∧ B * r n ^ 2 < a ^ 2 / 2 := by
    filter_upwards [hr₀lim.eventually (gt_mem_nhds hR),
      hr₀lim.eventually (gt_mem_nhds (half_pos hr₀)),
      hr₂.eventually (gt_mem_nhds (half_pos hδ)),
      hBr₂.eventually (gt_mem_nhds (by positivity : 0 < a ^ 2 / 2))]
      with n hn₁ hn₂ hn₃ hn₄ using ⟨hn₁, hn₂, hn₃, hn₄⟩
  filter_upwards [hnorm, hT.eventually_ge_atTop a, hsmall,
    hc₀.eventually (ball_mem_nhds x (half_pos hr₀))] with n hn hTn hsn hcn
  have hprod : r n * ‖fderivWithin ℝ (u n) S (c n)‖ = a := by
    dsimp [r]
    rw [mul_assoc, hn.1, mul_one]
  have hder (y : ℂ) (hy : y ∈ closedBall (c n) (r n) ∩ S) :
      ‖fderivWithin ℝ (u n) S y‖ ≤ 2 / ε n := by
    apply (le_div_iff₀ (hε n)).2
    rw [mul_comm]
    apply hn.2 y hy.2
    rw [dist_comm]
    exact (mem_closedBall.1 hy.1).trans (by dsimp [r]; nlinarith [hε n])
  have hmaps : MapsTo (u n) (ball (c n) (r n) ∩ S) (ball (u n (c n)) η) := by
    intro y hy
    let Q := closedBall (c n) (r n) ∩ S
    have hQ : Convex ℝ Q := (convex_closedBall _ _).inter hconv
    have hdist : dist (u n y) (u n (c n)) ≤ (2 / ε n) * dist y (c n) := by
      simpa only [dist_eq_norm] using hQ.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := u n) (f' := fderivWithin ℝ (u n) S)
        (fun q (hq : q ∈ Q) ↦ ((hu n).differentiableOn_one q hq.2).hasFDerivWithinAt
          |>.mono inter_subset_right) hder
        ⟨mem_closedBall_self (hr n).le, hc n⟩ ⟨ball_subset_closedBall hy.1, hy.2⟩
    apply mem_ball.2 (hdist.trans_lt _)
    calc
      (2 / ε n) * dist y (c n) ≤ (2 / ε n) * r n :=
        mul_le_mul_of_nonneg_left (mem_ball.1 hy.1).le
          (div_pos (by norm_num) (hε n)).le
      _ = 2 * a := by dsimp [r]; field_simp [(hε n).ne']
      _ < η := by dsimp [a]; linarith
  have hcost : min (δ / 2) (a ^ 2 / (2 * B)) ≤
      ∫ y in ball (c n) (r n) ∩ S, e n y := by
    by_contra! h
    have hE := h.trans_le (min_le_left _ _)
    have hE' := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hB)).1
      (h.trans_le (min_le_right _ _))
    have h := hmv n (c n) (hc n) (r n) ⟨hr n, hsn.1⟩ hmaps (by linarith [hsn.2.2.1])
    rw [← mul_pow, hprod] at h
    nlinarith [hsn.2.2.2]
  apply hcost.trans
  refine setIntegral_mono_set ((hint n).mono_set inter_subset_right)
    (ae_restrict_of_forall_mem (measurableSet_ball.inter hS.measurableSet)
      (fun y hy ↦ he n y hy.2)) (Eventually.of_forall fun y hy ↦ ⟨?_, hy.2⟩)
  apply mem_ball.2
  have ht := dist_triangle y (c n) x
  linarith [mem_ball.1 hy.1, mem_ball.1 hcn, hsn.2.1]

/-- A Floer mean-value estimate with its source-area term gives a single finite
concentration set on the whole strip. Energy escaping along strip ends is allowed. -/
theorem exists_strip_subseq_off_finset_of_floer_meanValue
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set W} (hK : IsCompact K) {u : ℕ → ℂ → W}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) complexStrip)
    (huK : ∀ n, MapsTo (u n) complexStrip K)
    {e : ℕ → ℂ → ℝ} {A η δ B R : ℝ}
    (he : ∀ n z, z ∈ complexStrip → 0 ≤ e n z)
    (hint : ∀ n, IntegrableOn (e n) complexStrip)
    (hA : ∀ n, ∫ z in complexStrip, e n z ≤ A)
    (hη : 0 < η) (hδ : 0 < δ) (hB : 0 < B) (hR : 0 < R)
    (hmv : ∀ n, ∀ x ∈ complexStrip, ∀ r ∈ Ioo 0 R,
      MapsTo (u n) (ball x r ∩ complexStrip) (ball (u n x) η) →
      r ^ 2 + (∫ y in ball x r ∩ complexStrip, e n y) < δ →
      r ^ 2 * ‖fderivWithin ℝ (u n) complexStrip x‖ ^ 2 ≤
        B * (r ^ 2 + ∫ y in ball x r ∩ complexStrip, e n y)) :
    ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → W),
      StrictMono σ ∧ ↑Z ⊆ complexStrip ∧
      Z.card * min (δ / 2) ((η / 3) ^ 2 / (2 * B)) ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        min (δ / 2) ((η / 3) ^ 2 / (2 * B)) ≤
          ∫ y in ball z r ∩ complexStrip, e (σ n) y) ∧
      ContinuousOn v (complexStrip \ ↑Z) ∧ MapsTo v (complexStrip \ ↑Z) K ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (σ n)) v atTop (complexStrip \ ↑Z) ∧
      ∀ C, IsCompact C → C ⊆ complexStrip \ ↑Z →
        ∃ D, ∀ n, ∀ z ∈ C, ‖fderivWithin ℝ (u (σ n)) complexStrip z‖ ≤ D := by
  apply exists_locallyUniformlyOn_subseq_off_finset_of_concentration
    isClosed_complexStrip convex_complexStrip uniqueDiffOn_complexStrip hK hu huK
    (lt_min (half_pos hδ) (div_pos (pow_pos (div_pos hη (by norm_num)) 2)
      (mul_pos (by norm_num) hB))) he hint hA
  intro σ _ z x hz hx hlim hblow r hr
  exact eventually_area_ge_of_floer_meanValue isClosed_complexStrip
    convex_complexStrip uniqueDiffOn_complexStrip (fun n ↦ hu (σ n))
    (fun n ↦ he (σ n)) (fun n ↦ hint (σ n)) hη hδ hB hR
    (fun n ↦ hmv (σ n)) hz hx hlim hblow r hr

end JainFirst.StripCompactness
