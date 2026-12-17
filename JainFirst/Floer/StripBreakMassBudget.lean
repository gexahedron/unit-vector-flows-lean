module

public import JainFirst.Floer.HamiltonianBreakNeckCloseness
public import JainFirst.StripBubble2Native
public import JainFirst.StripBubbleAccounting
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import all JainFirst.StripBubble2Separation

/-!
# The exact original energy budget of a two-level strip break

The mass outside two disjoint retained bodies is computed in the original
complex strip source. If the total energy and the retained body masses have
exactly the two limiting level energies, the residual mass vanishes. This
accounting is separate from extracting such bodies from a moduli end.
-/

@[expose] public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

/-- The accounting body stays two source units inside its comparison window. -/
def twoLevelAccountingBody (a R : ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo (a - R + 2) (a + R - 2)}

theorem measurableSet_twoLevelAccountingBody (a R : ℝ) :
    MeasurableSet (twoLevelAccountingBody a R) :=
  (isOpen_Ioo.preimage Complex.continuous_re).measurableSet

/-- A radius-two footprint at any of the three complementary necks avoids
both buffered accounting bodies. In particular no tail mass has been silently
discarded at their boundaries. -/
theorem twoLevelNeckWindow_subset_accountingBody_compl {a b R s : ℝ}
    (hR : 0 ≤ R) (horder : a + R ≤ b - R)
    (hs : s ∈ V4.twoLevelRealNeckSet a b R) :
    StripCompactness.affineFootprint (s : ℂ) 1
      (StripCompactness.complexStrip ∩ closedBall 0 2) ⊆
        (twoLevelAccountingBody a R ∪ twoLevelAccountingBody b R)ᶜ := by
  rw [StripCompactness.affineFootprint]
  rintro z ⟨q, hq, rfl⟩
  have hqbound : |q.re| ≤ 2 := q.abs_re_le_norm.trans (mem_closedBall_zero_iff.1 hq.2)
  have hlow : -2 ≤ q.re := by linarith only [neg_abs_le q.re, hqbound]
  have hhigh : q.re ≤ 2 := (le_abs_self q.re).trans hqbound
  have hab : a ≤ b := by linarith
  have hread : ((s : ℂ) + (1 : ℝ) • q).re = s + q.re := by simp
  rw [Set.mem_compl_iff, Set.mem_union]
  push Not
  simp only [twoLevelAccountingBody, mem_ofPred_eq, mem_Ioo, hread]
  rcases hs with (hs | hs) | hs
  · change s ≤ a - R at hs
    constructor <;> rintro ⟨h, _⟩ <;> linarith
  · change a + R ≤ s ∧ s ≤ b - R at hs
    constructor
    · rintro ⟨_, h⟩
      linarith only [hs.1, hlow, h]
    · rintro ⟨h, _⟩
      linarith only [hs.2, hhigh, h]
  · change b + R ≤ s at hs
    constructor <;> rintro ⟨_, h⟩ <;> linarith

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord D L₀ L₁} {p : Filter X}

/-- The buffered closed-source bodies exhaust the genuine energy of any
native strip as their radius tends to infinity. The original density is used,
including its zero extension outside the complex strip. -/
theorem Strip.tendsto_accountingBody_energy [p.IsCountablyGenerated] (u : Strip D input output)
    {R : X → ℝ} (hR : Tendsto R p atTop) :
    Tendsto (fun n ↦ ∫ z in twoLevelAccountingBody 0 (R n), u.complexDensity z)
      p (𝓝 u.energy) := by
  let B (n : X) := twoLevelAccountingBody 0 (R n)
  have hB (n : X) : MeasurableSet (B n) := measurableSet_twoLevelAccountingBody _ _
  have hpoint : ∀ᵐ z : ℂ, Tendsto (fun n ↦ (B n).indicator u.complexDensity z)
      p (𝓝 (u.complexDensity z)) := by
    apply Eventually.of_forall
    intro z
    have hmem : ∀ᶠ n in p, z ∈ B n := by
      filter_upwards [hR.eventually (eventually_gt_atTop (|z.re| + 2))] with n hn
      constructor <;> linarith only [hn, neg_abs_le z.re, le_abs_self z.re]
    exact tendsto_const_nhds.congr' (hmem.mono fun n hn ↦
      (indicator_of_mem hn u.complexDensity).symm)
  have hnorm (n : X) : ∀ᵐ z, ‖(B n).indicator u.complexDensity z‖ ≤ ‖u.complexDensity z‖ :=
    Eventually.of_forall fun z ↦ by
      by_cases hz : z ∈ B n <;> simp [hz]
  have ht := tendsto_integral_filter_of_dominated_convergence (fun z : ℂ ↦ ‖u.complexDensity z‖)
    (Eventually.of_forall fun n ↦ (u.integrable_complexDensity.indicator (hB n)).aestronglyMeasurable)
    (Eventually.of_forall hnorm) u.integrable_complexDensity.norm hpoint
  simpa only [integral_indicator (hB _), u.integral_complexDensity] using ht

/-- The actual mass outside two disjoint measurable bodies is their exact
complement in the native geometric energy, not an independently supplied
nonnegative remainder. -/
theorem Strip.mass_compl_two_bodies (w : Strip D input output)
    {B₁ B₂ : Set ℂ} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hdisj : Disjoint B₁ B₂) :
    (∫ z in (B₁ ∪ B₂)ᶜ, w.complexDensity z) =
      w.energy - (∫ z in B₁, w.complexDensity z) - (∫ z in B₂, w.complexDensity z) := by
  have h := integral_add_compl (hB₁.union hB₂) w.integrable_complexDensity
  rw [setIntegral_union hdisj hB₂ w.integrable_complexDensity.integrableOn
    w.integrable_complexDensity.integrableOn, w.integral_complexDensity] at h
  linarith only [h]

/-- Exact limiting body masses and the total native energy determine the
vanishing residual mass. No neck-energy or coefficient identity is assumed. -/
theorem Strip.tendsto_mass_compl_two_bodies (w : X → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (B₁ B₂ : X → Set ℂ) (hB₁ : ∀ n, MeasurableSet (B₁ n)) (hB₂ : ∀ n, MeasurableSet (B₂ n))
    (hdisj : ∀ᶠ n in p, Disjoint (B₁ n) (B₂ n))
    (hE : Tendsto (fun n ↦ (w n).energy) p (𝓝 (u.energy + v.energy)))
    (h₁ : Tendsto (fun n ↦ ∫ z in B₁ n, (w n).complexDensity z) p (𝓝 u.energy))
    (h₂ : Tendsto (fun n ↦ ∫ z in B₂ n, (w n).complexDensity z) p (𝓝 v.energy)) :
    Tendsto (fun n ↦ ∫ z in (B₁ n ∪ B₂ n)ᶜ, (w n).complexDensity z) p (𝓝 0) := by
  have h := (hE.sub h₁).sub h₂
  simp only [add_sub_cancel_left, sub_self] at h
  exact h.congr' (hdisj.mono fun n hn ↦
    ((w n).mass_compl_two_bodies (hB₁ n) (hB₂ n) hn).symm)

/-- Vanishing original residual mass bounds every moving radius-two window
contained in that residual set, uniformly in its center. -/
theorem Strip.local_mass_small_of_residual_mass (w : X → Strip D input output)
    {W : X → Set ℂ} {core : X → Set ℝ}
    (hW : ∀ᶠ n in p, ∀ s ∈ core n,
      StripCompactness.affineFootprint (s : ℂ) 1
        (StripCompactness.complexStrip ∩ Metric.closedBall 0 2) ⊆ W n)
    (hMass : Tendsto (fun n ↦ ∫ z in W n, (w n).complexDensity z) p (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in p, ∀ s ∈ core n,
      (∫ z in StripCompactness.affineFootprint (s : ℂ) 1
        (StripCompactness.complexStrip ∩ Metric.closedBall 0 2),
        (w n).complexDensity z) < ε := by
  intro ε hε
  filter_upwards [hMass.eventually (gt_mem_nhds hε), hW] with n hn hWn s hs
  refine lt_of_le_of_lt ?_ hn
  exact setIntegral_mono_set (w n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (w n).complexDensity_nonneg) (Eventually.of_forall (hWn s hs))

/-- The buffered original bodies recover both level energies and exhaust the
limiting total energy. Consequently every local window on the three necks
has vanishing original mass; its containment is proved geometrically. -/
theorem Strip.local_neck_mass_small_of_two_level_energy (w : X → Strip D input output)
    (u : Strip D middle output) (v : Strip D input middle)
    (a b R : X → ℝ) (hR : Tendsto R p atTop)
    (horder : ∀ᶠ n in p, a n + R n ≤ b n - R n)
    (hE : Tendsto (fun n ↦ (w n).energy) p (𝓝 (u.energy + v.energy)))
    (h₁ : Tendsto (fun n ↦ ∫ z in twoLevelAccountingBody (a n) (R n),
      (w n).complexDensity z) p (𝓝 u.energy))
    (h₂ : Tendsto (fun n ↦ ∫ z in twoLevelAccountingBody (b n) (R n),
      (w n).complexDensity z) p (𝓝 v.energy)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in p,
      ∀ s ∈ V4.twoLevelRealNeckSet (a n) (b n) (R n),
        (∫ z in StripCompactness.affineFootprint (s : ℂ) 1
          (StripCompactness.complexStrip ∩ closedBall 0 2), (w n).complexDensity z) < ε := by
  have hdisj : ∀ᶠ n in p, Disjoint
      (twoLevelAccountingBody (a n) (R n)) (twoLevelAccountingBody (b n) (R n)) := by
    filter_upwards [horder] with n hn
    apply Set.disjoint_left.2
    intro z hz₁ hz₂
    have h₁ : z.re < a n + R n - 2 := hz₁.2
    have h₂ : b n - R n + 2 < z.re := hz₂.1
    linarith only [h₁, h₂, hn]
  have hMass := Strip.tendsto_mass_compl_two_bodies w u v
    (fun n ↦ twoLevelAccountingBody (a n) (R n))
    (fun n ↦ twoLevelAccountingBody (b n) (R n))
    (fun n ↦ measurableSet_twoLevelAccountingBody _ _)
    (fun n ↦ measurableSet_twoLevelAccountingBody _ _) hdisj hE h₁ h₂
  apply Strip.local_mass_small_of_residual_mass w ?_ hMass
  filter_upwards [horder, hR.eventually (eventually_ge_atTop 0)] with n hn hRn s hs
  exact twoLevelNeckWindow_subset_accountingBody_compl hRn hn hs

/-- Simultaneous diagonal selection of genuinely growing comparison windows
and retained masses, from ordinary compact-window convergence. -/
theorem exists_growing_two_level_body_windows
    {M T : Type} [MetricSpace M]
    (w : ℕ → ℝ → T → M) (u v : ℝ → T → M)
    (a b : ℕ → ℝ)
    (mass₁ mass₂ : ℝ → ℕ → ℝ) (limit₁ limit₂ : ℝ → ℝ) (E₁ E₂ : ℝ)
    (hsep : Tendsto (fun n ↦ b n - a n) atTop atTop)
    (hBodyL : ∀ C ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-C) C, ∀ t, dist (w n (s + a n) t) (u s t) < ε)
    (hBodyR : ∀ C ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-C) C, ∀ t, dist (w n (s + b n) t) (v s t) < ε)
    (hm₁ : ∀ C, Tendsto (mass₁ C) atTop (𝓝 (limit₁ C)))
    (hm₂ : ∀ C, Tendsto (mass₂ C) atTop (𝓝 (limit₂ C)))
    (hlim₁ : Tendsto limit₁ atTop (𝓝 E₁))
    (hlim₂ : Tendsto limit₂ atTop (𝓝 E₂)) :
    ∃ (σ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono σ ∧ Tendsto R atTop atTop ∧
      (∀ n, a (σ n) + R n ≤ b (σ n) - R n) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t,
        dist (w (σ n) (s + a (σ n)) t) (u s t) < ε) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t,
        dist (w (σ n) (s + b (σ n)) t) (v s t) < ε) ∧
      Tendsto (fun n ↦ mass₁ (R n) (σ n)) atTop (𝓝 E₁) ∧
      Tendsto (fun n ↦ mass₂ (R n) (σ n)) atTop (𝓝 E₂) := by
  let R (n : ℕ) : ℝ := (n : ℝ) + 4
  have hR : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₀ : Tendsto ε atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hAt (k : ℕ) : ∀ᶠ n in atTop,
      a n + R k ≤ b n - R k ∧
      (∀ s ∈ Icc (-R k) (R k), ∀ t, dist (w n (s + a n) t) (u s t) < ε k) ∧
      (∀ s ∈ Icc (-R k) (R k), ∀ t, dist (w n (s + b n) t) (v s t) < ε k) ∧
      dist (mass₁ (R k) n) (limit₁ (R k)) < ε k ∧
      dist (mass₂ (R k) n) (limit₂ (R k)) < ε k := by
    filter_upwards [hsep.eventually (eventually_ge_atTop (2 * R k)),
      hBodyL (R k) (ε k) (hε k), hBodyR (R k) (ε k) (hε k),
      Metric.tendsto_nhds.1 (hm₁ (R k)) (ε k) (hε k),
      Metric.tendsto_nhds.1 (hm₂ (R k)) (ε k) (hε k)] with n hn hL hR h₁ h₂
    exact ⟨by linarith only [hn], hL, hR, h₁, h₂⟩
  choose C hC using fun k ↦ eventually_atTop.1 (hAt k)
  let σ : ℕ → ℕ := Nat.rec (C 0) (fun k n ↦ max (C (k + 1)) (n + 1))
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (le_max_right _ _)
  have hσC (k : ℕ) : C k ≤ σ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  refine ⟨σ, R, hσ, hR, fun n ↦ (hC n (σ n) (hσC n)).1, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    filter_upwards [hε₀.eventually (gt_mem_nhds hδ)] with n hn s hs t
    exact ((hC n (σ n) (hσC n)).2.1 s hs t).trans hn
  · intro δ hδ
    filter_upwards [hε₀.eventually (gt_mem_nhds hδ)] with n hn s hs t
    exact ((hC n (σ n) (hσC n)).2.2.1 s hs t).trans hn
  · refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    filter_upwards [hε₀.eventually (gt_mem_nhds (half_pos hδ)),
      Metric.tendsto_nhds.1 (hlim₁.comp hR) (δ / 2) (half_pos hδ)] with n hn h₁
    change dist (limit₁ (R n)) E₁ < δ / 2 at h₁
    have H := (hC n (σ n) (hσC n)).2.2.2.1
    exact (dist_triangle _ (limit₁ (R n)) _).trans_lt (by linarith only [H, hn, h₁])
  · refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    filter_upwards [hε₀.eventually (gt_mem_nhds (half_pos hδ)),
      Metric.tendsto_nhds.1 (hlim₂.comp hR) (δ / 2) (half_pos hδ)] with n hn h₂
    change dist (limit₂ (R n)) E₂ < δ / 2 at h₂
    have H := (hC n (σ n) (hσC n)).2.2.2.2
    exact (dist_triangle _ (limit₂ (R n)) _).trans_lt (by linarith only [H, hn, h₂])

end JainFirst.Floer
