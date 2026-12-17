module

public import JainFirst.StripCompactnessNeckCuts
public import JainFirst.StripWeightedChartEnds
public import JainFirst.StripEndsc
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Moving neck cuts from smooth translated convergence

Locally uniform convergence of the maps and their actual first derivatives supplies
the four fixed-slice inputs of the diagonal neck-cut theorem. Only the two limiting
levels need exponential end estimates. Their constants and rates may differ; no
uniform exponential estimate for the original sequence is assumed.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal Pointwise Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T

/-- Locally uniform convergence on the closed strip is uniform on every fixed
vertical slice, including its two boundary points. -/
theorem tendstoUniformlyOn_fixed_slice {W : Type*} [UniformSpace W]
    {u : ℕ → ℝ × ℝ → W} {g : ℝ × ℝ → W}
    (h : TendstoLocallyUniformlyOn u g atTop S) (s : ℝ) :
    TendstoUniformlyOn (fun n t ↦ u n (s, t)) (fun t ↦ g (s, t)) atTop T :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
    (h.comp (fun t ↦ (s, t)) (fun _ ht ↦ ⟨mem_univ _, ht⟩)
      (continuous_const.prodMk continuous_id).continuousOn)

/-- Length translation preserves the actual first derivative on the closed strip. -/
theorem fderivWithin_strip_translate {u : ℝ × ℝ → V}
    (a : ℝ) (z : ℝ × ℝ) :
    fderivWithin ℝ (fun w : ℝ × ℝ ↦ u (a + w.1, w.2)) S z =
      fderivWithin ℝ u S (a + z.1, z.2) := by
  have hS : ((a, 0) : ℝ × ℝ) +ᵥ S = S := by
    ext w
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp only [vadd_eq_add, Prod.neg_mk, neg_zero, Prod.add_def, Set.prod,
      mem_ofPred_eq, mem_univ, true_and, zero_add]
  simpa only [hS, Prod.add_def, zero_add] using
    (fderivWithin_comp_add_left (𝕜 := ℝ) (f := u) (s := S) (x := z) (a, 0))

private theorem uniform_time_evaluation
    {F : ℕ → ℝ → (ℝ × ℝ) →L[ℝ] V} {G : ℝ → (ℝ × ℝ) →L[ℝ] V}
    (h : TendstoUniformlyOn F G atTop T) :
    TendstoUniformlyOn (fun n t ↦ F n t (0, 1)) (fun t ↦ G t (0, 1)) atTop T :=
  (ContinuousLinearMap.apply ℝ V ((0, 1) : ℝ × ℝ)).uniformContinuous
    |>.comp_tendstoUniformlyOn h

/-- Exponential estimates on the two limiting jets supply a common sequence of
slice bounds tending to zero, even if their constants and rates differ. -/
theorem exists_common_limiting_slice_bounds
    {g₀ g₁ : ℝ × ℝ → V} (hg₀ : ContDiffOn ℝ 2 g₀ S)
    (hg₁ : ContDiffOn ℝ 2 g₁ S) {C₀ C₁ δ₀ δ₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hdecay₀ : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖g₀ (s, t)‖ + ‖fderivWithin ℝ g₀ S (s, t)‖ ≤ C₀ * Real.exp (-δ₀ * s))
    (hdecay₁ : ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
      ‖g₁ (s, t)‖ + ‖fderivWithin ℝ g₁ S (s, t)‖ ≤ C₁ * Real.exp (δ₁ * s)) :
    ∃ q : ℕ → ℝ, Tendsto q atTop (𝓝 0) ∧
      (∀ (k : ℕ) (t : ℝ), t ∈ T → ‖g₀ (k, t)‖ +
        ‖fderivWithin ℝ g₀ S (k, t) (0, 1)‖ ≤ q k) ∧
      (∀ (k : ℕ) (t : ℝ), t ∈ T → ‖g₁ (-(k : ℝ), t)‖ +
        ‖fderivWithin ℝ g₁ S (-(k : ℝ), t) (0, 1)‖ ≤ q k) := by
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hcont (g : ℝ × ℝ → V) (hg : ContDiffOn ℝ 2 g S) :
      ContinuousOn (fun z ↦ ‖g z‖ + ‖fderivWithin ℝ g S z (0, 1)‖) S :=
    hg.continuousOn.norm.add
      (((hg.continuousOn_fderivWithin huniq (by norm_num)).clm_apply continuousOn_const).norm)
  let G (g : ℝ × ℝ → V) (hg : ContDiffOn ℝ 2 g S) (s : ℝ) : C(T, ℝ) :=
    ⟨fun t ↦ ‖g (s, t)‖ + ‖fderivWithin ℝ g S (s, t) (0, 1)‖,
      (hcont g hg).comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun t ↦ ⟨mem_univ _, t.property⟩)⟩
  have hdir (D : (ℝ × ℝ) →L[ℝ] V) : ‖D (0, 1)‖ ≤ ‖D‖ := by
    simpa using D.le_opNorm ((0, 1) : ℝ × ℝ)
  have hnorm₀ : ∀ᶠ k : ℕ in atTop,
      ‖G g₀ hg₀ k‖ ≤ C₀ * Real.exp (-δ₀ * k) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hdecay₀] with k hk
    apply (ContinuousMap.norm_le _ (mul_nonneg hC₀ (Real.exp_nonneg _))).2
    intro t
    change |‖g₀ (k, t)‖ + ‖fderivWithin ℝ g₀ S (k, t) (0, 1)‖| ≤ _
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact (add_le_add le_rfl (hdir (fderivWithin ℝ g₀ S (k, t))))
      |>.trans (hk t t.property)
  have hneg : Tendsto (fun k : ℕ ↦ -(k : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hnorm₁ : ∀ᶠ k : ℕ in atTop,
      ‖G g₁ hg₁ (-(k : ℝ))‖ ≤ C₁ * Real.exp (-δ₁ * k) := by
    filter_upwards [hneg.eventually hdecay₁] with k hk
    apply (ContinuousMap.norm_le _ (mul_nonneg hC₁ (Real.exp_nonneg _))).2
    intro t
    change |‖g₁ (-(k : ℝ), t)‖ +
      ‖fderivWithin ℝ g₁ S (-(k : ℝ), t) (0, 1)‖| ≤ _
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    simpa only [mul_neg, neg_mul] using
      (add_le_add le_rfl (hdir (fderivWithin ℝ g₁ S (-(k : ℝ), t))))
        |>.trans (hk t t.property)
  have hexp (C δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun k : ℕ ↦ C * Real.exp (-δ * k)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
    simpa only [Function.comp_def, neg_mul, mul_zero] using h.const_mul C
  have hlim₀ : Tendsto (fun k : ℕ ↦ ‖G g₀ hg₀ k‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm₀ (hexp _ _ hδ₀)
  have hlim₁ : Tendsto (fun k : ℕ ↦ ‖G g₁ hg₁ (-(k : ℝ))‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm₁ (hexp _ _ hδ₁)
  refine ⟨fun k ↦ max ‖G g₀ hg₀ k‖ ‖G g₁ hg₁ (-(k : ℝ))‖,
    by simpa using hlim₀.max hlim₁, ?_, ?_⟩
  · intro k t ht
    exact ((le_abs_self _).trans ((G g₀ hg₀ k).norm_coe_le_norm ⟨t, ht⟩)).trans
      (le_max_left _ _)
  · intro k t ht
    exact ((le_abs_self _).trans ((G g₁ hg₁ (-(k : ℝ))).norm_coe_le_norm ⟨t, ht⟩)).trans
      (le_max_right _ _)

/-- Smooth translated convergence and decay of the two limiting levels instantiate
the neck-cut selection with the actual time derivatives of the original sequence. -/
theorem exists_neck_cuts_of_C1_limits
    (u : ℕ → ℝ × ℝ → V) (left right : ℕ → ℝ) (g₀ g₁ : ℝ × ℝ → V)
    (hg₀ : ContDiffOn ℝ 2 g₀ S) (hg₁ : ContDiffOn ℝ 2 g₁ S)
    (hsep : Tendsto (fun n ↦ right n - left n) atTop atTop)
    (hleft : TendstoLocallyUniformlyOn
      (fun n z ↦ u n (left n + z.1, z.2)) g₀ atTop S)
    (hright : TendstoLocallyUniformlyOn
      (fun n z ↦ u n (right n + z.1, z.2)) g₁ atTop S)
    (hleftD : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (fun z : ℝ × ℝ ↦ u n (left n + z.1, z.2)) S)
      (fderivWithin ℝ g₀ S) atTop S)
    (hrightD : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (fun z : ℝ × ℝ ↦ u n (right n + z.1, z.2)) S)
      (fderivWithin ℝ g₁ S) atTop S)
    {C₀ C₁ δ₀ δ₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hdecay₀ : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      ‖g₀ (s, t)‖ + ‖fderivWithin ℝ g₀ S (s, t)‖ ≤ C₀ * Real.exp (-δ₀ * s))
    (hdecay₁ : ∀ᶠ s : ℝ in atBot, ∀ t ∈ T,
      ‖g₁ (s, t)‖ + ‖fderivWithin ℝ g₁ S (s, t)‖ ≤ C₁ * Real.exp (δ₁ * s)) :
    ∃ (σ : ℕ → ℕ) (a b q : ℕ → ℝ), StrictMono σ ∧
      (∀ n, a n = left (σ n) + n ∧ b n = right (σ n) - n ∧ a n ≤ b n) ∧
      Tendsto (fun n ↦ b n - a n) atTop atTop ∧
      (∀ n, 0 ≤ q n) ∧ Tendsto q atTop (𝓝 0) ∧
      ∀ n, ∀ s ∈ ({a n, b n} : Set ℝ), ∀ t ∈ T,
        ‖u (σ n) (s, t)‖ + ‖fderivWithin ℝ (u (σ n)) S (s, t) (0, 1)‖ ≤ q n := by
  obtain ⟨q, hq, hq₀, hq₁⟩ := exists_common_limiting_slice_bounds hg₀ hg₁
    hC₀ hC₁ hδ₀ hδ₁ hdecay₀ hdecay₁
  have hD (a : ℕ → ℝ) (g : ℝ × ℝ → V)
      (h : TendstoLocallyUniformlyOn
        (fun n ↦ fderivWithin ℝ (fun z : ℝ × ℝ ↦ u n (a n + z.1, z.2)) S)
        (fderivWithin ℝ g S) atTop S) (s : ℝ) :
      TendstoUniformlyOn (fun n t ↦ fderivWithin ℝ (u n) S (a n + s, t) (0, 1))
        (fun t ↦ fderivWithin ℝ g S (s, t) (0, 1)) atTop T := by
    apply (uniform_time_evaluation (tendstoUniformlyOn_fixed_slice h s)).congr
    exact Eventually.of_forall fun n t ht ↦ congrArg (fun D ↦ D (0, 1))
      (fderivWithin_strip_translate (u := u n) (a n) (s, t))
  obtain ⟨σ, a, b, hσ, hab, hwidth, hbound, hnonneg, hlim⟩ :=
    exists_separated_neck_cuts u
      (fun n z ↦ fderivWithin ℝ (u n) S z (0, 1)) left right g₀ g₁
      (fun z ↦ fderivWithin ℝ g₀ S z (0, 1))
      (fun z ↦ fderivWithin ℝ g₁ S z (0, 1)) q hsep
      (fun k ↦ tendstoUniformlyOn_fixed_slice hleft k)
      (fun k ↦ hD left g₀ hleftD k)
      (fun k ↦ by simpa only [sub_eq_add_neg] using
        tendstoUniformlyOn_fixed_slice hright (-(k : ℝ)))
      (fun k ↦ by simpa only [sub_eq_add_neg] using hD right g₁ hrightD (-(k : ℝ)))
      hq₀ hq₁ hq
  exact ⟨σ, a, b, fun n ↦ q n + 2 / ((n : ℝ) + 1),
    hσ, hab, hwidth, hnonneg, hlim, hbound⟩

/-- Weighted chart membership of the actual value and first derivative gives the
limiting `C¹` decay input through GLU3's uniform Morrey estimate. The rate has either
sign, so one theorem handles both ends and allows varying almost complex structures.
Membership itself is an explicit analytic input, not inferred from finite energy. -/
theorem exists_limiting_C1_decay_of_weighted_jet [CompleteSpace V]
    {g : ℝ × ℝ → V} (hg : ContDiffOn ℝ 2 g S) {p : ℝ≥0} (hp : 2 < p) (rate : ℝ)
    (hLp : MemLp (TauCeti.StripSobolev.jet (fun z : ℝ × ℝ ↦
      Real.exp (rate * z.1) • (g z, fderivWithin ℝ g S z)))
        p TauCeti.StripSobolev.stripMeasure) :
    ∃ C ≥ 0, ∀ z ∈ S,
      ‖g z‖ + ‖fderivWithin ℝ g S z‖ ≤ C * Real.exp (-rate * z.1) := by
  have hpair : ContDiffOn ℝ 1 (fun z ↦ (g z, fderivWithin ℝ g S z)) S :=
    (hg.of_le (by norm_num)).prodMk
      (hg.fderivWithin (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)
        (m := 1) (by norm_num))
  obtain ⟨C, hC, hbound⟩ := JainFirst.UREG.exists_exp_strip_bound_of_weighted_jet hp rate
    (hpair.mono (prod_mono Subset.rfl Ioo_subset_Icc_self)) hpair.continuousOn hLp
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, fun z hz ↦ ?_⟩
  have h₀ := norm_fst_le (g z, fderivWithin ℝ g S z)
  have h₁ := norm_snd_le (g z, fderivWithin ℝ g S z)
  calc
    _ ≤ 2 * ‖(g z, fderivWithin ℝ g S z)‖ := by linarith
    _ ≤ 2 * (C * Real.exp (-rate * z.1)) :=
      mul_le_mul_of_nonneg_left (hbound z hz) (by norm_num)
    _ = _ := by ring

end JainFirst.StripCompactness
