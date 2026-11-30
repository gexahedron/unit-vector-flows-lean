module

public import JainFirst.StripGluingCoefficients
public import JainFirst.StripRegularityEnds
import all JainFirst.StripGluingSplice
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Global coefficient comparisons for strip pregluing

The inverse splice uses a transition of length `R`, whereas the nonlinear pregluing
transition has fixed length. Uniform convergence at the common chord and boundedness
on the entire strips imply the two required cutoff-weighted comparisons. The proof
also controls the parts near the opposite component's untranslated core.

The statements use the actual pinned pregluing and long cutoff. They apply to arbitrary
Banach-valued readings, so values and time derivatives can be paired before applying
the quasilinear coefficient estimate. Geometric frame construction remains separate.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.Floer
open scoped NNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem antitone_pregluingCutoff : Antitone pregluingCutoff := by
  intro s t hst
  exact Real.smoothTransition.monotone (by linarith)

private theorem cutoff_neg (s : ℝ) : pregluingCutoff (-s) = 1 - pregluingCutoff s := by
  unfold pregluingCutoff
  rw [show (1 - -s) / 2 = 1 - (1 - s) / 2 by ring]
  generalize (1 - s) / 2 = a
  have hne := (Real.smoothTransition.pos_denom a).ne'
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - a)) (expNegInvGlue a)]
  field_simp [hne]
  ring

private theorem abs_cutoff (R s : ℝ) : |neckCutoff R s| ≤ 1 :=
  abs_neckCutoff_le R s

private theorem cutoff_complement (R s : ℝ) :
    1 - neckCutoff R s = neckCutoff R (-s) := by
  simp only [neckCutoff, neg_div, cutoff_neg]

omit [NormedSpace ℝ V] in
private theorem eventually_weighted_negative_translate
    {v : ℝ × ℝ → V} {x : ℝ → V} {B : ℝ}
    (hB : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ‖v (s, t) - x t‖ ≤ B)
    (hv : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      |neckCutoff R s| * ‖v (s - R, t) - x t‖ ≤ ε := by
  obtain ⟨a, ha⟩ := eventually_atBot.mp (Metric.tendstoUniformlyOn_iff.mp hv ε hε)
  have hct : Tendsto (fun R : ℝ ↦ pregluingCutoff (1 + a / R) * B) atTop (𝓝 0) := by
    have harg : Tendsto (fun R : ℝ ↦ 1 + a / R) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_id.const_div_atTop a)
    have h := ((contDiff_pregluingCutoff (n := 0)).continuous.tendsto 1).comp harg
    simpa only [Function.comp_def, pregluingCutoff_of_one_le le_rfl, zero_mul] using h.mul_const B
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hct.eventually (gt_mem_nhds hε)] with R hR hsmall
  intro s t ht
  by_cases hs : s - R ≤ a
  · have h := ha (s - R) hs t ht
    rw [dist_comm, dist_eq_norm] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_cutoff R s)).trans h.le
  · have harg : 1 + a / R ≤ s / R := by
      apply (le_div_iff₀ hR).mpr
      rw [add_mul, one_mul, div_mul_cancel₀ _ hR.ne']
      linarith
    have hcut : |neckCutoff R s| ≤ pregluingCutoff (1 + a / R) := by
      change |pregluingCutoff (s / R)| ≤ _
      rw [abs_of_nonneg (pregluingCutoff_nonneg _)]
      exact antitone_pregluingCutoff harg
    exact (mul_le_mul hcut (hB (s - R) t ht) (norm_nonneg _)
      (pregluingCutoff_nonneg _)).trans hsmall.le

omit [NormedSpace ℝ V] in
private theorem eventually_weighted_positive_translate
    {u : ℝ × ℝ → V} {x : ℝ → V} {B : ℝ}
    (hB : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ‖u (s, t) - x t‖ ≤ B)
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      |1 - neckCutoff R s| * ‖u (s + R, t) - x t‖ ≤ ε := by
  have hv : TendstoUniformlyOn (fun s t ↦ u (-s, t)) x atBot (Icc 0 1) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact tendsto_neg_atBot_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
  have h := eventually_weighted_negative_translate
    (v := fun z ↦ u (-z.1, z.2)) (fun s t ht ↦ hB (-s) t ht) hv hε
  filter_upwards [h] with R hR s t ht
  simpa only [cutoff_complement, neg_sub, neg_neg, sub_neg_eq_add, add_comm] using hR (-s) t ht

private theorem preglue_sub_left_bound (x : ℝ → V) (u v : ℝ × ℝ → V)
    (R s t : ℝ) :
    ‖preglue x u v R (s, t) - u (s + R, t)‖ ≤
      2 * ‖u (s + R, t) - x t‖ + ‖v (s - R, t) - x t‖ := by
  have h := norm_sub_le (preglue x u v R (s, t) - x t) (u (s + R, t) - x t)
  have hp := norm_preglue_sub_le (x := x) (u := u) (v := v) (R := R) (z := (s, t))
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] at hp
  have he : preglue x u v R (s, t) - x t - (u (s + R, t) - x t) =
      preglue x u v R (s, t) - u (s + R, t) := by abel
  rw [he] at h
  linarith

private theorem preglue_sub_right_bound (x : ℝ → V) (u v : ℝ × ℝ → V)
    (R s t : ℝ) :
    ‖preglue x u v R (s, t) - v (s - R, t)‖ ≤
      ‖u (s + R, t) - x t‖ + 2 * ‖v (s - R, t) - x t‖ := by
  have h := norm_sub_le (preglue x u v R (s, t) - x t) (v (s - R, t) - x t)
  have hp := norm_preglue_sub_le (x := x) (u := u) (v := v) (R := R) (z := (s, t))
  simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] at hp
  have he : preglue x u v R (s, t) - x t - (v (s - R, t) - x t) =
      preglue x u v R (s, t) - v (s - R, t) := by abel
  rw [he] at h
  linarith

/-- Uniform end convergence and globally bounded chord errors imply both global long-cutoff
comparisons for the actual preglued readings. No equation, fixed complex structure, or
exponential rate is needed for this step. -/
theorem eventually_weighted_preglue_sub_le
    {u v : ℝ × ℝ → V} {x : ℝ → V} {B : ℝ}
    (hBu : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ‖u (s, t) - x t‖ ≤ B)
    (hBv : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ‖v (s, t) - x t‖ ≤ B)
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1))
    (hv : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      |neckCutoff R s| * ‖preglue x u v R (s, t) - u (s + R, t)‖ ≤ ε ∧
      |1 - neckCutoff R s| * ‖preglue x u v R (s, t) - v (s - R, t)‖ ≤ ε := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hu (ε / 4) (by positivity))
  obtain ⟨b, hb⟩ := eventually_atBot.mp
    (Metric.tendstoUniformlyOn_iff.mp hv (ε / 4) (by positivity))
  filter_upwards [eventually_ge_atTop (a + 1), eventually_ge_atTop (1 - b),
    eventually_weighted_negative_translate hBv hv (show 0 < ε / 2 by positivity),
    eventually_weighted_positive_translate hBu hu (show 0 < ε / 2 by positivity)]
    with R hRa hRb hneg hpos s t ht
  constructor
  · by_cases hs : s ≤ -1
    · rw [preglue_of_le_neg_one hs]
      simpa using hε.le
    · have hu' : ‖u (s + R, t) - x t‖ ≤ ε / 4 := by
        have h := ha (s + R) (by linarith) t ht
        rw [dist_comm, dist_eq_norm] at h
        exact h.le
      have hcut := mul_le_of_le_one_left (norm_nonneg (u (s + R, t) - x t))
        (abs_cutoff R s)
      have h := mul_le_mul_of_nonneg_left (preglue_sub_left_bound x u v R s t)
        (abs_nonneg (neckCutoff R s))
      nlinarith [hneg s t ht]
  · by_cases hs : 1 ≤ s
    · rw [preglue_of_one_le hs]
      simpa using hε.le
    · have hv' : ‖v (s - R, t) - x t‖ ≤ ε / 4 := by
        have h := hb (s - R) (by linarith) t ht
        rw [dist_comm, dist_eq_norm] at h
        exact h.le
      have hc : |1 - neckCutoff R s| ≤ 1 := abs_one_sub_neckCutoff_le R s
      have hcut := mul_le_of_le_one_left (norm_nonneg (v (s - R, t) - x t)) hc
      have h := mul_le_mul_of_nonneg_left (preglue_sub_right_bound x u v R s t)
        (abs_nonneg (1 - neckCutoff R s))
      nlinarith [hpos s t ht]

/-- Construct nonnegative error functions tending to zero for both actual splice
comparisons. The same error works for the two components, at every strip point. -/
theorem exists_weighted_preglue_comparisons
    {u v : ℝ × ℝ → V} {x : ℝ → V} {B : ℝ}
    (hBu : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ‖u (s, t) - x t‖ ≤ B)
    (hBv : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ‖v (s, t) - x t‖ ≤ B)
    (hu : TendstoUniformlyOn (fun s t ↦ u (s, t)) x atTop (Icc 0 1))
    (hv : TendstoUniformlyOn (fun s t ↦ v (s, t)) x atBot (Icc 0 1)) :
    ∃ ε : ℝ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ R s t, t ∈ Icc (0 : ℝ) 1 →
        |neckCutoff R s| * ‖preglue x u v R (s, t) - u (s + R, t)‖ ≤ ε R ∧
        |1 - neckCutoff R s| * ‖preglue x u v R (s, t) - v (s - R, t)‖ ≤ ε R := by
  let T := {z : ℝ × ℝ // z.2 ∈ Icc (0 : ℝ) 1}
  have : Nonempty T := ⟨⟨(0, 0), by simp⟩⟩
  let f (R : ℝ) (z : T) := max
    (|neckCutoff R z.val.1| *
      ‖preglue x u v R z.val - u (z.val.1 + R, z.val.2)‖)
    (|1 - neckCutoff R z.val.1| *
      ‖preglue x u v R z.val - v (z.val.1 - R, z.val.2)‖)
  have hbound (R : ℝ) (z : T) : f R z ≤ 3 * B := by
    have hu' := hBu (z.val.1 + R) z.val.2 z.property
    have hv' := hBv (z.val.1 - R) z.val.2 z.property
    refine max_le ?_ ?_
    · have h := mul_le_of_le_one_left
        (norm_nonneg (preglue x u v R z.val - u (z.val.1 + R, z.val.2)))
        (abs_cutoff R z.val.1)
      have hb := preglue_sub_left_bound x u v R z.val.1 z.val.2
      exact h.trans (by linarith)
    · have h := mul_le_of_le_one_left
        (norm_nonneg (preglue x u v R z.val - v (z.val.1 - R, z.val.2)))
        (abs_one_sub_neckCutoff_le R z.val.1)
      have hb := preglue_sub_right_bound x u v R z.val.1 z.val.2
      exact h.trans (by linarith)
  have hbdd (R : ℝ) : BddAbove (range (f R)) := ⟨3 * B, by rintro _ ⟨z, rfl⟩; exact hbound R z⟩
  let ε (R : ℝ) := sSup (range (f R))
  have hle (R : ℝ) (z : T) : f R z ≤ ε R := le_csSup (hbdd R) ⟨z, rfl⟩
  have hn (R : ℝ) : 0 ≤ ε R := by
    let z : T := ⟨(0, 0), by simp⟩
    exact (mul_nonneg (abs_nonneg _) (norm_nonneg _)).trans
      ((le_max_left _ _).trans (hle R z))
  refine ⟨ε, hn, ?_, fun R s t ht ↦ ?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [eventually_weighted_preglue_sub_le hBu hBv hu hv
      (show 0 < η / 2 by positivity)] with R hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn R)]
    apply lt_of_le_of_lt _ (half_lt_self hη)
    exact csSup_le (range_nonempty (f R)) (by
      rintro _ ⟨z, rfl⟩
      exact max_le (hR z.val.1 z.val.2 z.property).1 (hR z.val.1 z.val.2 z.property).2)
  · have h := hle R ⟨(s, t), ht⟩
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- Time differentiation commutes with the actual pregluing. There is no cutoff derivative
in this direction, since the transition depends only on the longitudinal coordinate. -/
theorem fderiv_preglue_time {u v : ℝ × ℝ → V} {x : ℝ → V}
    (hx : ContDiff ℝ 1 x) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v) (R s t : ℝ) :
    fderiv ℝ (preglue x u v R) (s, t) (0, 1) =
      preglue (deriv x) (fun z ↦ fderiv ℝ u z (0, 1))
        (fun z ↦ fderiv ℝ v z (0, 1)) R (s, t) := by
  have hxt := (hx.differentiable one_ne_zero t).hasDerivAt
  have hut := hasDerivAt_slice_right (hu.differentiable one_ne_zero (s + R, t))
  have hvt := hasDerivAt_slice_right (hv.differentiable one_ne_zero (s - R, t))
  have hpre := hasDerivAt_slice_right
    ((contDiff_preglue (R := R) hx hu hv).differentiable one_ne_zero (s, t))
  have hd := (hxt.add ((hut.sub hxt).const_smul (pregluingCutoff s))).add
    ((hvt.sub hxt).const_smul (pregluingCutoff (-s)))
  have hd' : HasDerivAt (fun τ ↦ preglue x u v R (s, τ))
      (preglue (deriv x) (fun z ↦ fderiv ℝ u z (0, 1))
        (fun z ↦ fderiv ℝ v z (0, 1)) R (s, t)) t := by
    have heq := hd.congr_of_eventuallyEq
      (f₁ := fun τ ↦ preglue x u v R (s, τ)) (Eventually.of_forall fun τ ↦ by
        simp only [preglue, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply])
    simpa only [preglue, Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] using heq
  exact hpre.unique hd'

private theorem preglue_pair (x dx : ℝ → V) (u du v dv : ℝ × ℝ → V)
    (R : ℝ) (z : ℝ × ℝ) :
    preglue (fun t ↦ (x t, dx t)) (fun q ↦ (u q, du q)) (fun q ↦ (v q, dv q)) R z =
      (preglue x u v R z, preglue dx du dv R z) := by
  simp only [preglue, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk]

/-- The quasilinear coefficients of actual preglued value/time readings satisfy the two
global comparisons required by GLU4. The vanishing errors are constructed from bounded
`C¹` readings and uniform chord limits, rather than assumed operator comparisons. -/
theorem exists_weighted_quasilinear_preglue_comparisons
    {A : ℝ → V → V →L[ℝ] V} {A' : ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ → V → V →L[ℝ] V} {K N : ℝ≥0} {B D : ℝ}
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith K (A t))
    (hA' : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith N (A' t))
    (hG' : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith N (G' t))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖A' t y‖ ≤ K)
    {u du v dv : ℝ × ℝ → V} {x dx : ℝ → V}
    (hBu : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ‖(u (s, t), du (s, t)) - (x t, dx t)‖ ≤ B)
    (hBv : ∀ s t, t ∈ Icc (0 : ℝ) 1 → ‖(v (s, t), dv (s, t)) - (x t, dx t)‖ ≤ B)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖dx t‖ ≤ D)
    (hu : TendstoUniformlyOn (fun s t ↦ (u (s, t), du (s, t)))
      (fun t ↦ (x t, dx t)) atTop (Icc 0 1))
    (hv : TendstoUniformlyOn (fun s t ↦ (v (s, t), dv (s, t)))
      (fun t ↦ (x t, dx t)) atBot (Icc 0 1)) :
    let C (w b : V) (t : ℝ) := quasilinearJetCoefficient (A t w) (A' t w) (G' t w) b
    ∃ ε : ℝ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ R s t, t ∈ Icc (0 : ℝ) 1 →
        |neckCutoff R s| *
          ‖C (preglue x u v R (s, t)) (preglue dx du dv R (s, t)) t -
            C (u (s + R, t)) (du (s + R, t)) t‖ ≤ ε R ∧
        |1 - neckCutoff R s| *
          ‖C (preglue x u v R (s, t)) (preglue dx du dv R (s, t)) t -
            C (v (s - R, t)) (dv (s - R, t)) t‖ ≤ ε R := by
  let C (w b : V) (t : ℝ) := quasilinearJetCoefficient (A t w) (A' t w) (G' t w) b
  let U (z : ℝ × ℝ) := (u z, du z)
  let W (z : ℝ × ℝ) := (v z, dv z)
  let X (t : ℝ) := (x t, dx t)
  obtain ⟨ε, hn, htend, hcomp⟩ := exists_weighted_preglue_comparisons
    (u := U) (v := W) (x := X) hBu hBv hu hv
  have hBn : 0 ≤ B := (norm_nonneg _).trans (hBu 0 0 (by simp))
  have hDn : 0 ≤ D := (norm_nonneg _).trans (hD 0 (by simp))
  let L : ℝ := 2 * (K + N * (D + 2 * B + 1))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hb (R s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖preglue dx du dv R (s, t)‖ ≤ D + 2 * B := by
    have hdu := (norm_snd_le ((u (s + R, t), du (s + R, t)) - (x t, dx t)))
      |>.trans (hBu (s + R) t ht)
    have hdv := (norm_snd_le ((v (s - R, t), dv (s - R, t)) - (x t, dx t)))
      |>.trans (hBv (s - R) t ht)
    have hp := norm_preglue_sub_le (x := dx) (u := du) (v := dv) (R := R) (z := (s, t))
    simp only [Prod.mk_add_mk, Prod.mk_sub_mk, add_zero, sub_zero] at hp
    have hb := norm_le_norm_sub_add (preglue dx du dv R (s, t)) (dx t)
    change ‖du (s + R, t) - dx t‖ ≤ B at hdu
    change ‖dv (s - R, t) - dx t‖ ≤ B at hdv
    linarith [hD t ht]
  have hc (R s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (q : V × V) :
      ‖C (preglue x u v R (s, t)) (preglue dx du dv R (s, t)) t - C q.1 q.2 t‖ ≤
        L * ‖preglue X U W R (s, t) - q‖ := by
    have h := norm_quasilinearJetCoefficient_sub_le_of_lipschitz
      (hA t ht) (hA' t ht) (hG' t ht) (hK t ht) (hb R s t ht)
      (y := preglue x u v R (s, t)) (z := q.1) (d := q.2)
    have h₀ := norm_fst_le (preglue X U W R (s, t) - q)
    have h₁ := norm_snd_le (preglue X U W R (s, t) - q)
    rw [preglue_pair] at h₀ h₁
    change ‖preglue x u v R (s, t) - q.1‖ ≤ _ at h₀
    change ‖preglue dx du dv R (s, t) - q.2‖ ≤ _ at h₁
    have hfac : 0 ≤ (K : ℝ) + N * (D + 2 * B + 1) := by positivity
    apply h.trans
    have hab := mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) hfac
    exact hab.trans_eq (by
      rw [show preglue X U W R (s, t) =
        (preglue x u v R (s, t), preglue dx du dv R (s, t)) from
          preglue_pair x dx u du v dv R (s, t)]
      dsimp [L]
      ring)
  refine ⟨fun R ↦ L * ε R, fun R ↦ mul_nonneg hL (hn R), ?_, ?_⟩
  · simpa using htend.const_mul L
  · intro R s t ht
    have h := hcomp R s t ht
    constructor
    · calc
        _ ≤ |neckCutoff R s| * (L * ‖preglue X U W R (s, t) - U (s + R, t)‖) :=
          mul_le_mul_of_nonneg_left (hc R s t ht _) (abs_nonneg _)
        _ = L * (|neckCutoff R s| * ‖preglue X U W R (s, t) - U (s + R, t)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h.1 hL
    · calc
        _ ≤ |1 - neckCutoff R s| * (L * ‖preglue X U W R (s, t) - W (s - R, t)‖) :=
          mul_le_mul_of_nonneg_left (hc R s t ht _) (abs_nonneg _)
        _ = L * (|1 - neckCutoff R s| * ‖preglue X U W R (s, t) - W (s - R, t)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h.2 hL

end JainFirst.StripGluing
