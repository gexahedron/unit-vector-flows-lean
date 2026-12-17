module

public import JainFirst.Floer.Polygon
public import TauCeti.Analysis.Complex.Conformal.Reflection.Injective
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Uniform asymptotics of a strip transition from its compressed germ

Exponentiation compresses a positive strip end to a punctured half-disc. A simple zero of
the compressed transition, with positive real derivative `a`, gives the translation
`-Real.log a / Real.pi`. The convergence proved here is uniform on the entire closed
time interval, including its boundary. The assumptions about the compressed germ are explicit;
constructing that germ from arbitrary `StripLikeEnd`s is a separate step.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

/-- The complex point with length coordinate `s` and time coordinate `t`. -/
def stripPoint (s t : ℝ) : ℂ := (s : ℂ) + (t : ℂ) * Complex.I

/-- Exponential compression of a positive strip end to the upper half-disc. -/
def stripExp (s t : ℝ) : ℂ := -Complex.exp (-(Real.pi : ℂ) * stripPoint s t)

private theorem uniform_const_iff {α β γ : Type*} [UniformSpace γ]
    {F : α → β → γ} {p : Filter α} {S : Set β} {c : γ} :
    TendstoUniformlyOn F (fun _ ↦ c) p S ↔
      Tendsto (fun q : α × β ↦ F q.1 q.2) (p ×ˢ 𝓟 S) (𝓝 c) := by
  rw [tendstoUniformlyOn_iff_tendsto, Uniform.tendsto_nhds_right]

/-- Compression tends uniformly to zero; no restriction on the time coordinate is needed. -/
theorem tendstoUniformlyOn_stripExp (S : Set ℝ) :
    TendstoUniformlyOn stripExp (fun _ ↦ 0) atTop S := by
  have h : Tendsto (fun s : ℝ ↦ Real.exp (-Real.pi * s)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos) tendsto_id)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with s hs t ht
  simpa [stripExp, stripPoint, Complex.norm_exp] using hs

/-- The compressed closed strip lies in the closed upper half-plane. -/
theorem stripExp_im_nonneg {s t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (stripExp s t).im := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
    (mul_le_of_le_one_right Real.pi_pos.le ht.2)
  have heq : (stripExp s t).im = Real.exp (-Real.pi * s) * Real.sin (Real.pi * t) := by
    simp [stripExp, stripPoint, Complex.exp_im, neg_mul, Real.sin_neg]
  rw [heq]
  exact mul_nonneg (Real.exp_pos _).le hsin

private theorem log_ratio_eq (H g : ℂ → ℂ) {s t : ℝ}
    (hH : H (stripExp s t) = -Complex.exp (-(Real.pi : ℂ) * g (stripPoint s t)))
    (ht : t ∈ Icc 0 1) (hband : (g (stripPoint s t)).im ∈ Icc 0 1)
    (hpos : 0 < (H (stripExp s t) / stripExp s t).re) :
    Complex.log (H (stripExp s t) / stripExp s t) =
      -(Real.pi : ℂ) * (g (stripPoint s t) - stripPoint s t) := by
  have hlo : -1 ≤ (g (stripPoint s t)).im - t := by linarith [ht.2, hband.1]
  have him : (-(Real.pi : ℂ) * (g (stripPoint s t) - stripPoint s t)).im =
      -Real.pi * ((g (stripPoint s t)).im - t) := by
    simp [stripPoint]
  have heq : H (stripExp s t) / stripExp s t =
      Complex.exp (-(Real.pi : ℂ) * (g (stripPoint s t) - stripPoint s t)) := by
    rw [hH, stripExp, neg_div_neg_eq, ← Complex.exp_sub]
    congr 1
    ring
  have hhi : (g (stripPoint s t)).im - t < 1 := by
    refine lt_of_le_of_ne (by linarith [ht.1, hband.2]) ?_
    intro htime
    rw [heq, Complex.exp_re, him, htime] at hpos
    simp only [mul_one, Real.cos_neg, Real.cos_pi, mul_neg_one] at hpos
    exact (not_lt_of_ge (neg_nonpos.mpr (Real.exp_pos _).le)) hpos
  rw [heq]
  exact Complex.log_exp (by rw [him]; nlinarith [Real.pi_pos])
    (by rw [him]; nlinarith [Real.pi_pos])

/-- A positive simple zero of the compressed transition gives uniform complex translation
asymptotics. The exponential identity and the strip range are required only eventually in the
length coordinate. Positivity of the limiting ratio excludes the logarithm's bad boundary branch.
-/
theorem tendstoUniformlyOn_sub_stripPoint_of_hasDerivAt
    {H g : ℂ → ℂ} {a : ℝ} (ha : 0 < a) (hzero : H 0 = 0)
    (hderiv : HasDerivAt H (a : ℂ) 0)
    (hexp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      H (stripExp s t) = -Complex.exp (-(Real.pi : ℂ) * g (stripPoint s t)))
    (hband : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (g (stripPoint s t)).im ∈ Icc 0 1) :
    TendstoUniformlyOn (fun s t ↦ g (stripPoint s t) - stripPoint s t)
      (fun _ ↦ ((-Real.log a / Real.pi : ℝ) : ℂ)) atTop (Icc 0 1) := by
  classical
  let Q : ℂ → ℂ := Function.update (fun z ↦ (H z - H 0) / (z - 0)) 0 (a : ℂ)
  have hQ : ContinuousAt Q 0 := hderiv.continuousAt_div
  have hQt : Tendsto (fun q : ℝ × ℝ ↦ Q (stripExp q.1 q.2))
      (atTop ×ˢ 𝓟 (Icc 0 1)) (𝓝 (a : ℂ)) := by
    simpa [Q, Function.comp_def] using hQ.tendsto.comp (uniform_const_iff.mp
      (tendstoUniformlyOn_stripExp (Icc 0 1)))
  have hQr : Tendsto (fun q : ℝ × ℝ ↦ (Q (stripExp q.1 q.2)).re)
      (atTop ×ˢ 𝓟 (Icc 0 1)) (𝓝 a) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hQt
  have hpos : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (Q (stripExp s t)).re := by
    simpa only [eventually_prod_principal_iff] using hQr.eventually (lt_mem_nhds ha)
  have hlog := (continuousAt_clog
    (show (a : ℂ) ∈ Complex.slitPlane from
      Complex.mem_slitPlane_iff.mpr (Or.inl ha))).tendsto.comp hQt
  have hlim : TendstoUniformlyOn
      (fun s t ↦ Complex.log (Q (stripExp s t)) / -(Real.pi : ℂ))
      (fun _ ↦ Complex.log (a : ℂ) / -(Real.pi : ℂ)) atTop (Icc 0 1) := by
    apply uniform_const_iff.mpr
    simpa only [Function.comp_apply] using hlog.div_const (-(Real.pi : ℂ))
  have hconst : Complex.log (a : ℂ) / -(Real.pi : ℂ) =
      ((-Real.log a / Real.pi : ℝ) : ℂ) := by
    rw [← Complex.ofReal_log ha.le]
    push_cast
    ring
  rw [hconst] at hlim
  apply hlim.congr
  filter_upwards [hexp, hband, hpos] with s hs hb hp t ht
  have hq : stripExp s t ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hQeq : Q (stripExp s t) = H (stripExp s t) / stripExp s t := by
    simp [Q, hq, hzero]
  change Complex.log (Q (stripExp s t)) / -(Real.pi : ℂ) =
    g (stripPoint s t) - stripPoint s t
  have hratio : 0 < (H (stripExp s t) / stripExp s t).re := by
    rw [← hQeq]
    exact hp t ht
  rw [hQeq, log_ratio_eq H g (hs t ht) ht (hb t ht) hratio]
  exact mul_div_cancel_left₀ _ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

private theorem positive_real_derivative {F : ℂ → ℂ} {d : ℂ} {r : ℝ}
    (hr : 0 < r) (hzero : F 0 = 0) (hd : HasDerivAt F d 0) (hne : d ≠ 0)
    (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (F z).im = 0)
    (hupper : ∀ z ∈ ball (0 : ℂ) r, 0 < z.im → 0 < (F z).im) :
    ∃ a : ℝ, 0 < a ∧ d = (a : ℂ) := by
  classical
  let Q : ℂ → ℂ := Function.update (fun z ↦ (F z - F 0) / (z - 0)) 0 d
  have hQ : ContinuousAt Q 0 := hd.continuousAt_div
  have hxpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hxlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < r :=
    (gt_mem_nhds hr).filter_mono nhdsWithin_le_nhds
  have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlim : Tendsto (fun x : ℝ ↦ (Q (x : ℂ)).im) (𝓝[>] 0) (𝓝 d.im) := by
    simpa [Q, Function.comp_def] using
      Complex.continuous_im.continuousAt.tendsto.comp (hQ.tendsto.comp ht)
  have haxis : ∀ᶠ x : ℝ in 𝓝[>] 0, (Q (x : ℂ)).im = 0 := by
    filter_upwards [hxpos, hxlt] with x hx hxr
    have hxb : (x : ℂ) ∈ ball (0 : ℂ) r := by
      simpa [mem_ball, Complex.norm_real, abs_of_pos hx] using hxr
    have hxi : (F (x : ℂ)).im = 0 := hreal _ hxb (by simp)
    simp [Q, Complex.ofReal_ne_zero.mpr hx.ne', hzero, Complex.div_im, hxi]
  have hdim : d.im = 0 := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (haxis.mono fun _ hx ↦ hx.symm))
  have htI : Tendsto (fun x : ℝ ↦ (x : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const Complex.I
  have hlimRe : Tendsto (fun x : ℝ ↦ (Q ((x : ℂ) * Complex.I)).re)
      (𝓝[>] 0) (𝓝 d.re) := by
    simpa [Q, Function.comp_def] using
      Complex.continuous_re.continuousAt.tendsto.comp (hQ.tendsto.comp htI)
  have hdre : 0 ≤ d.re := ge_of_tendsto hlimRe (by
    filter_upwards [hxpos, hxlt] with x hx hxr
    have hxb : (x : ℂ) * Complex.I ∈ ball (0 : ℂ) r := by
      simpa [mem_ball, norm_mul, Complex.norm_real, abs_of_pos hx] using hxr
    have hxI : (x : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') Complex.I_ne_zero
    have hup := hupper _ hxb (by simpa using hx)
    have heq : (Q ((x : ℂ) * Complex.I)).re =
        (F ((x : ℂ) * Complex.I)).im / x := by
      simp [Q, hxI, hzero, Complex.div_re, Complex.normSq_apply]
      field_simp [hx.ne']
    rw [heq]
    exact (div_pos hup hx).le)
  have hdcast : d = (d.re : ℂ) := Complex.ext (by simp) (by simp [hdim])
  refine ⟨d.re, lt_of_le_of_ne hdre ?_, hdcast⟩
  intro h
  exact hne (hdcast.trans (by simp [← h]))

/-- Schwarz reflection of an injective upper half-disc map fixing zero has positive real
derivative at zero. Neither differentiability on the real axis nor its nonzero derivative is
assumed. -/
theorem exists_pos_hasDerivAt_schwarzReflection {H : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hzero : H 0 = 0)
    (hcont : ContinuousOn H (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}))
    (hholo : DifferentiableOn ℂ H (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (H z).im = 0)
    (hupper : MapsTo H (ball 0 r ∩ {z : ℂ | 0 < z.im}) {z : ℂ | 0 < z.im})
    (hinj : InjOn H (ball 0 r ∩ {z : ℂ | 0 ≤ z.im})) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (schwarzReflection H) (a : ℂ) 0 := by
  have hsym : MapsTo (starRingEnd ℂ) (ball (0 : ℂ) r) (ball 0 r) := by
    intro z hz
    simpa only [mem_ball, dist_zero_right, Complex.norm_conj] using hz
  have hz : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hd := (differentiableOn_schwarzReflection_of_symmetric isOpen_ball hsym hcont
    hholo hreal).differentiableAt (isOpen_ball.mem_nhds hz) |>.hasDerivAt
  have hn := deriv_schwarzReflection_ne_zero isOpen_ball hsym hcont hholo hreal hupper hinj hz
  have hFzero : schwarzReflection H 0 = 0 := by
    rw [schwarzReflection_of_im_nonneg (by simp), hzero]
  obtain ⟨a, ha, heq⟩ := positive_real_derivative hr hFzero hd hn
    (fun z hzb hzi ↦ by rw [schwarzReflection_of_im_nonneg hzi.ge]; exact hreal z hzb hzi)
    (fun z hzb hzi ↦ by
      rw [schwarzReflection_of_im_nonneg hzi.le]
      exact hupper ⟨hzb, hzi⟩)
  exact ⟨a, ha, heq ▸ hd⟩

/-- The real and imaginary parts of a uniform complex translation limit have the expected
uniform limits on the same closed time interval. -/
theorem tendstoUniformlyOn_re_im_of_sub_stripPoint {g : ℂ → ℂ} {c : ℝ}
    (h : TendstoUniformlyOn (fun s t ↦ g (stripPoint s t) - stripPoint s t)
      (fun _ ↦ (c : ℂ)) atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (g (stripPoint s t)).re - s)
      (fun _ ↦ c) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun s t ↦ (g (stripPoint s t)).im - t)
      (fun _ ↦ 0) atTop (Icc 0 1) := by
  constructor
  · simpa [Function.comp_def, stripPoint] using
      Complex.reCLM.uniformContinuous.comp_tendstoUniformlyOn h
  · simpa [Function.comp_def, stripPoint] using
      Complex.imCLM.uniformContinuous.comp_tendstoUniformlyOn h

/-- An injective holomorphic compressed half-disc transition fixing zero gives uniform
translation asymptotics on the closed strip. The hypotheses concern the actual compressed
map, including continuity at the removed point; no asymptotic or derivative is assumed. -/
theorem exists_tendstoUniformlyOn_strip_translation {H g : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hzero : H 0 = 0)
    (hcont : ContinuousOn H (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}))
    (hholo : DifferentiableOn ℂ H (ball 0 r ∩ {z : ℂ | 0 < z.im}))
    (hreal : ∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (H z).im = 0)
    (hupper : MapsTo H (ball 0 r ∩ {z : ℂ | 0 < z.im}) {z : ℂ | 0 < z.im})
    (hinj : InjOn H (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}))
    (hexp : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      H (stripExp s t) = -Complex.exp (-(Real.pi : ℂ) * g (stripPoint s t)))
    (hband : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (g (stripPoint s t)).im ∈ Icc 0 1) :
    ∃ c : ℝ,
      TendstoUniformlyOn (fun s t ↦ (g (stripPoint s t)).re - s)
        (fun _ ↦ c) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ (g (stripPoint s t)).im - t)
        (fun _ ↦ 0) atTop (Icc 0 1) := by
  obtain ⟨a, ha, hd⟩ := exists_pos_hasDerivAt_schwarzReflection hr hzero hcont hholo
    hreal hupper hinj
  have hexp' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      schwarzReflection H (stripExp s t) =
        -Complex.exp (-(Real.pi : ℂ) * g (stripPoint s t)) := by
    filter_upwards [hexp] with s hs t ht
    rw [schwarzReflection_of_im_nonneg (stripExp_im_nonneg ht)]
    exact hs t ht
  have hzero' : schwarzReflection H 0 = 0 := by
    rw [schwarzReflection_of_im_nonneg (by simp), hzero]
  exact ⟨-Real.log a / Real.pi, tendstoUniformlyOn_re_im_of_sub_stripPoint
    (tendstoUniformlyOn_sub_stripPoint_of_hasDerivAt ha hzero' hd hexp' hband)⟩

/-- Uniform convergence of the time coordinate identifies each of the two boundary lines,
as soon as their union is preserved. -/
theorem eventually_boundary_eq_of_tendstoUniformlyOn_im {g : ℂ → ℂ}
    (h : TendstoUniformlyOn (fun s t ↦ (g (stripPoint s t)).im - t)
      (fun _ ↦ 0) atTop (Icc 0 1))
    (hboundary : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (t = 0 ∨ t = 1) → (g (stripPoint s t)).im = 0 ∨ (g (stripPoint s t)).im = 1) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (t = 0 ∨ t = 1) → (g (stripPoint s t)).im = t := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one, hboundary]
    with s hs hb t ht hedge
  have hvalues := hb t ht hedge
  rcases hedge with he | he <;> rcases hvalues with hv | hv
  all_goals first
    | exact hv.trans he.symm
    | have hv' := hv
      rw [he] at hv'
      have hn := hs t ht
      norm_num [he, hv'] at hn

end JainFirst.Floer
