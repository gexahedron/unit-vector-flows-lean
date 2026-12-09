module

public import JainFirst.Unconditional.Polygon.Caps.CapEndInsertion
public import JainFirst.Floer.Cards.ClassInvariant3Log
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import JainFirst.Unconditional.Polygon.Caps.CapSobolev
import all JainFirst.Floer.Cards.ClassInvariant3Log

/-!
# Inverse coordinates of a cap end (support for Seidel (8.15)–(8.18) on caps)

A cap end `a` of a once-punctured domain is read through a complex *displacement* `A` on the cap
surface (smooth, in the closed upper half plane, injective) with `A (a (s, t)) = stripExp s t` on
the closed end: the strip coordinate is then `Γ₀ z = (stripLog (A z))` (`Re = −log ‖A z‖ / π`). At a
zero of `A` (the filled puncture of the polygon, an ordinary cap point) this coordinate is singular;
`EndInverse.ofDisplacement` composes `Γ₀` with a smooth retraction `capRetraction` of the strip which
is the identity on `{s ≤ 1}` and the constant `(2, 1/2)` on `{s ≥ 3}`, giving an `EndInverse` that
inverts the WHOLE closed end (`ofDisplacement_end`).
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Real Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface

/-- The weight of the retraction: `1` on `s ≤ 1`, `0` on `s ≥ 3`. -/
@[expose] def capRetractionWeight (s : ℝ) : ℝ := Real.smoothTransition ((3 - s) / 2)

theorem capRetractionWeight_of_le {s : ℝ} (hs : s ≤ 1) : capRetractionWeight s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem capRetractionWeight_of_ge {s : ℝ} (hs : 3 ≤ s) : capRetractionWeight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem contDiff_capRetractionWeight : ContDiff ℝ ∞ capRetractionWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- **The strip retraction**: the identity on `{s ≤ 1}`, constant `(2, 1/2)` on `{s ≥ 3}`. -/
@[expose] def capRetraction (q : ℝ × ℝ) : ℝ × ℝ :=
  (capRetractionWeight q.1 * q.1 + (1 - capRetractionWeight q.1) * 2,
    capRetractionWeight q.1 * q.2 + (1 - capRetractionWeight q.1) * (1 / 2))

theorem capRetraction_of_le {q : ℝ × ℝ} (hq : q.1 ≤ 1) : capRetraction q = q := by
  rw [capRetraction, capRetractionWeight_of_le hq]
  ext <;> simp

theorem capRetraction_of_ge {q : ℝ × ℝ} (hq : 3 ≤ q.1) : capRetraction q = (2, 1 / 2) := by
  rw [capRetraction, capRetractionWeight_of_ge hq]
  ext <;> simp

theorem contDiff_capRetraction : ContDiff ℝ ∞ capRetraction := by
  have hw : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ capRetractionWeight q.1) :=
    contDiff_capRetractionWeight.comp contDiff_fst
  exact ((hw.mul contDiff_fst).add ((contDiff_const.sub hw).mul contDiff_const)).prodMk
    ((hw.mul contDiff_snd).add ((contDiff_const.sub hw).mul contDiff_const))

theorem capRetractionWeight_mem (s : ℝ) : capRetractionWeight s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem capRetraction_mem_closedStrip {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    capRetraction q ∈ closedStrip := by
  obtain ⟨h0, h1⟩ := capRetractionWeight_mem q.1
  obtain ⟨hq0, hq1⟩ := hq
  constructor
  · change 0 ≤ capRetractionWeight q.1 * q.2 + (1 - capRetractionWeight q.1) * (1 / 2)
    nlinarith
  · change capRetractionWeight q.1 * q.2 + (1 - capRetractionWeight q.1) * (1 / 2) ≤ 1
    nlinarith

theorem pos_of_capRetraction_pos {q : ℝ × ℝ} (hq : 0 < q.1) : 0 < (capRetraction q).1 := by
  obtain ⟨h0, h1⟩ := capRetractionWeight_mem q.1
  change 0 < capRetractionWeight q.1 * q.1 + (1 - capRetractionWeight q.1) * 2
  rcases eq_or_lt_of_le h1 with he | hlt
  · rw [he]; linarith
  · nlinarith

theorem rotated_mem_slitPlane'' {u : ℂ} (hu : 0 ≤ u.im) (hne : u ≠ 0) :
    -Complex.I * u ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  by_cases hi : u.im = 0
  · right
    have hre : u.re ≠ 0 := fun h ↦ hne (Complex.ext h hi)
    simpa using hre
  · left
    simpa using lt_of_le_of_ne hu (Ne.symm hi)

theorem contDiffAt_stripLog_comp {A : ℂ → ℂ} {z : ℂ} (hA : ContDiffAt ℝ ∞ A z)
    (him : 0 ≤ (A z).im) (hne : A z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w ↦ Complex.equivRealProdCLM (stripLog (A w))) z := by
  have hlog := ((analyticAt_clog (rotated_mem_slitPlane'' him hne)).restrictScalars
    (𝕜 := ℝ)).contDiffAt.comp z (contDiffAt_const.mul hA :
      ContDiffAt ℝ ∞ (fun q ↦ -Complex.I * A q) z)
  have hl : ContDiffAt ℝ ∞ (fun q ↦ stripLog (A q)) z := by
    unfold stripLog
    exact (hlog.neg.div_const _).add contDiffAt_const
  exact Complex.equivRealProdCLM.contDiff.contDiffAt.comp z hl

theorem equivRealProd_stripLog_stripExp {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    Complex.equivRealProdCLM (stripLog (stripExp q.1 q.2)) = q := by
  rw [stripLog_stripExp hq]
  have heq : stripPoint q.1 q.2 = Complex.equivRealProdCLM.symm q := by
    apply Complex.ext <;> simp [stripPoint]
  rw [heq, ContinuousLinearEquiv.apply_symm_apply]

theorem stripExp_ne_zero' (s t : ℝ) : stripExp s t ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_stripExp', norm_zero] at this
  exact (Real.exp_pos _).ne' this

/-- The data of a cap end read through a displacement. -/
structure CapDisplacement {d : Domain 0} (a : StripLikeEnd d 0) where
  /-- The displacement. -/
  toFun : ℂ → ℂ
  smooth : ∀ z ∈ d.surface, ContDiffAt ℝ ∞ toFun z
  im_nonneg : ∀ z ∈ d.surface, 0 ≤ (toFun z).im
  injOn : InjOn toFun d.surface
  on_end : ∀ q ∈ endHalfStrip true, toFun (a.toFun q) = stripExp q.1 q.2

namespace CapDisplacement

variable {d : Domain 0} {a : StripLikeEnd d 0} (A : CapDisplacement a)

/-- The inverse coordinate: the retraction of `stripLog ∘ A`, constant at the zeros of `A`. -/
@[expose] def inverse (z : ℂ) : ℝ × ℝ :=
  if A.toFun z = 0 then (2, 1 / 2) else capRetraction (Complex.equivRealProdCLM (stripLog (A.toFun z)))

theorem deep_near_zero {z : ℂ} (hz : z ∈ d.surface) (h0 : A.toFun z = 0) :
    ∀ᶠ w in 𝓝 z, A.toFun w ≠ 0 →
      3 ≤ (Complex.equivRealProdCLM (stripLog (A.toFun w))).1 := by
  have hc : ContinuousAt A.toFun z := (A.smooth z hz).continuousAt
  have hpos : (0 : ℝ) < Real.exp (-3 * π) := Real.exp_pos _
  have hev : ∀ᶠ w in 𝓝 z, ‖A.toFun w‖ < Real.exp (-3 * π) := by
    have := hc.norm.eventually (gt_mem_nhds (show ‖A.toFun z‖ < Real.exp (-3 * π) by
      rw [h0, norm_zero]; exact hpos))
    exact this
  filter_upwards [hev] with w hw hne
  change 3 ≤ (stripLog (A.toFun w)).re
  rw [stripLog_re]
  have hn : 0 < ‖A.toFun w‖ := norm_pos_iff.2 hne
  have hl : Real.log ‖A.toFun w‖ < -3 * π := by
    rw [← Real.log_exp (-3 * π)]
    exact Real.log_lt_log hn hw
  rw [le_div_iff₀ Real.pi_pos]
  linarith

theorem inverse_eventually_const {z : ℂ} (hz : z ∈ d.surface) (h0 : A.toFun z = 0) :
    A.inverse =ᶠ[𝓝 z] fun _ ↦ ((2 : ℝ), (1 / 2 : ℝ)) := by
  filter_upwards [A.deep_near_zero hz h0] with w hw
  unfold inverse
  split_ifs with h
  · rfl
  · exact capRetraction_of_ge (hw h)

theorem inverse_contDiffAt {z : ℂ} (hz : z ∈ d.surface) : ContDiffAt ℝ ∞ A.inverse z := by
  by_cases h0 : A.toFun z = 0
  · exact contDiffAt_const.congr_of_eventuallyEq (A.inverse_eventually_const hz h0)
  · have hc : ContinuousAt A.toFun z := (A.smooth z hz).continuousAt
    have hne : ∀ᶠ w in 𝓝 z, A.toFun w ≠ 0 := hc.eventually_ne h0
    have h := contDiff_capRetraction.contDiffAt.comp z
      (contDiffAt_stripLog_comp (A.smooth z hz) (A.im_nonneg z hz) h0)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hne] with w hw
    unfold inverse
    simp only [hw, ↓reduceIte]
    rfl

theorem inverse_mem_closedStrip {z : ℂ} (hz : z ∈ d.surface) : A.inverse z ∈ closedStrip := by
  unfold inverse
  split_ifs
  · exact ⟨by norm_num, by norm_num⟩
  · apply capRetraction_mem_closedStrip
    exact ⟨stripLog_im_mem (A.im_nonneg z hz) |>.1, stripLog_im_mem (A.im_nonneg z hz) |>.2⟩

/-- `A.inverse` inverts the whole closed end. -/
theorem inverse_end {q : ℝ × ℝ} (hq : q ∈ endHalfStrip true) : A.inverse (a.toFun q) = q := by
  have hqs : q ∈ closedStrip := hq.2
  unfold inverse
  rw [A.on_end q hq]
  simp only [stripExp_ne_zero', ↓reduceIte]
  rw [equivRealProd_stripLog_stripExp hqs,
    capRetraction_of_le (by have := hq.1; simp only [ite_true] at this; linarith)]

theorem inverse_back {z : ℂ} (hz : z ∈ d.surface)
    (hT : A.inverse z ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0))) :
    a.toFun (A.inverse z) = z := by
  have hT' : (A.inverse z).1 ≤ 0 := by
    have := hT.1
    simpa using this
  unfold inverse at hT' ⊢
  split_ifs at hT' ⊢ with h0
  · norm_num at hT'
  · set q := Complex.equivRealProdCLM (stripLog (A.toFun z)) with hqdef
    have hq1 : q.1 ≤ 0 := by
      by_contra hpos
      exact (not_lt.2 hT') (pos_of_capRetraction_pos (lt_of_not_ge hpos))
    rw [capRetraction_of_le (by linarith)]
    have hqs : q ∈ closedStrip :=
      ⟨stripLog_im_mem (A.im_nonneg z hz) |>.1, stripLog_im_mem (A.im_nonneg z hz) |>.2⟩
    have hqE : q ∈ endHalfStrip true := ⟨by simpa using hq1, hqs⟩
    have hqE' : q ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by simpa using hqE
    apply A.injOn (a.mapsTo_surface hqE') hz
    rw [A.on_end q hqE]
    exact stripExp_stripLog h0

/-- **The end inverse of a cap end read through a displacement.** -/
@[expose] def endInverse : EndInverse a where
  toFun := A.inverse
  smooth _ hz := A.inverse_contDiffAt hz
  strip _ hz := A.inverse_mem_closedStrip hz
  inv _ hq := A.inverse_end (interior_subset (s := endHalfStrip (decide ((0 : Fin (0 + 1)) = 0))) hq)
  back _ hz hT := A.inverse_back hz hT

theorem endInverse_end {q : ℝ × ℝ} (hq : q ∈ endHalfStrip true) :
    A.endInverse.toFun (a.toFun q) = q :=
  A.inverse_end hq

end CapDisplacement

end JainFirst.Unconditional.Polygon.Caps
