module

public import JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariant3Germ
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Conformal ends of the disc marked at 1 and -1

The full strip parametrization uses the exponential followed by the Cayley map.
Cutting it at lengths -1 and 1 gives disjoint closed half-strip images.
-/

public noncomputable section

open Bornology Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.Floer.UnaryStrip

/-- The output mark is at 1 and the input mark is at -1. -/
def canonicalDomain : PolygonDomain 1 where
  angle i := if i = 0 then 0 else Real.pi
  angle_nonneg := by
    intro i
    split <;> linarith [Real.pi_pos]
  angle_lt := by
    intro i
    split <;> linarith [Real.pi_pos]
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Real.pi_pos]

@[simp] theorem puncture_zero : canonicalDomain.puncture 0 = 1 := by
  simp [canonicalDomain, PolygonDomain.puncture]

@[simp] theorem puncture_one : canonicalDomain.puncture 1 = -1 := by
  simp [canonicalDomain, PolygonDomain.puncture]

private theorem mem_canonicalSurface {z : ℂ} :
    z ∈ canonicalDomain.surface ↔ z ∈ closedDisc ∧ z ≠ 1 ∧ z ≠ -1 := by
  constructor
  · intro hz
    exact ⟨hz.1, fun h ↦ hz.2 ⟨0, puncture_zero.trans h.symm⟩,
      fun h ↦ hz.2 ⟨1, puncture_one.trans h.symm⟩⟩
  · rintro ⟨hz, h₀, h₁⟩
    refine ⟨hz, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    · exact h₀ (hi.symm.trans puncture_zero)
    · exact h₁ (hi.symm.trans puncture_one)

private def toDisc (w : ℂ) : ℂ := (w - I) / (w + I)

private def fromDisc (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

private theorem toDisc_zero : toDisc 0 = -1 := by
  simp [toDisc, I_ne_zero]

private theorem fromDisc_mem {z : ℂ} (hz : z ∈ canonicalDomain.surface) :
    0 ≤ (fromDisc z).im := by
  obtain ⟨hz, h₀, _⟩ := mem_canonicalSurface.mp hz
  exact bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo ⟨hz, h₀⟩

private theorem fromDisc_ne_zero {z : ℂ} (hz : z ∈ canonicalDomain.surface) :
    fromDisc z ≠ 0 := by
  obtain ⟨_, h₀, h₁⟩ := mem_canonicalSurface.mp hz
  refine div_ne_zero (mul_ne_zero I_ne_zero ?_) (sub_ne_zero.mpr h₀.symm)
  intro h
  exact h₁ (by linear_combination h)

private theorem toDisc_fromDisc {z : ℂ} (hz : z ∈ canonicalDomain.surface) :
    toDisc (fromDisc z) = z := by
  obtain ⟨hz, h₀, _⟩ := mem_canonicalSurface.mp hz
  obtain ⟨w, hw, h⟩ := bijOn_sub_I_div_add_I_im_nonneg.surjOn
    (show z ∈ closedBall (0 : ℂ) 1 \ {1} from ⟨hz, h₀⟩)
  change toDisc w = z at h
  have hw' : fromDisc (toDisc w) = w :=
    I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hw)
  rw [← h, hw']

/-- The complete closed strip parametrizes the disc with both ends removed. -/
def fullStripChart (p : ℝ × ℝ) : ℂ := toDisc (stripExp p.1 p.2)

private theorem fullStripChart_mapsTo :
    MapsTo fullStripChart closedStrip canonicalDomain.surface := by
  intro p hp
  have h := bijOn_sub_I_div_add_I_im_nonneg.mapsTo
    (stripExp_im_nonneg (s := p.1) hp)
  change toDisc (stripExp p.1 p.2) ∈ closedBall (0 : ℂ) 1 \ {1} at h
  refine mem_canonicalSurface.mpr ⟨h.1, h.2, ?_⟩
  intro he
  have h0 : stripExp p.1 p.2 = 0 := injOn_sub_I_div_add_I
    (add_I_ne_zero_of_im_nonneg (stripExp_im_nonneg hp))
    (by simp [I_ne_zero])
    (show toDisc (stripExp p.1 p.2) = toDisc 0 by rwa [toDisc_zero])
  exact stripExp_ne_zero _ _ h0

private theorem fullStripChart_injOn : InjOn fullStripChart closedStrip := by
  intro p hp q hq h
  apply stripExp_injOn ⟨mem_univ _, hp⟩ ⟨mem_univ _, hq⟩
  exact injOn_sub_I_div_add_I
    (add_I_ne_zero_of_im_nonneg (stripExp_im_nonneg hp))
    (add_I_ne_zero_of_im_nonneg (stripExp_im_nonneg hq)) h

private theorem fullStripChart_on_inverse {z : ℂ} (hz : z ∈ canonicalDomain.surface) :
    fullStripChart ((stripLog (fromDisc z)).re, (stripLog (fromDisc z)).im) = z := by
  rw [fullStripChart, stripExp_stripLog (fromDisc_ne_zero hz), toDisc_fromDisc hz]

theorem fullStripChart_bijOn : BijOn fullStripChart closedStrip canonicalDomain.surface :=
  ⟨fullStripChart_mapsTo, fullStripChart_injOn, fun _ hz ↦
    ⟨_, stripLog_im_mem (fromDisc_mem hz), fullStripChart_on_inverse hz⟩⟩

private def shiftedComplexChart (a : ℝ) (z : ℂ) : ℂ :=
  toDisc (-Complex.exp (-(Real.pi : ℂ) * (z + (a : ℂ))))

private def shiftedStripChart (a : ℝ) (p : ℝ × ℝ) : ℂ :=
  shiftedComplexChart a (Complex.equivRealProdCLM.symm p)

private theorem shifted_point (a : ℝ) (p : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm p + (a : ℂ) = stripPoint (p.1 + a) p.2 := by
  simp [Complex.equivRealProdCLM_symm_apply, stripPoint, add_right_comm]

private theorem shiftedStripChart_apply (a : ℝ) (p : ℝ × ℝ) :
    shiftedStripChart a p = fullStripChart (p.1 + a, p.2) := by
  simp [shiftedStripChart, shiftedComplexChart, shifted_point, fullStripChart, stripExp]

private theorem analyticAt_shiftedComplexChart (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    AnalyticAt ℂ (shiftedComplexChart a) (Complex.equivRealProdCLM.symm p) := by
  let E : ℂ → ℂ := fun z ↦ -Complex.exp (-(Real.pi : ℂ) * (z + (a : ℂ)))
  have hE : AnalyticAt ℂ E (Complex.equivRealProdCLM.symm p) := by dsimp [E]; fun_prop
  have hden : E (Complex.equivRealProdCLM.symm p) + I ≠ 0 := by
    dsimp only [E]
    rw [shifted_point, ← stripExp]
    exact add_I_ne_zero_of_im_nonneg (stripExp_im_nonneg hp)
  exact (hE.sub analyticAt_const).div (hE.add analyticAt_const) hden

private theorem contDiffAt_shiftedStripChart (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    ContDiffAt ℝ ∞ (shiftedStripChart a) p :=
  ((analyticAt_shiftedComplexChart a hp).restrictScalars (𝕜 := ℝ)).contDiffAt.comp p
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt

private theorem shiftedStripChart_conformal (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    fderiv ℝ (shiftedStripChart a) p (0, 1) =
      I * fderiv ℝ (shiftedStripChart a) p (1, 0) := by
  have hg := (analyticAt_shiftedComplexChart a hp).differentiableAt.hasDerivAt.hasFDerivAt
  have h := (hg.restrictScalars ℝ).comp p Complex.equivRealProdCLM.symm.hasFDerivAt
  rw [show shiftedStripChart a = shiftedComplexChart a ∘ Complex.equivRealProdCLM.symm from rfl]
  rw [h.fderiv]
  simp [ContinuousLinearMap.comp_apply, Complex.equivRealProdCLM_symm_apply, smul_eq_mul]

private theorem shiftedStripChart_boundary (a : ℝ) {p : ℝ × ℝ}
    (hp : p.2 = 0 ∨ p.2 = 1) : shiftedStripChart a p ∈ discBoundary := by
  let w := stripExp (p.1 + a) p.2
  have hw : w = (w.re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using stripExp_im_eq_zero (s := p.1 + a) hp
  rw [shiftedStripChart_apply, mem_sphere_zero_iff_norm]
  change ‖toDisc w‖ = 1
  rw [hw]
  simpa only [toDisc, norm_div] using norm_sub_I_div_norm_add_I_ofReal w.re

private theorem shiftedStripChart_interior (a : ℝ) {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioo (0 : ℝ) 1) : shiftedStripChart a p ∈ openDisc := by
  rw [shiftedStripChart_apply, mem_ball_zero_iff]
  have hw := stripExp_im_pos (s := p.1 + a) hp
  exact (norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg hw.le)).mpr hw

private theorem tendstoUniformlyOn_input (a : ℝ) :
    TendstoUniformlyOn (fun s t ↦ shiftedStripChart a (s, t)) (fun _ ↦ (-1 : ℂ))
      atTop (Icc (0 : ℝ) 1) := by
  have hexp := tendstoUniformlyOn_stripExp (Icc (0 : ℝ) 1)
  rw [uniform_const_iff] at hexp ⊢
  have hshift : Tendsto (fun p : ℝ × ℝ ↦ (p.1 + a, p.2))
      (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) :=
    (tendsto_atTop_add_const_right _ a tendsto_fst).prodMk tendsto_snd
  have hC : Tendsto toDisc (𝓝 0) (𝓝 (-1 : ℂ)) := by
    rw [← toDisc_zero]
    exact (show ContinuousAt toDisc (0 : ℂ) from by
      change ContinuousAt (fun z : ℂ ↦ (z - I) / (z + I)) (0 : ℂ)
      simpa only [Complex.ofReal_zero] using continuousAt_sub_I_div_add_I (0 : ℝ)).tendsto
  simpa only [Function.comp_def, shiftedStripChart_apply, fullStripChart] using
    hC.comp (hexp.comp hshift)

private theorem tendstoUniformlyOn_output (a : ℝ) :
    TendstoUniformlyOn (fun s t ↦ shiftedStripChart a (s, t)) (fun _ ↦ (1 : ℂ))
      atBot (Icc (0 : ℝ) 1) := by
  rw [uniform_const_iff]
  have hs : Tendsto (fun p : ℝ × ℝ ↦ p.1 + a)
      (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) atBot :=
    tendsto_atBot_add_const_right _ a tendsto_fst
  have he : Tendsto (fun p : ℝ × ℝ ↦ stripExp (p.1 + a) p.2)
      (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa only [Function.comp_def, norm_stripExp] using
      Real.tendsto_exp_atTop.comp (hs.const_mul_atBot_of_neg (neg_neg_of_pos Real.pi_pos))
  simpa only [Function.comp_def, shiftedStripChart_apply, fullStripChart, toDisc] using
    tendsto_sub_I_div_add_I_cobounded.comp he

private theorem norm_fromDisc (z : ℂ) :
    ‖fromDisc z‖ = ‖1 + z‖ / ‖1 - z‖ := by
  simp [fromDisc]

private theorem shiftedStripChart_on_inverse (a : ℝ) {z : ℂ} (hz : z ∈ canonicalDomain.surface) :
    shiftedStripChart a ((stripLog (fromDisc z)).re - a, (stripLog (fromDisc z)).im) = z := by
  simpa only [shiftedStripChart_apply, sub_add_cancel] using fullStripChart_on_inverse hz

private theorem input_neighborhood :
    shiftedStripChart 1 '' endHalfStrip false ∈ 𝓝[canonicalDomain.surface] (-1 : ℂ) := by
  let G : Set ℂ := {z | ‖1 + z‖ < Real.exp (-Real.pi) * ‖1 - z‖}
  have hG : IsOpen G := isOpen_lt (continuous_const.add continuous_id).norm
    (continuous_const.mul (continuous_const.sub continuous_id).norm)
  have hG₁ : (-1 : ℂ) ∈ G := by
    change ‖(1 : ℂ) + -1‖ < Real.exp (-Real.pi) * ‖(1 : ℂ) - -1‖
    rw [add_neg_cancel, norm_zero]
    exact mul_pos (Real.exp_pos _) (norm_pos_iff.mpr (by norm_num))
  filter_upwards [nhdsWithin_le_nhds (hG.mem_nhds hG₁), self_mem_nhdsWithin] with z hzG hz
  have hden := norm_pos_iff.mpr (sub_ne_zero.mpr (mem_canonicalSurface.mp hz).2.1.symm)
  have hratio : ‖fromDisc z‖ < Real.exp (-Real.pi) := by
    rw [norm_fromDisc, div_lt_iff₀ hden]
    exact hzG
  have hlog := Real.log_lt_log (norm_pos_iff.mpr (fromDisc_ne_zero hz)) hratio
  rw [Real.log_exp] at hlog
  have hlen : 1 < (stripLog (fromDisc z)).re := by
    rw [stripLog_re, lt_div_iff₀ Real.pi_pos]
    linarith
  refine ⟨((stripLog (fromDisc z)).re - 1, (stripLog (fromDisc z)).im), ?_,
    shiftedStripChart_on_inverse 1 hz⟩
  change 0 ≤ (stripLog (fromDisc z)).re - 1 ∧ (stripLog (fromDisc z)).im ∈ Icc 0 1
  exact ⟨sub_nonneg.mpr hlen.le, stripLog_im_mem (fromDisc_mem hz)⟩

private theorem output_neighborhood :
    shiftedStripChart (-1) '' endHalfStrip true ∈ 𝓝[canonicalDomain.surface] (1 : ℂ) := by
  let G : Set ℂ := {z | Real.exp Real.pi * ‖1 - z‖ < ‖1 + z‖}
  have hG : IsOpen G := isOpen_lt
    (continuous_const.mul (continuous_const.sub continuous_id).norm)
    (continuous_const.add continuous_id).norm
  have hG₀ : (1 : ℂ) ∈ G := by
    change Real.exp Real.pi * ‖(1 : ℂ) - 1‖ < ‖(1 : ℂ) + 1‖
    rw [sub_self, norm_zero, mul_zero]
    exact norm_pos_iff.mpr (by norm_num)
  filter_upwards [nhdsWithin_le_nhds (hG.mem_nhds hG₀), self_mem_nhdsWithin] with z hzG hz
  have hden := norm_pos_iff.mpr (sub_ne_zero.mpr (mem_canonicalSurface.mp hz).2.1.symm)
  have hratio : Real.exp Real.pi < ‖fromDisc z‖ := by
    rw [norm_fromDisc, lt_div_iff₀ hden]
    exact hzG
  have hlog := Real.log_lt_log (Real.exp_pos Real.pi) hratio
  rw [Real.log_exp] at hlog
  have hlen : (stripLog (fromDisc z)).re < -1 := by
    rw [stripLog_re, div_lt_iff₀ Real.pi_pos]
    linarith
  refine ⟨((stripLog (fromDisc z)).re - (-1), (stripLog (fromDisc z)).im), ?_,
    shiftedStripChart_on_inverse (-1) hz⟩
  change (stripLog (fromDisc z)).re - (-1) ≤ 0 ∧ (stripLog (fromDisc z)).im ∈ Icc 0 1
  exact ⟨sub_nonpos.mpr hlen.le, stripLog_im_mem (fromDisc_mem hz)⟩

/-- The fixed length offset used for each truncated end. -/
def endOffset (i : Fin 2) : ℝ := if i = 0 then -1 else 1

/-- The two actual half-strip charts for the canonical unary domain. -/
def canonicalEndChart (i : Fin 2) : StripLikeEnd canonicalDomain i where
  toFun := shiftedStripChart (endOffset i)
  smooth := fun p hp ↦ (contDiffAt_shiftedStripChart (endOffset i) hp.2).contDiffWithinAt
  inj := by
    intro p hp q hq h
    rw [shiftedStripChart_apply, shiftedStripChart_apply] at h
    have h' := fullStripChart_injOn (show (p.1 + endOffset i, p.2) ∈ closedStrip from hp.2)
      (show (q.1 + endOffset i, q.2) ∈ closedStrip from hq.2) h
    have ht := congrArg Prod.snd h'
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h')) ht
  boundary := fun _ _ ht ↦ shiftedStripChart_boundary (endOffset i) ht
  mapsTo_surface := fun p hp ↦ by
    rw [shiftedStripChart_apply]
    exact fullStripChart_mapsTo (show (p.1 + endOffset i, p.2) ∈ closedStrip from hp.2)
  mapsTo_interior := fun p hp ↦
    shiftedStripChart_interior (endOffset i) ((mem_interior_endHalfStrip_iff _ _).mp hp).2
  conformal := fun p hp ↦
    shiftedStripChart_conformal (endOffset i)
      (show p ∈ closedStrip from Ioo_subset_Icc_self ((mem_interior_endHalfStrip_iff _ _).mp hp).2)
  tendsTo_puncture := by
    fin_cases i
    · simpa [endOffset, endFilter] using tendstoUniformlyOn_output (-1)
    · simpa [endOffset, endFilter] using tendstoUniformlyOn_input 1
  neighborhood := by
    fin_cases i
    · simpa [endOffset] using output_neighborhood
    · simpa [endOffset] using input_neighborhood

theorem canonicalEndChart_apply (i : Fin 2) (p : ℝ × ℝ) :
    (canonicalEndChart i).toFun p = fullStripChart (p.1 + endOffset i, p.2) :=
  shiftedStripChart_apply (endOffset i) p

/-- The two closed end images are separated by an open central band. -/
theorem canonicalEndChart_separated :
    Pairwise fun i j : Fin 2 ↦
      Disjoint ((canonicalEndChart i).toFun '' endHalfStrip (decide (i = 0)))
        ((canonicalEndChart j).toFun '' endHalfStrip (decide (j = 0))) := by
  have h : Disjoint ((canonicalEndChart 0).toFun '' endHalfStrip true)
      ((canonicalEndChart 1).toFun '' endHalfStrip false) := by
    rw [Set.disjoint_left]
    rintro z ⟨p, hp, hpz⟩ ⟨q, hq, hqz⟩
    have hchart := hpz.trans hqz.symm
    rw [canonicalEndChart_apply, canonicalEndChart_apply] at hchart
    have hpoints := fullStripChart_injOn
      (show (p.1 + endOffset 0, p.2) ∈ closedStrip from hp.2)
      (show (q.1 + endOffset 1, q.2) ∈ closedStrip from hq.2) hchart
    have hlen : p.1 - 1 = q.1 + 1 := by
      simpa [endOffset, sub_eq_add_neg] using congrArg Prod.fst hpoints
    linarith [show p.1 ≤ 0 from hp.1, show 0 ≤ q.1 from hq.1]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simpa using h
  · simpa using h.symm
  · exact (hij rfl).elim

private theorem fixes_marks_real_blaschke (f : DiscAutomorphism)
    (h₀ : f.toFun 1 = 1) (h₁ : f.toFun (-1) = -1) :
    ∃ r : ℝ, |r| < 1 ∧
      EqOn f.toFun (fun z ↦ (z - (r : ℂ)) / (1 - (r : ℂ) * z)) closedDisc := by
  obtain ⟨u, a, ha⟩ := f.exists_blaschkeFactor
  have hform (z : ℂ) (hz : z ∈ closedDisc) :
      f.toFun z = (u : ℂ) * ((z - (a : ℂ)) / (1 - (starRingEnd ℂ) (a : ℂ) * z)) := by
    simpa only [blaschkeFactor_of_norm_lt_one a.norm_lt_one] using ha hz
  have hden {z : ℂ} (hz : z ∈ closedDisc) :
      1 - (starRingEnd ℂ) (a : ℂ) * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz) a.norm_lt_one
  have hm₀ : (1 : ℂ) ∈ closedDisc := by simp
  have hm₁ : (-1 : ℂ) ∈ closedDisc := by simp
  have hplus : (u : ℂ) * (1 - (a : ℂ)) = 1 * (1 - (starRingEnd ℂ) (a : ℂ) * 1) := by
    apply (div_eq_iff (hden hm₀)).mp
    simpa only [mul_div_assoc] using (hform 1 hm₀).symm.trans h₀
  have hminus : (u : ℂ) * (-1 - (a : ℂ)) =
      (-1 : ℂ) * (1 - (starRingEnd ℂ) (a : ℂ) * (-1)) := by
    apply (div_eq_iff (hden hm₁)).mp
    simpa only [mul_div_assoc] using (hform (-1) hm₁).symm.trans h₁
  have htwo : (2 : ℂ) * ((u : ℂ) - 1) = 0 := by
    linear_combination hplus - hminus
  have hu : (u : ℂ) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp htwo).resolve_left two_ne_zero)
  have hc : (starRingEnd ℂ) (a : ℂ) = (a : ℂ) := by
    rw [hu] at hplus
    linear_combination hplus
  have haim : (a : ℂ).im = 0 := by
    have hh : -(a : ℂ).im = (a : ℂ).im := congrArg Complex.im hc
    linarith
  let r := (a : ℂ).re
  have hr : (r : ℂ) = (a : ℂ) := by
    apply Complex.ext
    · simp [r]
    · change 0 = (a : ℂ).im
      exact haim.symm
  refine ⟨r, ?_, ?_⟩
  · simpa [← hr, Complex.norm_real, Real.norm_eq_abs] using a.norm_lt_one
  · intro z hz
    rw [hform z hz, hu, one_mul, hc, hr]

private theorem toDisc_transport (f : DiscAutomorphism) {r : ℝ} (hr : |r| < 1)
    (hf : EqOn f.toFun (fun z ↦ (z - (r : ℂ)) / (1 - (r : ℂ) * z)) closedDisc)
    {w : ℂ} (hw : 0 ≤ w.im) :
    f.toFun (toDisc w) = toDisc ((((1 - r) / (1 + r) : ℝ) : ℂ) * w) := by
  let scale := (1 - r) / (1 + r)
  have hrs := abs_lt.mp hr
  have hr₀ : 0 < 1 + r := by linarith [hrs.1]
  have hScale : 0 < scale := div_pos (by linarith [hrs.2]) hr₀
  have hScalerReal : scale * (1 + r) = 1 - r := div_mul_cancel₀ _ (ne_of_gt hr₀)
  have hScaler : (scale : ℂ) * (1 + (r : ℂ)) = 1 - (r : ℂ) := by
    exact_mod_cast hScalerReal
  have hw' : 0 ≤ ((scale : ℂ) * w).im := by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using mul_nonneg hScale.le hw
  have hden := add_I_ne_zero_of_im_nonneg hw
  have hden' := add_I_ne_zero_of_im_nonneg hw'
  have hz : toDisc w ∈ closedDisc :=
    (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  have hr' : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hr
  have hden₀ : 1 - (r : ℂ) * toDisc w ≠ 0 := by
    simpa only [Complex.conj_ofReal] using
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz) hr'
  have hC : toDisc w * (w + I) = w - I := div_mul_cancel₀ _ hden
  have hnum : (toDisc w - (r : ℂ)) * (w + I) =
      (1 + (r : ℂ)) * ((scale : ℂ) * w - I) := by
    linear_combination hC - w * hScaler
  have hdenC : (1 - (r : ℂ) * toDisc w) * (w + I) =
      (1 + (r : ℂ)) * ((scale : ℂ) * w + I) := by
    linear_combination -(r : ℂ) * hC - w * hScaler
  rw [hf hz]
  change (toDisc w - (r : ℂ)) / (1 - (r : ℂ) * toDisc w) =
    ((scale : ℂ) * w - I) / ((scale : ℂ) * w + I)
  apply (div_eq_div_iff hden₀ hden').mpr
  apply mul_right_cancel₀ hden
  calc
    (toDisc w - (r : ℂ)) * ((scale : ℂ) * w + I) * (w + I) =
        ((toDisc w - (r : ℂ)) * (w + I)) * ((scale : ℂ) * w + I) := by ring
    _ = ((scale : ℂ) * w - I) * ((1 - (r : ℂ) * toDisc w) * (w + I)) := by
      rw [hnum, hdenC]
      ring
    _ = ((scale : ℂ) * w - I) * (1 - (r : ℂ) * toDisc w) * (w + I) := by ring

private theorem stripExp_translate {scale : ℝ} (hScale : 0 < scale) (s t : ℝ) :
    stripExp (s + (-Real.log scale / Real.pi)) t = (scale : ℂ) * stripExp s t := by
  let Δ : ℝ := -Real.log scale / Real.pi
  have hΔ : -Real.pi * Δ = Real.log scale := by
    dsimp [Δ]
    field_simp [Real.pi_ne_zero]
  have hΔC : -(Real.pi : ℂ) * (Δ : ℂ) = (Real.log scale : ℂ) := by
    exact_mod_cast hΔ
  have hp : stripPoint (s + Δ) t = stripPoint s t + (Δ : ℂ) := by
    simp [stripPoint, add_right_comm]
  change -Complex.exp (-(Real.pi : ℂ) * stripPoint (s + Δ) t) =
    (scale : ℂ) * -Complex.exp (-(Real.pi : ℂ) * stripPoint s t)
  rw [hp, mul_add, hΔC, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hScale]
  ring

/-- An automorphism preserving the two labelled marks acts by a single length
translation on the entire closed strip. -/
theorem canonicalFullStrip_equivariant (f : DiscAutomorphism)
    (h : ∀ i, f.toFun (canonicalDomain.puncture i) = canonicalDomain.puncture i) :
    ∃ shift : ℝ, ∀ p ∈ closedStrip,
      f.toFun (fullStripChart p) = fullStripChart (p.1 + shift, p.2) := by
  obtain ⟨r, hr, hf⟩ := fixes_marks_real_blaschke f
    (by simpa only [puncture_zero] using h 0)
    (by simpa only [puncture_one] using h 1)
  let scale := (1 - r) / (1 + r)
  have hrs := abs_lt.mp hr
  have hScale : 0 < scale := div_pos (by linarith [hrs.2]) (by linarith [hrs.1])
  refine ⟨-Real.log scale / Real.pi, ?_⟩
  intro p hp
  change f.toFun (toDisc (stripExp p.1 p.2)) =
    toDisc (stripExp (p.1 + (-Real.log scale / Real.pi)) p.2)
  rw [stripExp_translate hScale]
  exact toDisc_transport f hr hf (stripExp_im_nonneg hp)

/-- The canonical pair satisfies the unary end-germ formula for every
automorphism of the labelled domain. -/
theorem canonicalEndChart_germ (f : DiscAutomorphism)
    (h : ∀ i, f.toFun (canonicalDomain.puncture i) = canonicalDomain.puncture i)
    (i : Fin 2) :
    ∃ shift cutoff : ℝ, 0 ≤ cutoff ∧
      ∀ p ∈ endHalfStrip (decide (i = 0)),
        (if i = 0 then p.1 ≤ -cutoff else cutoff ≤ p.1) →
        (p.1 + shift, p.2) ∈ endHalfStrip (decide (i = 0)) ∧
        f.toFun ((canonicalEndChart i).toFun p) =
          (canonicalEndChart i).toFun (p.1 + shift, p.2) := by
  obtain ⟨shift, hshift⟩ := canonicalFullStrip_equivariant f h
  refine ⟨shift, |shift|, abs_nonneg _, ?_⟩
  intro p hp hdeep
  constructor
  · refine ⟨?_, hp.2⟩
    by_cases hi : i = 0
    · have hlen : p.1 ≤ -|shift| := by simpa [hi] using hdeep
      have hlen' : p.1 + shift ≤ 0 := by linarith [le_abs_self shift]
      simpa [hi] using hlen'
    · have hlen : |shift| ≤ p.1 := by simpa [hi] using hdeep
      have hlen' : 0 ≤ p.1 + shift := by linarith [neg_abs_le shift]
      simpa [hi] using hlen'
  · calc
      f.toFun ((canonicalEndChart i).toFun p) =
          fullStripChart (p.1 + endOffset i + shift, p.2) := by
        rw [canonicalEndChart_apply]
        exact hshift (p.1 + endOffset i, p.2) hp.2
      _ = (canonicalEndChart i).toFun (p.1 + shift, p.2) := by
        rw [canonicalEndChart_apply]
        simp [add_right_comm]


end JainFirst.Floer.UnaryStrip
