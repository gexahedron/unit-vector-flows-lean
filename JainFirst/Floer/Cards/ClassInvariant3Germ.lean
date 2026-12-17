module

public import JainFirst.Floer.Cards.ClassInvariant3Log
public import JainFirst.Floer.Cards.ClassInvariant2Ends
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-!
# Exponential compression of closed strip transitions

The exponential of a transition in the logarithmic coordinate extends by zero at the
puncture. Uniform escape of the length coordinate proves continuity there. All the
remaining half-disc properties follow from the closed strip properties of the transition.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

private theorem stripPoint_re_im (z : ℂ) : stripPoint z.re z.im = z := by
  simp [stripPoint]

private theorem norm_stripExp (s t : ℝ) :
    ‖stripExp s t‖ = Real.exp (-Real.pi * s) := by
  simp [stripExp, stripPoint, Complex.norm_exp]

private theorem stripExp_ne_zero (s t : ℝ) : stripExp s t ≠ 0 :=
  neg_ne_zero.mpr (Complex.exp_ne_zero _)

private theorem stripExp_im_pos {s t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < (stripExp s t).im := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
    (mul_lt_of_lt_one_right Real.pi_pos ht.2)
  simpa [stripExp, stripPoint, Complex.exp_im, neg_mul, Real.sin_neg] using
    mul_pos (Real.exp_pos (-Real.pi * s)) hs

private theorem stripExp_im_eq_zero {s t : ℝ} (ht : t = 0 ∨ t = 1) :
    (stripExp s t).im = 0 := by
  rcases ht with rfl | rfl <;>
    simp [stripExp, stripPoint, Complex.exp_im, Real.sin_neg]

private theorem stripLog_boundary {z : ℂ} (hz : z.im = 0) (hne : z ≠ 0) :
    (stripLog z).im = 0 ∨ (stripLog z).im = 1 := by
  have hb := stripLog_im_mem hz.ge
  by_contra! hh
  have hp := stripExp_im_pos (s := (stripLog z).re)
    ⟨lt_of_le_of_ne hb.1 hh.1.symm, lt_of_le_of_ne hb.2 hh.2⟩
  rw [stripExp_stripLog hne, hz] at hp
  exact (lt_irrefl 0) hp

/-- Compress a closed positive strip transition and assign zero at the puncture. -/
def compressedStripTransition (g : ℂ → ℂ) : ℂ → ℂ :=
  Function.update (fun z ↦ stripExp (g (stripLog z)).re (g (stripLog z)).im) 0 0

/-- The compressed transition fixes zero. -/
@[simp] theorem compressedStripTransition_zero (g : ℂ → ℂ) :
    compressedStripTransition g 0 = 0 := by
  simp [compressedStripTransition]

/-- Away from the puncture, compression is the exponential of the actual transition. -/
theorem compressedStripTransition_of_ne {g : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) :
    compressedStripTransition g z =
      stripExp (g (stripLog z)).re (g (stripLog z)).im := by
  simp [compressedStripTransition, hz]

/-- Every continuous injective holomorphic closed strip transition escaping uniformly at
the positive end has a continuous injective holomorphic compressed half-disc germ.
All strip assumptions are explicit and concern a finite tail of the original transition. -/
theorem exists_compressedStripTransition_germ {g : ℂ → ℂ} {R : ℝ}
    (hcont : ContinuousOn g {z | R ≤ z.re ∧ z.im ∈ Icc (0 : ℝ) 1})
    (hholo : ∀ z, R ≤ z.re → z.im ∈ Ioo (0 : ℝ) 1 → DifferentiableAt ℂ g z)
    (hband : ∀ z, R ≤ z.re → z.im ∈ Icc (0 : ℝ) 1 →
      (g z).im ∈ Icc (0 : ℝ) 1)
    (hinterior : ∀ z, R ≤ z.re → z.im ∈ Ioo (0 : ℝ) 1 →
      (g z).im ∈ Ioo (0 : ℝ) 1)
    (hboundary : ∀ z, R ≤ z.re → z.im ∈ Icc (0 : ℝ) 1 →
      (z.im = 0 ∨ z.im = 1) → (g z).im = 0 ∨ (g z).im = 1)
    (hinj : InjOn g {z | R ≤ z.re ∧ z.im ∈ Icc (0 : ℝ) 1})
    (hescape : ∀ B : ℝ, ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      B < (g (stripPoint s t)).re) :
    ∃ r > 0,
      ContinuousOn (compressedStripTransition g) (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) ∧
      DifferentiableOn ℂ (compressedStripTransition g)
        (ball 0 r ∩ {z : ℂ | 0 < z.im}) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 → (compressedStripTransition g z).im = 0) ∧
      MapsTo (compressedStripTransition g) (ball 0 r ∩ {z : ℂ | 0 < z.im})
        {z : ℂ | 0 < z.im} ∧
      InjOn (compressedStripTransition g) (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) ∧
      (∀ s t, t ∈ Icc (0 : ℝ) 1 → compressedStripTransition g (stripExp s t) =
        -Complex.exp (-(Real.pi : ℂ) * g (stripPoint s t))) := by
  classical
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhdsWithin_iff.mp
    (tendsto_stripLog_re.eventually (eventually_ge_atTop R))
  have htail {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hne : z ≠ 0)
      (hi : 0 ≤ z.im) : R ≤ (stripLog z).re ∧ (stripLog z).im ∈ Icc (0 : ℝ) 1 :=
    ⟨hR ⟨hz, hne⟩, stripLog_im_mem hi⟩
  have hescapeLog : Tendsto (fun z : ℂ ↦ (g (stripLog z)).re)
      (𝓝[{z : ℂ | 0 ≤ z.im} \ {0}] 0) atTop := by
    apply Filter.tendsto_atTop.mpr
    intro B
    obtain ⟨A, hA⟩ := eventually_atTop.mp (hescape B)
    have hl := (tendsto_stripLog_re.eventually (eventually_ge_atTop A)).filter_mono
      (nhdsWithin_mono 0 (show {z : ℂ | 0 ≤ z.im} \ {0} ⊆ {0}ᶜ from
        fun _ hz ↦ hz.2))
    filter_upwards [hl, self_mem_nhdsWithin] with z hz hi
    have he := hA _ hz _ (stripLog_im_mem hi.1)
    simpa only [stripPoint_re_im] using he.le
  have hlimit : Tendsto
      (fun z : ℂ ↦ stripExp (g (stripLog z)).re (g (stripLog z)).im)
      (𝓝[{z : ℂ | 0 ≤ z.im} \ {0}] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_stripExp]
    exact Real.tendsto_exp_atBot.comp
      (hescapeLog.const_mul_atTop_of_neg (neg_neg_of_pos Real.pi_pos))
  have hzeroCont : ContinuousWithinAt (compressedStripTransition g)
      {z : ℂ | 0 ≤ z.im} 0 := by
    exact continuousWithinAt_update_same.mpr hlimit
  have hnonzeroCont {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) (hi : 0 ≤ z.im)
      (hne : z ≠ 0) : ContinuousWithinAt (compressedStripTransition g)
        (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) z := by
    have hc : ContinuousWithinAt (fun w ↦ g (stripLog w))
        ((ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) \ {0}) z :=
      (hcont (stripLog z) (htail hz hne hi)).comp
      (continuousAt_stripLog hi hne).continuousWithinAt
      (fun w hw ↦ htail hw.1.1 (by simpa using hw.2) hw.1.2)
    have he : ContinuousWithinAt
        (fun w ↦ -Complex.exp (-(Real.pi : ℂ) * g (stripLog w)))
        ((ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) \ {0}) z :=
      (continuousWithinAt_const.mul hc).cexp.neg
    have he' : ContinuousWithinAt
        (fun w ↦ stripExp (g (stripLog w)).re (g (stripLog w)).im)
        ((ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) \ {0}) z := by
      simpa only [stripExp, stripPoint_re_im] using he
    apply (continuousWithinAt_update_of_ne hne).mpr
    exact he'.mono_of_mem_nhdsWithin
      (sdiff_mem_nhdsWithin _ (isOpen_ne.mem_nhds hne))
  refine ⟨r, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hne : z = 0
    · subst z
      exact hzeroCont.mono inter_subset_right
    · exact hnonzeroCont hz.1 hz.2 hne
  · intro z hz
    have hne : z ≠ 0 := fun h ↦ by simpa [h] using hz.2
    have ht := htail hz.1 hne hz.2.le
    have hc := (hholo _ ht.1 (stripLog_im_mem_Ioo hz.2)).comp z
      (differentiableAt_stripLog hz.2.le hne)
    have hd : DifferentiableAt ℂ
        (fun w ↦ -Complex.exp (-(Real.pi : ℂ) * g (stripLog w))) z :=
      ((differentiableAt_const _).mul hc).cexp.neg
    apply (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds hne] with w hw
    rw [compressedStripTransition_of_ne hw]
    simp only [stripExp, stripPoint_re_im]
  · intro z hz hi
    by_cases hn : z = 0
    · simp [hn]
    · rw [compressedStripTransition_of_ne hn]
      exact stripExp_im_eq_zero
        (hboundary _ (htail hz hn hi.ge).1 (stripLog_im_mem hi.ge)
          (stripLog_boundary hi hn))
  · intro z hz
    have hn : z ≠ 0 := fun h ↦ by simpa [h] using hz.2
    rw [compressedStripTransition_of_ne hn]
    exact stripExp_im_pos
      (hinterior _ (htail hz.1 hn hz.2.le).1 (stripLog_im_mem_Ioo hz.2))
  · intro z hz w hw heq
    by_cases hzn : z = 0
    · subst z
      by_contra hwn
      rw [compressedStripTransition_zero, compressedStripTransition_of_ne
        (Ne.symm hwn)] at heq
      exact stripExp_ne_zero _ _ heq.symm
    by_cases hwn : w = 0
    · subst w
      rw [compressedStripTransition_zero, compressedStripTransition_of_ne hzn] at heq
      exact (stripExp_ne_zero _ _ heq).elim
    have hz' := htail hz.1 hzn hz.2
    have hw' := htail hw.1 hwn hw.2
    rw [compressedStripTransition_of_ne hzn, compressedStripTransition_of_ne hwn] at heq
    have ht := stripExp_injOn
      (x₁ := ((g (stripLog z)).re, (g (stripLog z)).im))
      (x₂ := ((g (stripLog w)).re, (g (stripLog w)).im))
      ⟨mem_univ _, hband _ hz'.1 hz'.2⟩
      ⟨mem_univ _, hband _ hw'.1 hw'.2⟩ heq
    have hg : g (stripLog z) = g (stripLog w) :=
      Complex.ext (congrArg Prod.fst ht) (congrArg Prod.snd ht)
    have hl := hinj hz' hw' hg
    exact (stripExp_stripLog hzn).symm.trans
      ((congrArg (fun v : ℂ ↦ stripExp v.re v.im) hl).trans (stripExp_stripLog hwn))
  · intro s t ht
    rw [compressedStripTransition_of_ne (stripExp_ne_zero s t), stripLog_stripExp ht]
    simp only [stripExp, stripPoint_re_im]

end JainFirst.Floer
