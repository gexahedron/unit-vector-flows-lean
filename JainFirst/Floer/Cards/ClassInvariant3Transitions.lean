module

public import JainFirst.Floer.Cards.ClassInvariant3Germ
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariant3Germ
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-!
# Compressed germs for actual marked changes of strip-like ends

Conjugating by the holomorphic strip involution treats input and output ends in the same
positive-end model. The hypotheses of the compression theorem are verified for the actual
closed inverse-chart transition, including continuity and injectivity on the closed strip.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

private theorem eventually_rectified_length (out : Bool) {P : ℝ → Prop}
    (h : ∀ᶠ s in endFilter out, P s) :
    ∀ᶠ s in atTop, P (if out then -s else s) := by
  cases out
  · simpa [endFilter] using h
  · simpa [endFilter] using tendsto_neg_atTop_atBot.eventually h

private theorem rectified_time_mem (out : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (if out then 1 - t else t) ∈ Icc (0 : ℝ) 1 := by
  cases out <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ht
  · constructor <;> linarith [ht.1, ht.2]

private theorem rectified_time_mem_Ioo (out : Bool) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (if out then 1 - t else t) ∈ Ioo (0 : ℝ) 1 := by
  cases out <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact ht
  · constructor <;> linarith [ht.1, ht.2]

private theorem rectification_re (out : Bool) (z : ℂ) :
    (stripRectification out z).re = if out then -z.re else z.re := by
  cases out <;> simp [stripRectification]

private theorem rectification_im (out : Bool) (z : ℂ) :
    (stripRectification out z).im = if out then 1 - z.im else z.im := by
  cases out <;> simp [stripRectification]
  ring

private theorem rectified_time_boundary (out : Bool) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    (if out then 1 - t else t) = 0 ∨ (if out then 1 - t else t) = 1 := by
  cases out <;> rcases ht with rfl | rfl <;> norm_num

namespace StripLikeEnd

variable {n : ℕ} {d e : PolygonDomain n} {i : Fin (n + 1)}

/-- The actual transition expressed in positive-end coordinates, also at an output end. -/
def rectifiedTransition (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (z : ℂ) : ℂ :=
  stripRectification (decide (i = 0))
    (a.closedComplexTransition b f (stripRectification (decide (i = 0)) z))

private theorem continuousOn_closedComplexTransition (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism) :
    ContinuousOn (a.closedComplexTransition b f)
      {z : ℂ | (z.re, z.im) ∈ endHalfStrip (decide (i = 0)) ∧
        f.toFun (a.complexFun z) ∈ b.toFun '' endHalfStrip (decide (i = 0))} := by
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    ((a.continuousOn_closedTransition b f).comp
      Complex.equivRealProdCLM.continuous.continuousOn (fun _ hz ↦ hz))

private theorem rectified_tail (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∃ R : ℝ,
      ContinuousOn (a.rectifiedTransition b f)
        {z : ℂ | R ≤ z.re ∧ z.im ∈ Icc (0 : ℝ) 1} ∧
      (∀ z, R ≤ z.re → z.im ∈ Ioo (0 : ℝ) 1 →
        DifferentiableAt ℂ (a.rectifiedTransition b f) z) ∧
      (∀ z, R ≤ z.re → z.im ∈ Icc (0 : ℝ) 1 →
        (a.rectifiedTransition b f z).im ∈ Icc (0 : ℝ) 1) ∧
      (∀ z, R ≤ z.re → z.im ∈ Ioo (0 : ℝ) 1 →
        (a.rectifiedTransition b f z).im ∈ Ioo (0 : ℝ) 1) ∧
      (∀ z, R ≤ z.re → z.im ∈ Icc (0 : ℝ) 1 →
        (z.im = 0 ∨ z.im = 1) →
          (a.rectifiedTransition b f z).im = 0 ∨ (a.rectifiedTransition b f z).im = 1) ∧
      InjOn (a.rectifiedTransition b f)
        {z : ℂ | R ≤ z.re ∧ z.im ∈ Icc (0 : ℝ) 1} := by
  let out := decide (i = 0)
  have hs := eventually_rectified_length out (a.eventually_closedTransition_spec b f hf)
  have hi := eventually_rectified_length out (a.eventually_mem_transitionSource b f hf)
  have hb := eventually_rectified_length out (a.eventually_closedTransition_boundary b f hf)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (0 : ℝ)).and (hs.and (hi.and hb)))
  have hsource {z : ℂ} (hz : R ≤ z.re) (ht : z.im ∈ Icc (0 : ℝ) 1) :
      ((stripRectification out z).re, (stripRectification out z).im) ∈
        endHalfStrip out ∧
      f.toFun (a.complexFun (stripRectification out z)) ∈
        b.toFun '' endHalfStrip out := by
    have hspec := (hR _ hz).2.1 _ (rectified_time_mem out ht)
    have hzero := (hR _ hz).1
    have hmem : ((stripRectification out z).re, (stripRectification out z).im) ∈
        endHalfStrip out := by
      dsimp [stripRectification, endHalfStrip]
      cases out <;> simp_all
    refine ⟨hmem, ?_⟩
    refine ⟨_, hspec.1, ?_⟩
    change b.toFun _ = f.toFun (a.toFun _)
    rw [rectification_re, rectification_im]
    exact hspec.2
  have hinterior {z : ℂ} (hz : R ≤ z.re) (ht : z.im ∈ Ioo (0 : ℝ) 1) :
      stripRectification out z ∈ a.transitionSource b f := by
    have hm := (hR _ hz).2.2.1 _ (rectified_time_mem_Ioo out ht)
    change stripPoint (if out then -z.re else z.re) (if out then 1 - z.im else z.im) ∈
      a.transitionSource b f at hm
    rwa [← stripRectification_stripPoint, stripPoint_re_im] at hm
  have htarget {z : ℂ} (hz : R ≤ z.re) (ht : z.im ∈ Icc (0 : ℝ) 1) :
      a.closedTransition b f
        ((stripRectification out z).re, (stripRectification out z).im) ∈
          endHalfStrip out := by
    have hm := (hR _ hz).2.1 _ (rectified_time_mem out ht)
    rw [rectification_re, rectification_im]
    exact hm.1
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (differentiable_stripRectification out).continuous.comp_continuousOn
      ((a.continuousOn_closedComplexTransition b f).comp
        (differentiable_stripRectification out).continuous.continuousOn
        (fun _ hz ↦ hsource hz.1 hz.2))
  · intro z hz ht
    exact ((differentiable_stripRectification out _).comp z
      ((a.differentiableAt_closedComplexTransition b f (hinterior hz ht)).comp z
        (differentiable_stripRectification out z)))
  · intro z hz ht
    have hm := (htarget hz ht).2
    change (stripRectification out
      (a.closedComplexTransition b f (stripRectification out z))).im ∈ _
    rw [rectification_im]
    exact rectified_time_mem out hm
  · intro z hz ht
    have hm := invFunOn_mem (hinterior hz ht).2
    have hh := interior_mem hm
    have htime : (a.closedComplexTransition b f (stripRectification out z)).im ∈
        Ioo (0 : ℝ) 1 := by
      rw [a.closedComplexTransition_eq_transition b f (hinterior hz ht)]
      exact ((mem_interior_endHalfStrip_iff _ _).mp hh).2
    change (stripRectification out
      (a.closedComplexTransition b f (stripRectification out z))).im ∈ _
    rw [rectification_im]
    exact rectified_time_mem_Ioo out htime
  · intro z hz ht hedge
    have hed := rectified_time_boundary out hedge
    have hm := (hR _ hz).2.2.2 _ (rectified_time_mem out ht) hed
    have htime : (a.closedComplexTransition b f (stripRectification out z)).im = 0 ∨
        (a.closedComplexTransition b f (stripRectification out z)).im = 1 := by
      change (a.closedTransition b f
        ((stripRectification out z).re, (stripRectification out z).im)).2 = 0 ∨
        (a.closedTransition b f
          ((stripRectification out z).re, (stripRectification out z).im)).2 = 1
      simp only [rectification_re, rectification_im]
      exact hm
    change (stripRectification out
      (a.closedComplexTransition b f (stripRectification out z))).im = 0 ∨
        (stripRectification out
          (a.closedComplexTransition b f (stripRectification out z))).im = 1
    simp only [rectification_im]
    exact rectified_time_boundary out htime
  · intro z hz w hw heq
    have hr := (stripRectification_involutive out).injective heq
    have hreal : a.closedTransition b f
        ((stripRectification out z).re, (stripRectification out z).im) =
      a.closedTransition b f
        ((stripRectification out w).re, (stripRectification out w).im) :=
      Complex.equivRealProdCLM.symm.injective hr
    have hzw := a.injOn_closedTransition b f (hsource hz.1 hz.2)
      (hsource hw.1 hw.2) hreal
    exact (stripRectification_involutive out).injective
      (Complex.ext (congrArg Prod.fst hzw) (congrArg Prod.snd hzw))

private theorem rectified_escape (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) (B : ℝ) :
    ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      B < (a.rectifiedTransition b f (stripPoint s t)).re := by
  let out := decide (i = 0)
  have h := eventually_rectified_length out
    (a.eventually_closedTransition_length b f hf (if out then -B else B))
  filter_upwards [h] with s hs t ht
  have hh := hs _ (rectified_time_mem out ht)
  by_cases hi : i = 0
  · simp [out, hi] at hh
    have hflip : -t + 1 = 1 - t := by ring
    simpa [rectifiedTransition, stripRectification, hi, stripPoint,
      closedComplexTransition, Complex.equivRealProdCLM_symm_apply, hflip] using neg_lt_neg hh
  · simpa [rectifiedTransition, out, hi, stripPoint, closedComplexTransition,
      stripRectification, Complex.equivRealProdCLM_symm_apply] using hh

/-- The compressed germ of the actual marked transition exists at every input and output
end. The output transition is conjugated by `z ↦ -z + I` before compression. -/
theorem exists_compressed_rectifiedTransition (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∃ r > 0,
      ContinuousOn (compressedStripTransition (a.rectifiedTransition b f))
        (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) ∧
      DifferentiableOn ℂ (compressedStripTransition (a.rectifiedTransition b f))
        (ball 0 r ∩ {z : ℂ | 0 < z.im}) ∧
      (∀ z ∈ ball (0 : ℂ) r, z.im = 0 →
        (compressedStripTransition (a.rectifiedTransition b f) z).im = 0) ∧
      MapsTo (compressedStripTransition (a.rectifiedTransition b f))
        (ball 0 r ∩ {z : ℂ | 0 < z.im}) {z : ℂ | 0 < z.im} ∧
      InjOn (compressedStripTransition (a.rectifiedTransition b f))
        (ball 0 r ∩ {z : ℂ | 0 ≤ z.im}) ∧
      (∀ s t, t ∈ Icc (0 : ℝ) 1 →
        compressedStripTransition (a.rectifiedTransition b f) (stripExp s t) =
          -Complex.exp (-(Real.pi : ℂ) * a.rectifiedTransition b f (stripPoint s t))) := by
  obtain ⟨R, hc, hd, hb, hi, he, hinj⟩ := a.rectified_tail b f hf
  exact exists_compressedStripTransition_germ hc hd hb hi he hinj
    (a.rectified_escape b f hf)

end StripLikeEnd

end JainFirst.Floer
