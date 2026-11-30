module

public import JainFirst.Floer.Cards.ClassInvariant3Transitions
import all JainFirst.Floer.Cards.ClassInvariant3Transitions
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics

/-!
# Unconditional closed-end translation asymptotics

The actual compressed germs discharge the analytic hypotheses in the Schwarz reflection
argument. Undoing the holomorphic rectification gives the length and time asymptotics at
both input and output ends. In particular each boundary line is preserved individually.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer.StripLikeEnd

variable {n : ℕ} {d e : PolygonDomain n} {i : Fin (n + 1)}

/-- The actual rectified transition has uniform translation asymptotics on the entire
closed time interval, with no compressed-germ premise. -/
theorem exists_tendstoUniformlyOn_rectifiedTransition (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∃ c : ℝ,
      TendstoUniformlyOn (fun s t ↦ (a.rectifiedTransition b f (stripPoint s t)).re - s)
        (fun _ ↦ c) atTop (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ (a.rectifiedTransition b f (stripPoint s t)).im - t)
        (fun _ ↦ 0) atTop (Icc 0 1) := by
  obtain ⟨r, hr, hc, hd, he, hu, hinj, hexp⟩ :=
    a.exists_compressed_rectifiedTransition b f hf
  obtain ⟨R, _, _, hb, _⟩ := a.rectified_tail b f hf
  have hband : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      (a.rectifiedTransition b f (stripPoint s t)).im ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop R] with s hs t ht
    exact hb _ (by simpa [stripPoint] using hs) (by simpa [stripPoint] using ht)
  exact exists_tendstoUniformlyOn_strip_translation hr
    (compressedStripTransition_zero _) hc hd he hu hinj
    (Eventually.of_forall hexp) hband

private theorem rectifiedTransition_at_output (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism) (hi : i = 0) (s t : ℝ) :
    a.rectifiedTransition b f (stripPoint (-s) (1 - t)) =
      -a.closedComplexTransition b f (stripPoint s t) + Complex.I := by
  have he : stripRectification true (stripPoint s t) = stripPoint (-s) (1 - t) :=
    by simpa only [↓reduceIte] using stripRectification_stripPoint true s t
  rw [← he]
  simp only [rectifiedTransition, hi, decide_true]
  rw [stripRectification_involutive true (stripPoint s t)]
  rfl

/-- Every actual marked end transition is asymptotic to a real translation, uniformly
on the closed time interval. The length filter is `atBot` at the output and `atTop` at inputs.
No additional analytic or geometric assumption is required. -/
theorem exists_tendstoUniformlyOn_closedTransition (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∃ c : ℝ,
      TendstoUniformlyOn (fun s t ↦ (a.closedTransition b f (s, t)).1 - s)
        (fun _ ↦ c) (endFilter (decide (i = 0))) (Icc 0 1) ∧
      TendstoUniformlyOn (fun s t ↦ (a.closedTransition b f (s, t)).2 - t)
        (fun _ ↦ 0) (endFilter (decide (i = 0))) (Icc 0 1) := by
  obtain ⟨c, hreal, htime⟩ := a.exists_tendstoUniformlyOn_rectifiedTransition b f hf
  by_cases hi : i = 0
  · refine ⟨-c, ?_, ?_⟩
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht := tendsto_neg_atBot_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp hreal ε hε)
      simp only [endFilter, hi, decide_true, ↓reduceIte]
      filter_upwards [ht] with s hs t htt
      have hh := hs (1 - t) (rectified_time_mem true htt)
      rw [a.rectifiedTransition_at_output b f hi] at hh
      have he : (-a.closedComplexTransition b f (stripPoint s t) + Complex.I).re - -s =
          -((a.closedTransition b f (s, t)).1 - s) := by
        simp [closedComplexTransition, stripPoint, Complex.equivRealProdCLM_symm_apply]
        ring
      rw [he] at hh
      have heq : dist (-c) ((a.closedTransition b f (s, t)).1 - s) =
          dist c (-((a.closedTransition b f (s, t)).1 - s)) := by
        simpa only [neg_neg] using
          dist_neg_neg c (-((a.closedTransition b f (s, t)).1 - s))
      rw [heq]
      exact hh
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht := tendsto_neg_atBot_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp htime ε hε)
      simp only [endFilter, hi, decide_true, ↓reduceIte]
      filter_upwards [ht] with s hs t htt
      have hh := hs (1 - t) (rectified_time_mem true htt)
      rw [a.rectifiedTransition_at_output b f hi] at hh
      have he : (-a.closedComplexTransition b f (stripPoint s t) + Complex.I).im - (1 - t) =
          -((a.closedTransition b f (s, t)).2 - t) := by
        simp [closedComplexTransition, stripPoint, Complex.equivRealProdCLM_symm_apply]
        ring
      rw [he] at hh
      simpa only [dist_zero_left, norm_neg] using hh
  · exact ⟨c, by simpa [rectifiedTransition, stripRectification, hi, endFilter,
      closedComplexTransition, stripPoint, Complex.equivRealProdCLM_symm_apply] using hreal,
      by simpa [rectifiedTransition, stripRectification, hi, endFilter,
        closedComplexTransition, stripPoint, Complex.equivRealProdCLM_symm_apply] using htime⟩

/-- Far along an actual marked end transition, each of the two boundary lines is preserved
with its original time parameter. -/
theorem eventually_closedTransition_boundary_eq (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      (t = 0 ∨ t = 1) → (a.closedTransition b f (s, t)).2 = t := by
  obtain ⟨_, _, ht⟩ := a.exists_tendstoUniformlyOn_closedTransition b f hf
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one,
    a.eventually_closedTransition_boundary b f hf] with s hs hb t htt he
  have hh := hb t htt he
  have hdist := hs t htt
  rcases he with rfl | rfl <;> rcases hh with h' | h'
  all_goals first
    | exact h'
    | norm_num [h'] at hdist

end JainFirst.Floer.StripLikeEnd
