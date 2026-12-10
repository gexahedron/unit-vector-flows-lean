module

public import JainFirst.Unconditional.ContinuationChordMatching.Generic
public import JainFirst.Floer.StripParameterTopology
public import JainFirst.Floer.StripParameterInverse

/-!
# Uniform convergence on an unbroken compactified strip

A continuous path that is uniformly near a separated set on an entire ray
must stay near its original asymptotic endpoint.  This prevents the chord
chosen by a small-energy neck estimate from changing along the ray.

The compactification lemma combines convergence on finite strip windows
with uniform control of the two infinite tails.  The compactified maps and
both full endpoint paths are unchanged throughout.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationUnbrokenConvergence

open JainFirst.Floer
open JainFirst.Unconditional.ContinuationChordMatching

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A continuous path uniformly near a separated set on a positive ray is
near its own positive asymptotic endpoint throughout that ray. -/
theorem dist_lt_of_near_atTop {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} (hf : Continuous f) {F : Set X} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * ε ≤ dist x y)
    {x : X} (hx : x ∈ F) (hlim : Tendsto f atTop (𝓝 x))
    {R : ℝ} (hnear : ∀ s : ℝ, R ≤ s → ∃ y ∈ F, dist (f s) y < ε)
    {s : ℝ} (hs : R ≤ s) : dist (f s) x < ε := by
  obtain ⟨y, hy, hsy⟩ := hnear s hs
  obtain ⟨t, hst, htx⟩ := ((eventually_ge_atTop s).and
    ((Metric.tendsto_nhds.1 hlim) ε hε)).exists
  have hyx : y = x := eq_of_continuous_path_near hf hst hsep
    (fun q hq ↦ hnear q (hs.trans hq.1)) hy hx hsy htx
  simpa only [hyx] using hsy

/-- A continuous path uniformly near a separated set on a negative ray is
near its own negative asymptotic endpoint throughout that ray. -/
theorem dist_lt_of_near_atBot {X : Type*} [PseudoMetricSpace X]
    {f : ℝ → X} (hf : Continuous f) {F : Set X} {ε : ℝ} (hε : 0 < ε)
    (hsep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * ε ≤ dist x y)
    {x : X} (hx : x ∈ F) (hlim : Tendsto f atBot (𝓝 x))
    {R : ℝ} (hnear : ∀ s : ℝ, s ≤ R → ∃ y ∈ F, dist (f s) y < ε)
    {s : ℝ} (hs : s ≤ R) : dist (f s) x < ε := by
  obtain ⟨y, hy, hsy⟩ := hnear s hs
  obtain ⟨t, hts, htx⟩ := ((eventually_le_atBot s).and
    ((Metric.tendsto_nhds.1 hlim) ε hε)).exists
  have hxy : x = y := eq_of_continuous_path_near hf hts hsep
    (fun q hq ↦ hnear q (hq.2.trans hs)) hx hy htx hsy
  simpa only [hxy] using hsy

/-- Uniform convergence of the original compactified maps follows from
finite-window convergence and uniform tails at their full fixed endpoints.
Neither the sequence nor its limit is reparametrized. -/
theorem tendsto_compactified_maps_of_core_and_tails {M : Type*} [MetricSpace M]
    (u : ℕ → C(ChordInterval × ChordInterval, M))
    (v : C(ChordInterval × ChordInterval, M))
    (hends : ∀ n t, u n (chordStart, t) = v (chordStart, t) ∧
      u n (chordFinish, t) = v (chordFinish, t))
    (hcore : ∀ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s : ℝ, |s| ≤ R → ∀ t : ChordInterval,
        dist (u n (stripParameter s, t)) (v (stripParameter s, t)) < ε)
    (htails : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      (∀ s : ℝ, s ≤ -R → ∀ t : ChordInterval,
        dist (u n (stripParameter s, t)) (v (chordStart, t)) < ε) ∧
      (∀ s : ℝ, R ≤ s → ∀ t : ChordInterval,
        dist (u n (stripParameter s, t)) (v (chordFinish, t)) < ε)) :
    Tendsto u atTop (𝓝 v) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨R₀, hR₀, htail⟩ := htails (ε / 4) hε4
  have hvin := Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atTop v) (ε / 4) hε4
  have hvout := Metric.tendstoUniformly_iff.1 (tendstoUniformly_stripMap_atBot v) (ε / 4) hε4
  obtain ⟨Rin, hRin⟩ := eventually_atTop.1 hvin
  obtain ⟨Rout, hRout⟩ := eventually_atBot.1 hvout
  let R : ℝ := max R₀ (max Rin (-Rout))
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hRinR : Rin ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRoutR : -Rout ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR : 0 < R := hR₀.trans_le hR₀R
  filter_upwards [htail, hcore R hR (ε / 2) (by positivity)] with n hn hnc
  have hpoint : ∀ z : ChordInterval × ChordInterval, dist (u n z) (v z) ≤ ε / 2 := by
    rintro ⟨r, t⟩
    by_cases hstart : r = chordStart
    · subst r
      rw [(hends n t).1, dist_self]
      positivity
    by_cases hfinish : r = chordFinish
    · subst r
      rw [(hends n t).2, dist_self]
      positivity
    have hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne r.property.1 ?_, lt_of_le_of_ne r.property.2 ?_⟩
      · intro h
        exact hstart (Subtype.ext h.symm)
      · intro h
        exact hfinish (Subtype.ext h)
    let s : ℝ := Floer.V4.finiteStripParameter r
    have hs : stripParameter s = r := Floer.V4.stripParameter_finiteStripParameter r hr
    rw [← hs]
    by_cases hlow : s ≤ -R
    · have h₁ := hn.1 s (by linarith) t
      have h₂ : dist (v (chordStart, t)) (v (stripParameter s, t)) < ε / 4 := by
        have h := hRout s (by linarith) t
        simpa only [dist_comm] using h
      have htri := dist_triangle (u n (stripParameter s, t))
        (v (chordStart, t)) (v (stripParameter s, t))
      linarith
    by_cases hhigh : R ≤ s
    · have h₁ := hn.2 s (hR₀R.trans hhigh) t
      have h₂ : dist (v (chordFinish, t)) (v (stripParameter s, t)) < ε / 4 := by
        have h := hRin s (hRinR.trans hhigh) t
        simpa only [dist_comm] using h
      have htri := dist_triangle (u n (stripParameter s, t))
        (v (chordFinish, t)) (v (stripParameter s, t))
      linarith
    · exact (hnc s (abs_le.2 ⟨by linarith, by linarith⟩) t).le
  have hdist : dist (u n) v ≤ ε / 2 :=
    (ContinuousMap.dist_le (by positivity)).2 hpoint
  linarith

end JainFirst.Unconditional.ContinuationUnbrokenConvergence
