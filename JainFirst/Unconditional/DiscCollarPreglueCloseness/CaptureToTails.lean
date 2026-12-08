module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CoreExhaustion
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.Exterior

/-! The captured mass from the actual original disc lies in one shrinking
physical ball, and hence in one fixed longitudinal band for both tails. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

theorem boundedDiscCapture_of_originalSmallExterior
    (u : ℕ → Strip D input output) (c : ℂ)
    {ε : ℕ → ℝ} (hε₀ : Tendsto ε atTop (𝓝 0))
    (hCapture : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall c (ε n * R))ᶜ → (∫ z in S,(u n).complexDensity z) < η) :
    ∀ η > (0 : ℝ), ∃ K : ℕ → Set ℂ, ∀ᶠ n in atTop,
      MeasurableSet (K n) ∧ (∀ z ∈ K n, |z.re| ≤ |c.re| + 1) ∧
        (u n).energy - ∫ z in K n, (u n).complexDensity z < η := by
  intro η hη
  obtain ⟨R,_hR,h⟩ := hCapture η hη
  let K (n : ℕ) := closedBall c (ε n * R)
  have hsmall : Tendsto (fun n ↦ ε n * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hε₀.mul_const R
  refine ⟨K,?_⟩
  filter_upwards [h,hsmall.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn hs
  have hm : MeasurableSet (K n) := isClosed_closedBall.measurableSet
  refine ⟨hm,?_,?_⟩
  · intro z hz
    have hz' : ‖z-c‖ < 1 :=
      (by simpa only [dist_eq_norm] using (mem_closedBall.1 hz).trans_lt hs)
    have hRe := Complex.abs_re_le_norm (z-c)
    rw [Complex.sub_re] at hRe
    calc
      |z.re| = |c.re + (z.re-c.re)| := by congr 1; ring
      _ ≤ |c.re| + |z.re-c.re| := abs_add_le _ _
      _ ≤ |c.re| + 1 := add_le_add_right (hRe.trans hz'.le) _
  · have hAdd := integral_add_compl hm (u n).integrable_complexDensity
    rw [(u n).integral_complexDensity] at hAdd
    have H := hn (K n)ᶜ (Subset.rfl : (K n)ᶜ ⊆ (K n)ᶜ)
    linarith only [hAdd,H]

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.boundedDiscCapture_of_originalSmallExterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.boundedDiscCapture_of_originalSmallExterior
