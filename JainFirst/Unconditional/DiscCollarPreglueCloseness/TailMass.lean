module

public import JainFirst.NativeStripSeparatedWindows
import all JainFirst.StripBubble2Separation

/-! The exact full strip energy controls its far tails even when that
energy is captured in moving, disc-scale cores rather than a fixed
principal component. The cores remain in a fixed longitudinal slab. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Only the native strip integrand and the actual moving core are used.
The core need not be fixed, injective in its scale, or a separately
selected subset of the sequence. -/
theorem exteriorMassSmall_of_boundedDiscCapture
    (u : ℕ → Strip P input output) (B : ℝ)
    (hCapture : ∀ η > (0 : ℝ), ∃ K : ℕ → Set ℂ, ∀ᶠ n in atTop,
      MeasurableSet (K n) ∧ (∀ z ∈ K n, |z.re| ≤ B) ∧
        (u n).energy - ∫ z in K n, (u n).complexDensity z < η) :
    ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      B + 3 ≤ |s| → (u n).longitudinalWindowMass s 2 < η := by
  intro η hη
  obtain ⟨K,hK⟩ := hCapture η hη
  filter_upwards [hK] with n hn s hs
  have hWin : longitudinalWindow s 2 ⊆ (K n)ᶜ := by
    intro z hz hzk
    have hnear : |z.re - s| ≤ 2 := by
      obtain ⟨w,hw,rfl⟩ := hz
      change |((s : ℂ) + (1 : ℝ) • w).re - s| ≤ 2
      rw [one_smul,Complex.add_re,Complex.ofReal_re,add_sub_cancel_left]
      exact (abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 hw.2)
    have htri : |s| ≤ |s - z.re| + |z.re| := by
      simpa only [sub_add_cancel] using abs_add_le (s - z.re) z.re
    rw [abs_sub_comm] at hnear
    linarith only [hs,htri,hn.2.1 z hzk,hnear]
  have hCompl := integral_add_compl hn.1 (u n).integrable_complexDensity
  rw [(u n).integral_complexDensity] at hCompl
  have hη' : (∫ z in (K n)ᶜ, (u n).complexDensity z) < η := by
    linarith only [hCompl,hn.2.2]
  exact (setIntegral_mono_set (u n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u n).complexDensity_nonneg)
    (Eventually.of_forall hWin)).trans_lt hη'

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.exteriorMassSmall_of_boundedDiscCapture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.exteriorMassSmall_of_boundedDiscCapture
