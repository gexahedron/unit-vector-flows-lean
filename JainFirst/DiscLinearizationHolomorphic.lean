module

public import JainFirst.DiscLinearization
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# The weak zero set consists of actual holomorphic representatives

Weyl's lemma identifies a zero of the weak Sobolev Cauchy–Riemann operator with its
holomorphic Morrey representative on the open disc. The representative remains continuous
on the closed disc, with precisely the same boundary values. Thus the weak zero sets used
in the linearization statements have the classical chart-wise holomorphic interpretation.
-/

public noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- The weak zero set is exactly the set of Sobolev maps whose prescribed continuous
representative is holomorphic in the interior. The equality of representatives also fixes
all boundary values, so a nonlinear boundary condition is preserved by this identification. -/
theorem dbarL_eq_zero_iff_exists_holomorphic_representative (hp : 2 < p)
    (u : DiscW1p E p) :
    dbarL u = 0 ↔ ∃ f : ℂ → E,
      ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f disc ∧
      valueL u =ᵐ[discMeasure] f ∧
      ∀ z : closedBall (0 : ℂ) 1, representativeL hp u z = f z := by
  constructor
  · intro hu
    let : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
    obtain ⟨f, hf, huf, hrep⟩ := exists_continuousOn_representative hp u
    have hw : HasWeakConjWirtingerDerivOn volume disc (valueL u) 0 := by
      apply (hasWeakConjWirtingerDerivOn u).congr_ae_deriv
      rw [hu]
      exact Lp.coeFn_zero E (p : ℝ≥0∞) discMeasure
    exact ⟨f, hf, (hw.congr_ae huf).differentiableOn (hf.mono ball_subset_closedBall),
      huf, hrep⟩
  · rintro ⟨f, _, hf, huf, _⟩
    exact dbarL_eq_zero_of_holomorphic hf huf

end JainFirst.DiscSobolev
