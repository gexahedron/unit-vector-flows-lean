module

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Local bijectivity from slice coordinates

Unique small slice solutions give a local parametrization once inverse gluing reconstructs
every nearby point and the gauge separates the gluing parameters. The reconstruction and gauge
conditions are explicit premises. Keeping this abstract criterion separate from the geometric
strip definitions permits its dependency audit with modest memory.
-/

public noncomputable section

open Function Metric Set

namespace JainFirst.StripGluing

variable {E F P Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unique small slice solutions parametrize precisely a chosen neighborhood if every point
has small slice coordinates and those coordinates separate the gluing parameters.

The `hrecover` and `hgauge` hypotheses are explicit inverse-gluing work. In applications `Z`
is the unparametrized solution space, so gauge separation must include translation equivalence.
-/
theorem bijOn_of_slice_coordinates (A : Set P) (U : Set Z) (f : P → E → F)
    (Q : P → F →L[ℝ] E) (repr : P → E → Z) (solve : P → E) (r : ℝ)
    (hsolve : ∀ p ∈ A, solve p ∈ closedBall (0 : E) r ∧
      solve p ∈ (Q p).range ∧ f p (solve p) = 0)
    (hunique : ∀ p ∈ A, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q p).range → f p x = 0 → x = solve p)
    (hinto : ∀ p ∈ A, repr p (solve p) ∈ U)
    (hrecover : ∀ z ∈ U, ∃ p ∈ A, ∃ x ∈ closedBall (0 : E) r,
      x ∈ (Q p).range ∧ f p x = 0 ∧ repr p x = z)
    (hgauge : ∀ p ∈ A, ∀ q ∈ A, ∀ x ∈ closedBall (0 : E) r,
      x ∈ (Q p).range → f p x = 0 → ∀ y ∈ closedBall (0 : E) r,
      y ∈ (Q q).range → f q y = 0 → repr p x = repr q y → p = q) :
    BijOn (fun p ↦ repr p (solve p)) A U := by
  refine ⟨hinto, ?_, ?_⟩
  · intro p hp q hq heq
    obtain ⟨hpb, hps, hpz⟩ := hsolve p hp
    obtain ⟨hqb, hqs, hqz⟩ := hsolve q hq
    exact hgauge p hp q hq _ hpb hps hpz _ hqb hqs hqz heq
  · intro z hz
    obtain ⟨p, hp, x, hx, hs, hf, heq⟩ := hrecover z hz
    refine ⟨p, hp, ?_⟩
    change repr p (solve p) = z
    rwa [← hunique p hp x hx hs hf]

end JainFirst.StripGluing
