module

public import JainFirst.Pairwise.TrineVaryingConfinement
public import JainFirst.Pairwise.TrineCompactModelNeighborhood

/-! Convergent Floer families with vanishing strip energies eventually have
their full compactified strip images, including both asymptotic chord edges,
inside one of the two exact local models. -/

public noncomputable section

set_option autoImplicit false

open Filter Function Set TauCeti Topology
open scoped Manifold ContDiff OnePoint

namespace JainFirst.Pairwise.TrineAmbient

open Floer JainFirst.Unconditional.Extraction.SmallEnergy

/-- Compactified confinement for arbitrary convergent time-dependent Floer
data. The stronger endpoint conclusion follows by confining into the
constructed nested neighbourhood before taking the closure. -/
theorem varyingTrine_compactified_model_confinement
    {P : OnePoint ℕ → StripData trineProductForm}
    (hends : ∀ p x, (P p).complexStructure.tangentEndomorphism (0, x) =
        globalStructure.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = globalStructure.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin trineProductForm (stripLowerJ P) stripZero (stripLowerKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin trineProductForm (stripUpperJ P) stripZero (stripUpperKt P)
      (Metric.ball (0 : ℝ × ℝ) 1))
    (hzero : ∀ t x, (P ∞).hamiltonian (t, x) = 0)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x y : HamiltonianChord (P n) globalTrine globalEquators)
        (u : Strip (P n) x y),
        u.energy ≤ a n →
          ((∀ z, u.map z ∈ localModelTube) ∨
            (∀ z, u.map z ∈ swapLast '' (localModelTube : Set TrineProduct))) := by
  filter_upwards [varyingTrine_vanishingEnergy_confinement hends hlow hupp hzero ha
    nestedModelNeighborhood.isOpen globalIntersection_subset_nestedModelNeighborhood] with n hn
  intro x y u hE
  exact nativeStrip_compactified_model u (hn x y u hE)

end JainFirst.Pairwise.TrineAmbient
