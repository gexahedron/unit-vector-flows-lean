module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic

/-!
# Uniform eventual statements from every cofinal choice sequence

The fibres may be empty. A failure of uniform eventual control supplies a
cofinal sequence of actual counterexamples; no global choice of a point in
every fibre, and no continuity of the choices, is required.
-/

public section

open Filter
open scoped Topology

namespace JainFirst.Analysis

set_option autoImplicit false

/-- If every cofinal sequence and every choice in its fibres eventually has
a property, that property holds for every point of every sufficiently late
fibre. Empty fibres are allowed. -/
theorem eventually_forall_atTop_of_sequences
    {A : ℝ → Type*} (P : ∀ r, A r → Prop)
    (h : ∀ (r : ℕ → ℝ), Tendsto r atTop atTop →
      ∀ a : ∀ n, A (r n), ∀ᶠ n in atTop, P (r n) (a n)) :
    ∀ᶠ r : ℝ in atTop, ∀ a : A r, P r a := by
  classical
  by_contra hn
  simp only [eventually_atTop] at hn
  push Not at hn
  choose r hr a ha using fun n : ℕ ↦ hn (n : ℝ)
  have hcofinal : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
  obtain ⟨n, hn⟩ := (h r hcofinal a).exists
  exact ha n hn

end JainFirst.Analysis
