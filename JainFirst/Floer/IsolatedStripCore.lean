module

public import JainFirst.Floer.StripTopologyCore

/-! The existing isolated native translation-orbit carrier. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold
namespace JainFirst.Floer.SplitProduct

section Isolated

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}

/-- Isolated points of the unchanged native nonstationary strip quotient. -/
abbrev IsolatedStrip (a a' : HamiltonianChord A L₀ L₁) :=
  {q : StripModuli a a' // IsOpen ({q} : Set (StripModuli a a'))}

end Isolated

end JainFirst.Floer.SplitProduct
