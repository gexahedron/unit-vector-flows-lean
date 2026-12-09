module

public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTransport
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Keep the normed projector estimate separate from the geometry used to construct the planes. -/

public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.Native.StripAnalysis

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The exact first-jet estimate for orthogonal projections onto a moving and a limiting plane. -/
structure StripProjectorTailC1 (P : ℝ → Submodule ℝ V) (Q : Submodule ℝ V)
    (l : Filter ℝ) (ρ : ℝ → ℝ) : Prop where
  estimate : ∃ B > 0, ∀ᶠ s in l, ‖(P s).starProjection - Q.starProjection‖ +
    ‖deriv (fun r ↦ (P r).starProjection) s‖ ≤ B * ρ s

end JainFirst.Native.StripAnalysis
