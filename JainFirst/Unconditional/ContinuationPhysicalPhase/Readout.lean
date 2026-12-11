module

public import JainFirst.Pairwise.CobordismFixedBoundaryRetraction
import all JainFirst.Pairwise.CobordismFixedBoundaryRetraction

/-!
# The exact displacement law needed by a physical phase

The bounded longitudinal clock can change with neck length. The transverse
time, physical centre, and physical displacement determine the nonlinear
readout. This condition is a law of the actual retained readout, on its
whole fibre; agreement of its derivative at zero does not imply it.
-/

@[expose] public noncomputable section

open Function Manifold
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Whole-fibre physical-displacement naturality with a passive
longitudinal clock. This is a property of the original readout. -/
def ClockIndependentDisplacementReadout
    (readout : (ℝ × CobordismFixedBoundaryFeatures E W) × E → W) : Prop :=
  ∀ (f g : ℝ × CobordismFixedBoundaryFeatures E W) (v w : E),
    f.2.1 = g.2.1 → f.2.2.1 = g.2.2.1 → f.2.2.2 v = g.2.2.2 w →
      readout (f, v) = readout (g, w)

/-- The literal corrected-displacement recipe has the law at every
fibre value, including nonzero values. -/
theorem clockIndependentDisplacementReadout_retracted (ρ ρ₀ ρ₁ : W → W) :
    ClockIndependentDisplacementReadout
      (fun p : (ℝ × CobordismFixedBoundaryFeatures E W) × E ↦
        ρ (cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ (p.1.2, p.2))) := by
  intro f g v w ht hx hd
  simp only [cobordismFixedBoundaryAmbientTube, ht, hx, hd]

/-- Retaining a natural base readout jointly with the original family
is sufficient; no second frame family or tube is selected here. -/
theorem clockIndependentDisplacementReadout_of_base
    {readout : (ℝ × CobordismFixedBoundaryFeatures E W) × E → W}
    (base : CobordismFixedBoundaryFeatures E W × E → W)
    (hbase : ∀ (f g : CobordismFixedBoundaryFeatures E W) (v w : E),
      f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
        base (f, v) = base (g, w))
    (hread : ∀ f v, readout (f, v) = base (f.2, v)) :
    ClockIndependentDisplacementReadout readout := by
  intro f g v w ht hx hd
  rw [hread, hread]
  exact hbase f.2 g.2 v w ht hx hd

end JainFirst.Unconditional.ContinuationPhysicalPhase

