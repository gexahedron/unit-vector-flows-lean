module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Interfaces
public import JainFirst.Floer.ContinuationCore

/-!
# Native recovery without changing the physical map

The smooth-recovery, pointwise-equation and finite-energy predecessors refer
to the same literal map. Their conclusions form a native continuation strip
without any new choice, change of ends or boundary tracks. The map equality
is definitional; this construction does not prove a new equation or energy
statement and does not assume any convergence.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationJets

open Floer ContinuationSmoothRecovery

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {g : C(ChordInterval × ChordInterval, M)}

/-- Package the three predecessor conclusions on their original literal map.
The full compactified boundary and both complete chord paths are retained. -/
def nativeRecovery (hRecovery : RecoveredMap (I := I) lower upper input output g)
    (hEquation : ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap g) z (1, 0) +
        D.complexStructure.tangentEndomorphism (z, stripMap g z)
          (continuationTimeDerivative D g z) = 0)
    (hEnergy : IntegrableOn (continuationDensity D g) openStrip) :
    ContinuationStrip D lower upper input output where
  map := g
  atOutput t := (hRecovery.ends t).1
  atInput t := (hRecovery.ends t).2
  atLower s := (hRecovery.boundary s).1
  atUpper s := (hRecovery.boundary s).2
  smooth := hRecovery.smooth
  equation := hEquation
  finiteEnergy := hEnergy

/-- Native packaging preserves the actual readout, by reflexivity. -/
@[simp] theorem nativeRecovery_map
    (hRecovery : RecoveredMap (I := I) lower upper input output g)
    (hEquation : ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap g) z (1, 0) +
        D.complexStructure.tangentEndomorphism (z, stripMap g z)
          (continuationTimeDerivative D g z) = 0)
    (hEnergy : IntegrableOn (continuationDensity D g) openStrip) :
    (nativeRecovery hRecovery hEquation hEnergy).map = g := rfl

end JainFirst.Unconditional.ContinuationJets
