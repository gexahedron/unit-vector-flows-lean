module

public import JainFirst.Unconditional.ContinuationBoundaryWeights.FixedUpperSupport
public import JainFirst.Floer.StripQuotientClass

/-! The class of the actual autonomous translation orbit, after
support-only upper transport, is the readout of its literal continuation
embedding. No other strip, representative or endpoint is introduced. -/

@[expose] public noncomputable section

open CategoryTheory Manifold TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBoundaryWeights

open Floer Floer.V4
open JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L U U' : Set M}

/-- The original native orbit, with the same complete endpoints
and physical square read under the equal upper support, has the
transported class of the same autonomous continuation strip. -/
theorem fixedUpperAutonomousOrbit_polygonClass (h : U = U')
    {P : StripData form} {x y : HamiltonianChord P L U}
    (u : Strip P x y) (hu : u.Nonstationary) :
    (moduliTransport (P₁ := P) (P₂ := P) (L₀ := L) (L₀' := L) (L₁ := U) (L₁' := U')
      rfl rfl h (Quotient.mk (stripTranslation x y) ⟨u,hu⟩ : StripModuli x y)).polygonClass =
    fixedUpperCoefficientClassEquiv L h u.toContinuation.polygonClass := by
  rw [moduliTransport_mk, StripModuli.polygonClass_mk, fixedUpperCoefficientClassEquiv_toContinuation]

end JainFirst.Unconditional.ContinuationBoundaryWeights

/-- info: 'JainFirst.Unconditional.ContinuationBoundaryWeights.fixedUpperAutonomousOrbit_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBoundaryWeights.fixedUpperAutonomousOrbit_polygonClass
