module

public import JainFirst.Pairwise.ContinuationNativeLabelledClass
public import JainFirst.Unconditional.CylindricalEndBlocks.Carriers

/-! A support-only upper relabeling of the literal native continuation
square, and its commutation with the existing autonomous strip transport.
Neither the native map nor the complete endpoint paths change. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBoundaryWeights

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.CylindricalEndBlocks

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section FixedUpper

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {L U U' : Set M}
  {input output : C(ChordInterval,M)}

/-- Equal descriptions of the original upper support give the same native
strip, with literally the same complete endpoint paths. -/
def fixedUpperCoefficientView (h : U = U')
    (u : ContinuationStrip D (fun _ ↦ L) (fun _ ↦ U) input output) :
    ContinuationStrip D (fun _ ↦ L) (fun _ ↦ U') input output := by
  cases h
  exact u

@[simp] theorem fixedUpperCoefficientView_map (h : U = U')
    (u : ContinuationStrip D (fun _ ↦ L) (fun _ ↦ U) input output) :
    (fixedUpperCoefficientView h u).map = u.map := by
  cases h
  rfl

/-- The upper support change is an additive readout of the same two labels,
not a new coefficient normalization. -/
def fixedUpperCoefficientClassEquiv (L : Set M) (h : U = U') :
    ↥(PolygonClass (TopCat.of M) (stripLabels L U)) ≃+
      ↥(PolygonClass (TopCat.of M) (stripLabels L U')) := by
  cases h
  exact AddEquiv.refl _

theorem fixedUpperCoefficientClassEquiv_readback (h : U = U')
    (u : ContinuationStrip D (fun _ ↦ L) (fun _ ↦ U) input output) :
    fixedUpperCoefficientClassEquiv L h u.polygonClass =
      (fixedUpperCoefficientView h u).polygonClass := by
  cases h
  rfl


/-- On the two complete chord paths and the original compactified square,
the existing autonomous transport is the identity readout. -/
theorem fixedUpperAutonomousTransport_native_readback (h : U = U')
    {P : StripData form} {x y : HamiltonianChord P L U} (u : Strip P x y) :
    (chordTransport (P₂ := P) rfl rfl h x).val = x.val ∧
      (chordTransport (P₂ := P) rfl rfl h y).val = y.val ∧
      (stripTransport (P₂ := P) rfl rfl h u).map = u.map :=
  ⟨chordTransport_val rfl rfl h x, chordTransport_val rfl rfl h y,
    stripTransport_map rfl rfl h u⟩

/-- Changing only the upper support commutes with the literal autonomous
continuation embedding and the existing autonomous transport. The right-hand
class is the same original autonomous square on the unchanged equation. -/
theorem fixedUpperCoefficientClassEquiv_toContinuation (h : U = U')
    {P : StripData form} {x y : HamiltonianChord P L U} (u : Strip P x y) :
    fixedUpperCoefficientClassEquiv L h u.toContinuation.polygonClass =
      (stripTransport (P₂ := P) rfl rfl h u).polygonClass := by
  cases h
  exact Strip.toContinuation_polygonClass u

end FixedUpper

end JainFirst.Unconditional.ContinuationBoundaryWeights

/-- info: 'JainFirst.Unconditional.ContinuationBoundaryWeights.fixedUpperCoefficientClassEquiv_toContinuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBoundaryWeights.fixedUpperCoefficientClassEquiv_toContinuation
