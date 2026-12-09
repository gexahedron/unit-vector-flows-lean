module

public import JainFirst.NativeInterface.V2.Gluing
import all JainFirst.NativeInterface.V2.Gluing
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.Boundary
public import JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback

/-! Assemble both halves of the original native end-gluing interface
using the same collar and the same actual Sobolev frame. No auxiliary
frame, topology, or replacement native lift is chosen. -/


@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 180000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}


local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The unary reader and literal native polygon component are the same
perturbation, with the original frame and completed source unchanged. -/
theorem unarySobolev_read_to_native (D : Floer.FloerGeometry (form := form) L)
    (X : Fin 2 → O) (d : PolygonDomain 1) (S : SobolevData)
    (δ gap : ℝ) (br : Fin 2 → BraneData I M) (u : ℂ → M)
    (F : BundleFrame (I := I) u) (planes : Fin 2 → ℂ → Submodule ℝ E)
    (h : SobolevRealization ((unaryMarkedData D X d).1) S δ gap 4 br u F planes) :
    SobolevRealization (D.polygonData 1 X d) S δ gap 4 br u F planes := by
  unfold unaryMarkedData at h
  exact h

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.unarySobolev_read_to_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.unarySobolev_read_to_native
