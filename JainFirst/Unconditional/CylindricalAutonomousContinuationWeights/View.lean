module

public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.UpperTransport

/-! The original autonomous solution in the installed continuation
coefficient view, with the same physical square and both complete chord paths. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalBroken.Characters
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxErrors 5
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

section OriginalEndpoint

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (s : Finset E) (a : Dart E → Vec3) (prof : ℝ → ℝ)

/-- Apply the published autonomous coefficient view of the same strip, after
only using the exact equality between its physical and coefficient upper supports. -/
def autonomousCoefficientView
    {B : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
    {x y : HamiltonianChord B
      (cobordismFixedBoundaryLower prof (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (_u : Strip B x y) :
    ContinuationStrip (ContinuationData.ofStripData B)
      (fun _ ↦ movingCoefficientLower G edge hRef upper hUpper a)
      (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) x.val y.val := by
  exact endpointStripCoefficientView G edge hRef upper hUpper hR s a prof
    (retagUpperStrip (B := B) (upperBrane_support edge hR s).symm _u)

@[simp] theorem autonomousCoefficientView_map
    {B : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
    {x y : HamiltonianChord B
      (cobordismFixedBoundaryLower prof (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : Strip B x y) :
    (autonomousCoefficientView G edge hRef upper hUpper hR s a prof u).map = u.map := rfl

/-- These are the original full physical paths, not just their boundary values. -/
theorem autonomousCoefficientView_readback
    {B : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
    {x y : HamiltonianChord B
      (cobordismFixedBoundaryLower prof (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
      (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
    (u : Strip B x y) :
    let v := autonomousCoefficientView G edge hRef upper hUpper hR s a prof u
    v.map = u.map ∧
      (∀ t, v.map (chordStart,t) = y.val t ∧ v.map (chordFinish,t) = x.val t) := by
  have hm := autonomousCoefficientView_map G edge hRef upper hUpper hR s a prof u
  exact ⟨hm, fun t ↦
    ⟨(congrArg (fun f : C(ChordInterval × ChordInterval, CylindricalTarget edge) ↦ f (chordStart,t)) hm).trans
      (u.atOutput t), (congrArg (fun f : C(ChordInterval × ChordInterval, CylindricalTarget edge) ↦ f (chordFinish,t)) hm).trans
      (u.atInput t)⟩⟩

end OriginalEndpoint

end JainFirst.Unconditional.CylindricalAutonomousContinuationWeights

/-- info: 'JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousCoefficientView_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.autonomousCoefficientView_readback
